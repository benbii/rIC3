use anyhow::{Context, anyhow};
use log::{debug, info, warn};
use std::{
    fmt,
    ops::ControlFlow,
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU8, Ordering},
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

const POLL_INTERVAL: Duration = Duration::from_millis(100);
const PROGRESS_INTERVAL: Duration = Duration::from_secs(30);
const MEMORY_TRIM_INTERVAL: Duration = Duration::from_secs(20);

#[derive(Clone, Copy)]
pub(super) enum WorkerId {
    Ic3 { prop: usize, local: bool },
    Bmc(usize),
    Induction(usize),
}

impl fmt::Display for WorkerId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ic3 { prop, local } => {
                let mode = if *local { "local" } else { "non-local" };
                write!(f, "ic3-{prop}-{mode}")
            }
            Self::Bmc(order) => write!(f, "bmc-{order}"),
            Self::Induction(prop) => write!(f, "induction-{prop}"),
        }
    }
}

#[derive(Clone, Copy)]
#[repr(u8)]
pub(super) enum WorkerStage {
    Constructing,
    Checking,
    Invariants,
    Cleanup,
}

#[derive(Default)]
pub(super) struct WorkerControl {
    ignored: AtomicBool,
    stop: Mutex<Option<Arc<AtomicBool>>>,
    stage: AtomicU8,
}

impl WorkerControl {
    pub fn register_stop(&self, stop: Arc<AtomicBool>) {
        let mut registered = self.stop.lock().unwrap();
        if self.is_ignored() {
            stop.store(true, Ordering::Relaxed);
        }
        *registered = Some(stop);
    }

    pub fn is_ignored(&self) -> bool {
        self.ignored.load(Ordering::Acquire)
    }

    pub fn set_stage(&self, stage: WorkerStage) {
        self.stage.store(stage as u8, Ordering::Relaxed);
    }

    fn request_stop(&self) {
        self.ignored.store(true, Ordering::Release);
        if let Some(stop) = self.stop.lock().unwrap().as_ref() {
            stop.store(true, Ordering::Relaxed);
        }
    }

    fn stage_name(&self) -> &'static str {
        match self.stage.load(Ordering::Relaxed) {
            x if x == WorkerStage::Constructing as u8 => "constructing",
            x if x == WorkerStage::Checking as u8 => "checking",
            x if x == WorkerStage::Invariants as u8 => "extracting invariants",
            _ => "cleanup",
        }
    }
}

pub(super) struct Worker<T> {
    id: WorkerId,
    started: Instant,
    deadline: Option<Instant>,
    control: Arc<WorkerControl>,
    handle: Option<JoinHandle<(Instant, T)>>,
}

enum Completion<T> {
    Finished(T),
    Ignored,
}

impl<T: Send + 'static> Worker<T> {
    pub fn spawn(
        id: WorkerId,
        hard_limit: Option<Duration>,
        run: impl FnOnce(Arc<WorkerControl>) -> T + Send + 'static,
    ) -> anyhow::Result<Self> {
        let started = Instant::now();
        let deadline = hard_limit
            .map(|limit| {
                started
                    .checked_add(limit)
                    .context("worker deadline overflow")
            })
            .transpose()?;
        let control = Arc::new(WorkerControl::default());
        let worker_control = Arc::clone(&control);
        let handle = thread::Builder::new()
            .name(format!("local-proof-{id}"))
            .spawn(move || {
                let result = run(worker_control);
                // All engine state and closure captures have been dropped before
                // publishing this timestamp and the small result tuple.
                (Instant::now(), result)
            })
            .with_context(|| format!("cannot launch local-proof worker {id}"))?;
        Ok(Self {
            id,
            started,
            deadline,
            control,
            handle: Some(handle),
        })
    }

    pub fn deadline(&self) -> Option<Instant> {
        self.deadline
    }

    fn ignore(&self) {
        self.control.request_stop();
        if let WorkerId::Ic3 { prop, local } = self.id {
            let mode = if local { "local" } else { "non-local" };
            warn!("ignoring rogue engine prop {prop} {mode}");
        }
        debug!(
            "{} ignored after {:.1}s while {}; detachment does not reclaim its engine",
            self.id,
            self.started.elapsed().as_secs_f64(),
            self.control.stage_name(),
        );
    }

    fn poll(&mut self, now: Instant) -> anyhow::Result<Option<Completion<T>>> {
        let Some(handle) = self.handle.as_ref() else {
            return Ok(None);
        };
        if handle.is_finished() {
            // Never join an engine that can still be inside a solver call.
            let (finished, result) = self
                .handle
                .take()
                .unwrap()
                .join()
                .map_err(|_| anyhow!("local-proof worker {} panicked", self.id))?;
            if self.deadline.is_some_and(|deadline| finished > deadline) {
                self.ignore();
                drop(result);
                return Ok(Some(Completion::Ignored));
            }
            debug!(
                "{} finished in {:.1}s",
                self.id,
                finished.duration_since(self.started).as_secs_f64(),
            );
            return Ok(Some(Completion::Finished(result)));
        }
        if self.deadline.is_some_and(|deadline| now >= deadline) {
            self.ignore();
            // Dropping the handle detaches the thread. It owns everything it
            // still needs and cannot publish a late result into the next phase.
            drop(self.handle.take());
            return Ok(Some(Completion::Ignored));
        }
        Ok(None)
    }
}

impl<T> Drop for Worker<T> {
    fn drop(&mut self) {
        // Also request cooperative shutdown on launch/collection errors. A
        // handle left here is detached by its ordinary destructor, never joined.
        if self.handle.is_some() {
            self.control.request_stop();
        }
    }
}

#[derive(Default)]
pub(super) struct WorkerSummary {
    pub finished: usize,
    pub ignored: usize,
}

pub(super) fn supervise<T: Send + 'static>(
    phase: &str,
    mut workers: Vec<Worker<T>>,
    mut collect: impl FnMut(usize, T) -> ControlFlow<()>,
) -> anyhow::Result<WorkerSummary> {
    let total = workers.len();
    let mut remaining = total;
    let mut summary = WorkerSummary::default();
    let mut last_progress = Instant::now();
    let mut last_trim = Instant::now();
    info!("{phase}: {total} workers launched.");
    while remaining != 0 {
        let now = Instant::now();
        for (index, worker) in workers.iter_mut().enumerate() {
            match worker.poll(now)? {
                Some(Completion::Finished(result)) => {
                    summary.finished += 1;
                    remaining -= 1;
                    if collect(index, result).is_break() {
                        return Ok(summary);
                    }
                }
                Some(Completion::Ignored) => {
                    summary.ignored += 1;
                    remaining -= 1;
                }
                None => (),
            }
        }
        if remaining != 0 && last_trim.elapsed() >= MEMORY_TRIM_INTERVAL {
            #[cfg(all(target_os = "linux", target_env = "gnu"))]
            // SAFETY: glibc serializes trimming with allocations in all arenas. This
            // releases only free pages, including those left by exited engine threads.
            unsafe {
                nix::libc::malloc_trim(0);
            }
            last_trim = Instant::now();
        }
        if last_progress.elapsed() >= PROGRESS_INTERVAL {
            info!(
                "{phase}: {}/{} workers completed, {remaining} running",
                summary.finished, total,
            );
            if remaining <= 4 {
                for worker in workers.iter().filter(|worker| worker.handle.is_some()) {
                    info!("{phase}: {} is {}.", worker.id, worker.control.stage_name());
                }
            }
            last_progress = Instant::now();
        }
        if remaining != 0 {
            thread::sleep(POLL_INTERVAL);
        }
    }
    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;

    struct DropNotice(Arc<AtomicBool>);

    impl Drop for DropNotice {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    #[test]
    fn collects_only_finished_workers_and_detaches_a_rogue() {
        let dropped = Arc::new(AtomicBool::new(false));
        let noticed = Arc::clone(&dropped);
        let fast = Worker::spawn(
            WorkerId::Ic3 {
                prop: 0,
                local: true,
            },
            None,
            move |_| {
                let _engine = DropNotice(noticed);
                (true, vec![0])
            },
        )
        .unwrap();
        let (ready_tx, ready_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();
        let (exited_tx, exited_rx) = mpsc::channel();
        let stop = Arc::new(AtomicBool::new(false));
        let registered = Arc::clone(&stop);
        let allocation = Arc::new(vec![1_u8; 4096]);
        let weak = Arc::downgrade(&allocation);
        let mut rogue = Worker::spawn(
            WorkerId::Ic3 {
                prop: 0,
                local: false,
            },
            None,
            move |control| {
                control.register_stop(registered);
                control.set_stage(WorkerStage::Invariants);
                ready_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                drop(allocation);
                exited_tx.send(()).unwrap();
                (false, vec![99])
            },
        )
        .unwrap();
        ready_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        // Expire only after the mock engine is blocked, without a timing race.
        rogue.deadline = Some(Instant::now());
        let mut received = Vec::new();
        let summary = supervise("test", vec![fast, rogue], |_, result| {
            assert!(dropped.load(Ordering::Acquire));
            received.push(result);
            ControlFlow::Continue(())
        })
        .unwrap();
        assert_eq!(summary.finished, 1);
        assert_eq!(summary.ignored, 1);
        assert_eq!(received, vec![(true, vec![0])]);
        assert!(stop.load(Ordering::Relaxed));
        assert!(weak.upgrade().is_some());
        // Detachment deliberately retains the live engine, then drops its late
        // return value without delivering it to the collector.
        release_tx.send(()).unwrap();
        exited_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn allows_the_grace_period_and_registers_late_stop_controls() {
        let (ready_tx, ready_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();
        let mut worker = Worker::spawn(
            WorkerId::Ic3 {
                prop: 1,
                local: true,
            },
            Some(Duration::from_secs(3)),
            move |_| {
                ready_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                (false, vec![1])
            },
        )
        .unwrap();
        ready_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(
            worker
                .poll(worker.started + Duration::from_secs(2))
                .unwrap()
                .is_none()
        );
        release_tx.send(()).unwrap();
        let mut received = Vec::new();
        let summary = supervise("test", vec![worker], |_, result| {
            received.push(result);
            ControlFlow::Continue(())
        })
        .unwrap();
        assert_eq!(summary.ignored, 0);
        assert_eq!(received, vec![(false, vec![1])]);

        let control = WorkerControl::default();
        control.request_stop();
        let stop = Arc::new(AtomicBool::new(false));
        control.register_stop(Arc::clone(&stop));
        assert!(stop.load(Ordering::Relaxed));
    }

    #[test]
    fn rejects_a_result_finished_after_the_guard_deadline() {
        let (ready_tx, ready_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();
        let mut worker = Worker::spawn(
            WorkerId::Ic3 {
                prop: 2,
                local: false,
            },
            None,
            move |_| {
                ready_tx.send(()).unwrap();
                release_rx.recv().unwrap();
                (true, vec![2])
            },
        )
        .unwrap();
        ready_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        worker.deadline = Some(Instant::now());
        release_tx.send(()).unwrap();
        let wait_started = Instant::now();
        while !worker.handle.as_ref().unwrap().is_finished() {
            assert!(wait_started.elapsed() < Duration::from_secs(5));
            thread::yield_now();
        }
        assert!(matches!(
            worker.poll(Instant::now()).unwrap(),
            Some(Completion::Ignored)
        ));
        assert!(worker.poll(Instant::now()).unwrap().is_none());
    }

    #[test]
    fn induction_timeout_leaves_property_unproved_and_discards_late_result() {
        let (ready_tx, ready_rx) = mpsc::channel();
        let (release_tx, release_rx) = mpsc::channel();
        let (exited_tx, exited_rx) = mpsc::channel();
        let mut worker = Worker::spawn(WorkerId::Induction(0), None, move |_| {
            ready_tx.send(()).unwrap();
            release_rx.recv().unwrap();
            exited_tx.send(()).unwrap();
            true
        })
        .unwrap();
        ready_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        worker.deadline = Some(Instant::now());
        let mut proved = false;
        let summary = supervise("induction", vec![worker], |_, result| {
            proved = result;
            ControlFlow::Continue(())
        })
        .unwrap();
        release_tx.send(()).unwrap();
        exited_rx.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(!proved);
        assert_eq!(summary.finished, 0);
        assert_eq!(summary.ignored, 1);
    }
}
