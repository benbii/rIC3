use super::solver::{inductive, inductive_core};
use crate::ic3::{Frame, IC3};
use logicrs::{LitOrdVec, LitVec};
use rand::seq::SliceRandom;

impl IC3 {
    pub fn propagate(&mut self, from: Option<usize>) -> bool {
        let level = self.level();
        let from = from.unwrap_or(self.frame.early).max(1);
        for frame_idx in from..level {
            self.frame[frame_idx].sort_by_key(|(x, _)| x.len());
            let frame = self.frame[frame_idx].clone();
            for mut lemma in frame {
                if self.frame[frame_idx].iter().all(|l| l.ne(&lemma)) {
                    continue;
                }
                let mut assump = LitVec::new_with_cap(lemma.0.len());
                for _ctp in 0..3 {
                    let mut ordered_cube = lemma.0.as_litvec().clone();
                    self.activity.sort_by_activity(&mut ordered_cube, false);
                    assump.clear();
                    assump.extend(ordered_cube.iter().map(|l| self.ts.next(*l)));
                    let slv = &mut self.solvers[frame_idx];
                    let blocked = !slv.dcs_solve_nocst(&assump);
                    if blocked {
                        let core =
                            inductive_core(&mut self.solvers[frame_idx], &self.ts, &ordered_cube)
                                .unwrap_or(ordered_cube);
                        if let Some(po) = &mut lemma.1
                            && po.frame < frame_idx + 2
                            && self.obligations.remove(po)
                        {
                            po.push_to(frame_idx + 2);
                            self.obligations.add(po.clone());
                        }
                        self.add_lemma(frame_idx + 1, core, true, lemma.1);
                        break;
                    }
                    if !self.ctp {
                        break;
                    }
                    let (ctp, _) = self.get_pred(frame_idx + 1, &assump, false);
                    if !self.ts.cube_subsume_init(&ctp)
                        && inductive(&mut self.solvers[frame_idx - 1], &self.ts, &ctp, true)
                    {
                        let core = inductive_core(&mut self.solvers[frame_idx - 1], &self.ts, &ctp)
                            .unwrap();
                        let mic = self.mic(frame_idx, core, &mut LitVec::new(), Default::default());
                        if self.add_lemma(frame_idx, mic, false, None) {
                            return true;
                        }
                    } else {
                        break;
                    }
                }
            }
            if self.frame[frame_idx].is_empty() {
                return true;
            }
        }
        self.frame.early = self.level();
        false
    }

    pub fn propagete_to_inf_rec(&mut self, lastf: &mut Frame, ctp: LitVec) -> bool {
        let ctp = LitOrdVec::new(ctp);
        let Some(lidx) = lastf.iter().position(|(l, _)| l.subsume(&ctp)) else {
            return false;
        };
        let mut lemma = lastf.swap_remove(lidx);
        loop {
            if inductive(&mut self.inf_solver, &self.ts, &lemma.0, true) {
                if let Some(po) = &mut lemma.1 {
                    self.obligations.remove(po);
                }
                self.add_inf_lemma(lemma.0);
                return true;
            } else {
                let target = self.ts.lits_next(lemma.0.as_litvec());
                let (ctp, _) = self.lift.lift(
                    &mut self.inf_solver,
                    target.iter().chain(self.ts.constraint.iter()),
                    |i, _| i == 0,
                );
                if !self.propagete_to_inf_rec(lastf, ctp) {
                    return false;
                }
            }
        }
    }

    pub fn propagate_to_inf(&mut self) {
        let level = self.level();
        self.frame[level].shuffle(&mut self.rng);
        let mut lastf = self.frame[level].clone();
        while let Some(mut lemma) = lastf.pop() {
            loop {
                if inductive(&mut self.inf_solver, &self.ts, &lemma.0, true) {
                    if let Some(po) = &mut lemma.1 {
                        self.obligations.remove(po);
                    }
                    self.add_inf_lemma(lemma.0);
                    break;
                } else {
                    let target = self.ts.lits_next(lemma.0.as_litvec());
                    let (ctp, _) = self.lift.lift(
                        &mut self.inf_solver,
                        target.iter().chain(self.ts.constraint.iter()),
                        |i, _| i == 0,
                    );
                    if !self.propagete_to_inf_rec(&mut lastf, ctp) {
                        break;
                    }
                }
            }
        }
    }
}
