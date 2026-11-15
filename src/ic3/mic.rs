use super::IC3;
use super::solver::inductive_core;
use crate::RseedSet as HashSet;
use logicrs::{Lit, LitOrdVec, LitVec};
use rand::{RngExt, seq::SliceRandom};

/// (recursive blocking budget, max immediate CTG retries, generalization level).
/// Level 0 selects plain generalization.
pub(super) type DropVarParam = (usize, usize, usize);

/// `dcs_solve` replaces the final dummy with its fresh activation literal and
/// `simplify_clause` may compact the prefix.  Restore the reusable guarded
/// constraint to that compacted prefix plus its activation dummy.
fn trunc_cstact(lv: &mut LitVec) {
    let cstact = lv.last();
    let (at, _) = lv.iter().enumerate().find(|&(_, &l)| l == cstact).unwrap();
    lv.truncate(at + 1);
}

impl IC3 {
    fn trivial_block(
        &mut self,
        frame: usize,
        lemma: LitVec,
        constraint: &mut LitVec,
        dvp: DropVarParam,
    ) -> bool {
        let mut limit = dvp.0;
        // if constraint is empty, the entire transys is unsat;
        // making constraint = [!act] will naturally trigger the unsat flow
        constraint.sort();
        constraint.push(Lit::default());
        self.trivial_block_rec(frame, lemma, constraint, &mut limit, dvp)
    }

    fn trivial_block_rec(
        &mut self,
        frame: usize,
        lemma: LitVec,
        constraint: &[Lit],
        limit: &mut usize,
        dvp: DropVarParam,
    ) -> bool {
        if frame == 0 {
            return false;
        }
        if self.ts.cube_subsume_init(&lemma) {
            return false;
        }
        if *limit == 0 {
            return false;
        }
        *limit -= 1;
        let mut cube_cst = LitVec::new_with_cap(lemma.len() + 1);
        let mut ordcube = LitVec::new_with_cap(lemma.len());
        let mut assump = LitVec::new_with_cap(lemma.len() + 1);
        // Root filtering is solver-local. Keep the original constraint intact for
        // recursive calls at other frames and reuse this copy within the current frame.
        let mut local_constraint = LitVec::from(constraint);
        loop {
            ordcube.clear();
            ordcube.extend_from_slice(&lemma);
            self.activity.sort_by_activity(&mut ordcube, false);
            assump.clear();
            assump.push(Lit::default());
            assump.extend(ordcube.iter().map(|l| self.ts.next(*l)));
            cube_cst.clear();
            cube_cst.extend(ordcube.iter().map(|l| !*l));
            cube_cst.sort();
            cube_cst.push(Lit::default());
            let slv = &mut self.solvers[frame - 1];
            let core = if !local_constraint.is_empty() {
                let mut allcst = [&mut local_constraint[..], &mut cube_cst[..]];
                let core = !slv
                    .dcs_solve(&mut assump, &mut allcst, &[], u32::MAX)
                    .unwrap();
                trunc_cstact(&mut local_constraint);
                core
            } else {
                let mut allcst = [&mut cube_cst[..]];
                !slv.dcs_solve(&mut assump, &mut allcst, &[], u32::MAX)
                    .unwrap()
            };
            let core = core.then(|| inductive_core(slv, &self.ts, &ordcube).unwrap());

            if let Some(mut mic) = core {
                mic = self.mic(frame, mic, &mut local_constraint, dvp);
                let (frame, mic) = self.push_lemma(frame, mic);
                self.add_lemma(frame - 1, mic, false, None);
                return true;
            }
            if *limit == 0 {
                return false;
            }
            let model = self.get_pred(frame, &assump[1..], false).0;
            if !self.trivial_block_rec(frame - 1, model, constraint, limit, dvp) {
                return false;
            }
        }
    }

    fn down(
        &mut self,
        frame: usize,
        cube: &LitVec,
        keep: &HashSet<Lit>,
        full: &LitVec,
        constraint: &mut LitVec,
        cex: &mut Vec<(LitOrdVec, LitOrdVec)>,
    ) -> Option<LitVec> {
        let mut cube = cube.clone();
        let mut state_cst = !self.ts.lits_next(full);
        state_cst.sort();
        state_cst.dedup();
        state_cst.push(Lit::default());
        let mut cube_cst = LitVec::new_with_cap(cube.len() + 1);
        let mut ordcube = LitVec::new_with_cap(cube.len());
        let mut assump = LitVec::new_with_cap(cube.len() + 1);
        let ts = &self.ts;
        let activity = &mut self.activity;
        let slv = &mut self.solvers[frame - 1];

        loop {
            if ts.cube_subsume_init(&cube) {
                return None;
            }
            let lemma = LitOrdVec::new(cube.clone());
            if cex
                .iter()
                .any(|(s, t)| !lemma.subsume(s) && lemma.subsume(t))
            {
                return None;
            }

            ordcube.clear();
            ordcube.extend_from_slice(&cube);
            activity.sort_by_activity(&mut ordcube, false);
            assump.clear();
            assump.push(Lit::default());
            assump.extend(ordcube.iter().map(|l| ts.next(*l)));
            cube_cst.clear();
            cube_cst.extend(ordcube.iter().map(|l| !*l));
            cube_cst.sort();
            cube_cst.push(Lit::default());

            let blocked = if !constraint.is_empty() {
                let mut allcst = [&mut constraint[..], &mut state_cst[..], &mut cube_cst[..]];
                let r = !slv
                    .dcs_solve(&mut assump, &mut allcst, &[], u32::MAX)
                    .unwrap();
                trunc_cstact(constraint);
                r
            } else {
                let mut allcst = [&mut state_cst[..], &mut cube_cst[..]];
                !slv.dcs_solve(&mut assump, &mut allcst, &[], u32::MAX)
                    .unwrap()
            };
            trunc_cstact(&mut state_cst);
            if blocked {
                return Some(inductive_core(slv, ts, &ordcube).unwrap());
            }

            if !self.intersection {
                return None;
            }
            let mut ret = false;
            let mut cube_new = LitVec::new();
            for lit in cube {
                if keep.contains(&lit) {
                    if let Some(true) = slv.dcs_satval(lit) {
                        cube_new.push(lit);
                    } else {
                        ret = true;
                        break;
                    }
                } else if let Some(true) = slv.dcs_satval(lit)
                    && !slv.flip_to_none(lit.var())
                {
                    cube_new.push(lit);
                }
            }
            cube = cube_new;
            let mut s = LitVec::new();
            let mut t = LitVec::new();
            for l in full.iter() {
                if let Some(v) = slv.dcs_satval(*l)
                    && slv.flip_to_none(l.var())
                {
                    s.push(l.not_if(!v));
                }
                if let Some(v) = slv.dcs_satval(ts.next(*l)) {
                    t.push(l.not_if(!v));
                }
            }
            cex.push((LitOrdVec::new(s), LitOrdVec::new(t)));
            if ret {
                return None;
            }
        }
    }

    fn ctg_down(
        &mut self,
        frame: usize,
        cube: &LitVec,
        keep: &HashSet<Lit>,
        full: &LitVec,
        dvp: DropVarParam,
    ) -> Option<LitVec> {
        let mut cube = cube.clone();
        let full = !full;
        let mut state_cst = self.ts.lits_next(&full);
        state_cst.sort();
        state_cst.dedup();
        state_cst.push(Lit::default());
        let mut cube_cst = LitVec::new_with_cap(cube.len() + 1);
        let mut ordcube = LitVec::new_with_cap(cube.len());
        let mut assump = LitVec::new_with_cap(cube.len() + 1);
        let mut ctg = 0;

        loop {
            if self.ts.cube_subsume_init(&cube) {
                return None;
            }
            ordcube.clear();
            ordcube.extend_from_slice(&cube);
            self.activity.sort_by_activity(&mut ordcube, false);
            assump.clear();
            assump.push(Lit::default());
            assump.extend(ordcube.iter().map(|l| self.ts.next(*l)));
            cube_cst.clear();
            cube_cst.extend(ordcube.iter().map(|l| !*l));
            cube_cst.sort();
            cube_cst.push(Lit::default());
            let slv = &mut self.solvers[frame - 1];
            // Preserve the baseline D/D' cone while attaching !K' below.
            // The helper remains available to BCP but cannot seed the COI.
            slv.set_domain(
                assump[1..].iter().copied().chain(ordcube.iter().copied()),
                &state_cst[..state_cst.len() - 1],
            );
            let mut constraints = [&mut state_cst[..], &mut cube_cst[..]];
            let blocked = !slv
                .dcs_solve(&mut assump, &mut constraints, &[], u32::MAX)
                .unwrap();
            trunc_cstact(&mut state_cst);
            let core = blocked.then(|| inductive_core(slv, &self.ts, &ordcube).unwrap());
            let keep_in_model = !blocked
                && cube.iter().all(|lit| {
                    !keep.contains(lit) || slv.dcs_satval(*lit).is_some_and(|value| value)
                });
            // Nested CTG blocking can push through this solver, so do not
            // let the per-query temporary domain leak past this point.
            slv.unset_domain();
            if let Some(core) = core {
                return Some(core);
            }
            if !keep_in_model {
                return None;
            }

            let (model, _) = self.get_pred(frame, &assump[1..], false);
            let cex_set: HashSet<Lit> = HashSet::from_iter(model.iter().cloned());
            let sub = (dvp.0, dvp.1, dvp.2 - 1);
            if ctg < dvp.1
                && frame > 1
                && !self.ts.cube_subsume_init(&model)
                && self.trivial_block(frame - 1, model, &mut full.clone(), sub)
            {
                ctg += 1;
                continue;
            }
            if !self.intersection {
                return None;
            }
            ctg = 0;
            let mut cube_new = LitVec::new();
            for lit in cube {
                if cex_set.contains(&lit) {
                    cube_new.push(lit);
                } else if keep.contains(&lit) {
                    return None;
                }
            }
            cube = cube_new;
        }
    }

    pub(super) fn mic(
        &mut self,
        frame: usize,
        mut cube: LitVec,
        constraint: &mut LitVec,
        dvp: DropVarParam,
    ) -> LitVec {
        if dvp.2 == 0 {
            self.solvers[frame - 1].set_domain(
                self.ts
                    .lits_next(&cube)
                    .iter()
                    .copied()
                    .chain(cube.iter().copied()),
                &[],
            );
        }
        let mut cex = Vec::new();
        if self.rng.random_bool(0.2) {
            cube.shuffle(&mut self.rng);
        } else {
            self.activity.sort_by_activity(&mut cube, true);
        }
        if self.parent_lemma
            && let Some(parent) = self.frame.parent_lemma(&cube, frame)
        {
            let parent = HashSet::from_iter(parent.as_litvec());
            cube.sort_by_key(|x| parent.contains(x));
        }
        let mut keep = HashSet::default();
        let mut i = 0;
        while i < cube.len() {
            if keep.contains(&cube[i]) {
                i += 1;
                continue;
            }
            let mut removed_cube = cube.clone();
            removed_cube.remove(i);
            let mic = if dvp.2 == 0 {
                self.down(frame, &removed_cube, &keep, &cube, constraint, &mut cex)
            } else {
                self.ctg_down(frame, &removed_cube, &keep, &cube, dvp)
            };
            if let Some(mut new_cube) = mic {
                new_cube = cube
                    .iter()
                    .filter(|lit| new_cube.contains(lit))
                    .copied()
                    .collect();
                let new_i = new_cube
                    .iter()
                    .position(|lit| !cube[..i].contains(lit))
                    .unwrap_or(new_cube.len());
                if new_i < new_cube.len() {
                    debug_assert!(!cube[..=i].contains(&new_cube[new_i]));
                }
                (cube, i) = (new_cube, new_i);
                if dvp.2 == 0 {
                    self.solvers[frame - 1].unset_domain();
                    self.solvers[frame - 1].set_domain(
                        self.ts
                            .lits_next(&cube)
                            .iter()
                            .copied()
                            .chain(cube.iter().copied()),
                        &[],
                    );
                }
            } else {
                keep.insert(cube[i]);
                i += 1;
            }
        }
        if dvp.2 == 0 {
            self.solvers[frame - 1].unset_domain();
        }
        self.activity.bump_cube_activity(&cube);
        cube
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        config::EngineConfig,
        ic3::{IC3Config, frame::Frame},
        transys::{Transys, certify::Restore},
    };
    use clap::Parser;

    #[test]
    fn intersection_switch_preserves_ctg_blocking_and_inductive_cores() {
        let defaults = IC3Config::default();
        assert!(defaults.intersection);
        assert_eq!(defaults.ctg_level, 1);
        for level in 0..=2 {
            for intersection in [false, true] {
                for block_ctg in [false, true] {
                    let mut args = vec![
                        "ric3".to_owned(),
                        "ic3".to_owned(),
                        "--ctg-level".to_owned(),
                        level.to_string(),
                    ];
                    if !intersection {
                        args.push("--no-intersection".to_owned());
                    }
                    let cfg = EngineConfig::parse_from(args).into_ic3().unwrap();
                    let mut ts = Transys::new();
                    let a = ts.new_var();
                    let b = ts.new_var();
                    let c = ts.new_var();
                    let iv = ts.new_var();
                    ts.next.reserve(iv);
                    ts.add_latch(a, Some(Lit::constant(false)), a.lit());
                    ts.add_latch(b, Some(Lit::constant(false)), Lit::constant(true));
                    ts.add_latch(c, Some(Lit::constant(false)), Lit::constant(false));
                    ts.bad = LitVec::from(c.lit());
                    let rst = Restore::new(&ts);
                    let mut ic3 = IC3::new(cfg, ts.clone_deep(), ts, rst);
                    for _ in 0..2 {
                        ic3.solvers.push(ic3.inf_solver.clone());
                        ic3.frame.push(Frame::new());
                    }

                    // {a, !b} reaches {a, b}. Intersection can shrink the
                    // candidate to inductive {a}; CTG can instead block the
                    // unreachable predecessor using the initial frame.
                    let cube = LitVec::from([a.lit(), b.lit()]);
                    let full = LitVec::from([a.lit(), b.lit(), c.lit()]);
                    let keep = HashSet::from_iter([a.lit()]);
                    let result = if level == 0 {
                        ic3.solvers[1].set_domain(
                            ic3.ts
                                .lits_next(&full)
                                .into_iter()
                                .chain(full.iter().copied()),
                            &[],
                        );
                        let result =
                            ic3.down(2, &cube, &keep, &full, &mut LitVec::new(), &mut Vec::new());
                        ic3.solvers[1].unset_domain();
                        result
                    } else {
                        ic3.ctg_down(2, &cube, &keep, &full, (1, usize::from(block_ctg), level))
                    };
                    let expected =
                        (intersection || (level > 0 && block_ctg)).then(|| LitVec::from(a.lit()));
                    assert_eq!(
                        result, expected,
                        "level={level}, intersection={intersection}, block_ctg={block_ctg}"
                    );
                }
            }
        }
    }
}
