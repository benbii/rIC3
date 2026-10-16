use logicrs::{Lit, LitVec, LitVvec, Var, VarRange, satif::Satif};
use rIC3::{
    Engine, McProof, McResult, McWitness,
    transys::{
        Transys, TransysIf,
        certify::{BlProof, BlWitness, Restore},
        unroll::TransysUnroll,
    },
};
use std::sync::Arc;

pub struct CIllKindPreparation {
    uts: TransysUnroll<Transys>,
    local_cst: Arc<LitVvec>,
    ots: Transys,
    rst: Restore,
}

impl CIllKindPreparation {
    pub fn new(ts: Transys, local_cst: Arc<LitVvec>, ind_depth: usize) -> Self {
        assert!(ind_depth > 0);
        let rst = Restore::new(&ts);
        assert!(!ts.has_gate_init());
        let mut uts = TransysUnroll::new(&ts);
        uts.enable_simple_path();
        uts.unroll_to(ind_depth);
        Self {
            uts,
            local_cst,
            ots: ts,
            rst,
        }
    }
}

pub struct CIllKind {
    prop: usize,
    prepared: Arc<CIllKindPreparation>,
    solver: Box<dyn Satif>,
    slv_trans_k: usize,
    slv_bad_k: usize,
    wit_assume: Option<BlWitness>,
}

impl CIllKind {
    pub fn new(
        prop: usize,
        ts: Transys,
        local_cst: Arc<LitVvec>,
        wit_assume: Option<BlWitness>,
        ind_depth: usize,
    ) -> Self {
        Self::from_prepared(
            prop,
            Arc::new(CIllKindPreparation::new(ts, local_cst, ind_depth)),
            wit_assume,
        )
    }

    pub fn from_prepared(
        prop: usize,
        prepared: Arc<CIllKindPreparation>,
        wit_assume: Option<BlWitness>,
    ) -> Self {
        assert!(prop < prepared.uts.ts.bad.len());
        let solver: Box<dyn Satif> = Box::new(cadical::CaDiCaL::new());
        Self {
            prop,
            prepared,
            solver,
            slv_trans_k: 0,
            slv_bad_k: 0,
            wit_assume,
        }
    }

    fn load_trans_to(&mut self, k: usize) {
        while self.slv_trans_k < k + 1 {
            self.prepared
                .uts
                .load_trans(self.solver.as_mut(), self.slv_trans_k, true);
            self.slv_trans_k += 1;
        }
    }

    fn load_bad_to(&mut self, k: usize) {
        while self.slv_bad_k < k + 1 {
            for b in self
                .prepared
                .uts
                .lits_next(&self.prepared.uts.ts.bad, self.slv_bad_k)
            {
                self.solver.add_clause(&[!b]);
            }
            for c in self.prepared.local_cst.iter() {
                let c: LitVec = c.iter().map(|l| self.prepared.rst.forward(*l)).collect();
                let c: LitVec = self.prepared.uts.lits_next(c, self.slv_bad_k).collect();
                self.solver.add_clause(&!c);
            }
            self.slv_bad_k += 1;
        }
    }

    fn load_witness_assume(&mut self) {
        let Some(wit) = &self.wit_assume else {
            return;
        };
        assert!(wit.len() == self.prepared.uts.num_unroll + 1);
        for k in 0..=self.prepared.uts.num_unroll {
            for l in self
                .prepared
                .uts
                .lits_next(wit.input[k].iter().chain(wit.state[k].iter()), k)
            {
                self.solver.add_clause(&[l]);
            }
        }
    }
}

impl Engine for CIllKind {
    fn check(&mut self) -> McResult {
        let k = self.prepared.uts.num_unroll;
        self.load_trans_to(k);
        self.load_witness_assume();
        self.load_bad_to(k - 1);
        let bad = self
            .prepared
            .uts
            .lit_next(self.prepared.uts.ts.bad[self.prop], k);
        let res = self.solver.solve(&[bad]);
        if !res {
            return McResult::Safe;
        }
        McResult::Unknown(Some(k))
    }

    fn proof(&mut self) -> McProof {
        let mut ts = self.prepared.ots.clone();
        let eqi = self.prepared.rst.eq_invariant();
        let mut certifaiger_dnf = vec![];
        for cube in eqi {
            certifaiger_dnf.push(ts.rel_mut().new_and(cube));
        }
        for lc in self.prepared.local_cst.iter() {
            certifaiger_dnf.push(ts.rel_mut().new_and(lc));
        }
        certifaiger_dnf.extend(std::mem::take(&mut ts.bad));
        let invariants = ts.rel_mut().new_or(certifaiger_dnf);
        ts.bad = LitVec::from(invariants);
        if !ts.constraint.is_empty() {
            let constraint = std::mem::take(&mut ts.constraint);
            ts.constraint = LitVec::from([ts.rel_mut().new_and(constraint)]);
        }
        let mut proof = ts.clone();
        let ni = proof.input.len();
        let nl = proof.latch.len();
        let k = self.prepared.uts.num_unroll;
        let mut inputs = proof.input.clone();
        let mut latchs = proof.latch.clone();
        let mut next = proof.next.clone();
        let mut inits = proof.init.clone();
        let mut bads = proof.bad.clone();
        let mut constrains = proof.constraint.clone();
        for _ in 1..k {
            let offset = proof.max_var();
            let map = |x: Var| {
                if x == Var::CONST { x } else { x + offset }
            };
            proof.new_var_to(map(ts.max_var()));
            let lmap = |x: Lit| Lit::new(map(x.var()), x.polarity());
            for v in VarRange::new_inclusive(Var(1), ts.max_var()) {
                let rel: Vec<LitVec> = ts.rel[v].iter().map(|cls| cls.map(lmap)).collect();
                let mv = map(v);
                proof.rel_mut().add_rel(mv, &rel);
            }
            for &i in ts.input.iter() {
                inputs.push(map(i));
            }
            for &l in ts.latch.iter() {
                let ml = map(l);
                latchs.push(ml);
                next.insert(ml, lmap(ts.next[&l]));
                if let Some(i) = ts.init.get(&l) {
                    inits.insert(ml, lmap(*i));
                }
            }
            bads.extend(ts.bad.map(lmap));
            for &l in ts.constraint.iter() {
                constrains.push(lmap(l));
            }
        }
        if !constrains.is_empty() {
            for i in 0..k {
                bads[i] = proof.rel_mut().new_or([bads[i], !constrains[i]]);
            }
        }
        let sum = inputs.len() + latchs.len();
        let mut aux_latchs: Vec<Lit> = Vec::new();
        for i in 0..k {
            let aux = proof.new_var().lit();
            aux_latchs.push(aux);
            let (next, init) = if i == 0 {
                (aux, Some(Lit::constant(true)))
            } else {
                (aux_latchs[i - 1], Some(Lit::constant(false)))
            };
            proof.add_latch(aux.var(), init, next);
        }
        for i in 1..k {
            for j in 0..ni {
                proof.add_latch(inputs[j + i * ni], None, inputs[j + (i - 1) * ni].lit());
            }
            for j in 0..nl {
                proof.add_latch(latchs[j + i * nl], None, latchs[j + (i - 1) * nl].lit());
            }
        }
        for i in 0..k {
            let al = aux_latchs[i];
            let p = proof.rel_mut().new_imply(al, !bads[i]);
            bads[i] = !p;
        }

        for i in 1..k {
            let al = aux_latchs[i];
            let al_next = aux_latchs[i - 1];
            let p = proof.rel_mut().new_imply(al, al_next);
            bads.push(!p);
            let mut eqs = Vec::new();
            let mut init = Vec::new();
            for j in 0..nl {
                let lis1j = latchs[(i - 1) * nl + j];
                if let Some(&linit) = inits.get(&lis1j) {
                    init.push(LitVec::from([lis1j.lit(), !linit]));
                    init.push(LitVec::from([!lis1j.lit(), linit]));
                }
                eqs.push(
                    proof
                        .rel_mut()
                        .new_xnor(next[&latchs[j + i * nl]], latchs[j + (i - 1) * nl].lit()),
                );
            }
            let p = proof.rel_mut().new_and(eqs);
            let p = proof.rel_mut().new_imply(al, p);
            bads.push(!p);
            let init: Vec<_> = init
                .into_iter()
                .map(|cls| proof.rel_mut().new_or(cls))
                .collect();
            let init = proof.rel_mut().new_and(init);
            let p = proof.rel_mut().new_and([!al, al_next]);
            let p = proof.rel_mut().new_imply(p, init);
            bads.push(!p);
        }
        bads.push(!aux_latchs[0]);
        proof.bad = LitVec::from(proof.rel_mut().new_or(bads));
        assert!(proof.input.len() + proof.latch.len() == sum + k);
        McProof::Bl(BlProof { proof })
    }

    fn witness(&mut self) -> McWitness {
        let mut wit = self.prepared.uts.witness(self.solver.as_ref());
        let f = |k: usize| {
            if k < self.prepared.uts.num_unroll {
                !&self.prepared.uts.ts.bad
            } else {
                LitVec::new()
            }
        };
        wit.bad_id = self.prop;
        wit.lift(&self.prepared.uts, Some(f));
        wit = self.prepared.rst.restore_witness(&wit);
        McWitness::Bl(wit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn induction_trace_and_shared_imported_invariants() {
        let mut ts = Transys::new();
        let mut latch = Vec::new();
        for _ in 0..4 {
            let var = ts.new_var();
            let next = latch.last().copied().unwrap_or(Lit::constant(false));
            ts.add_latch(var, Some(Lit::constant(false)), next);
            latch.push(var.lit());
        }
        ts.bad.push(latch[3]);
        let relation = Arc::clone(&ts.rel);

        let mut kind = CIllKind::new(0, ts.clone(), Arc::new(LitVvec::new()), None, 3);
        assert!(Arc::ptr_eq(&relation, &kind.prepared.uts.ts.rel));
        assert!(matches!(kind.check(), McResult::Unknown(Some(3))));
        let witness = kind.witness().into_bl().unwrap();
        assert_eq!(witness.len(), 4);

        let invariants = Arc::new(LitVvec::from_iter([LitVec::from(latch[0])]));
        let weak = Arc::downgrade(&invariants);
        let mut blocked = CIllKind::new(0, ts, Arc::clone(&invariants), None, 3);
        assert!(Arc::ptr_eq(&invariants, &blocked.prepared.local_cst));
        assert!(blocked.check().is_safe());
        drop((blocked, invariants));
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn shares_preparation_with_private_solvers_and_preserves_cti_rechecking() {
        let mut ts = Transys::new();
        let mut latch = Vec::new();
        for _ in 0..4 {
            let var = ts.new_var();
            let next = latch.last().copied().unwrap_or(Lit::constant(false));
            ts.add_latch(var, Some(Lit::constant(false)), next);
            latch.push(var.lit());
        }
        ts.bad.extend([Lit::constant(false), latch[3]]);
        let prepared = Arc::new(CIllKindPreparation::new(
            ts.clone(),
            Arc::new(LitVvec::new()),
            3,
        ));
        let weak = Arc::downgrade(&prepared);
        let mut proved = CIllKind::from_prepared(0, Arc::clone(&prepared), None);
        let mut unproved = CIllKind::from_prepared(1, Arc::clone(&prepared), None);
        assert!(Arc::ptr_eq(&proved.prepared, &unproved.prepared));
        assert!(!std::ptr::eq(
            proved.solver.as_ref(),
            unproved.solver.as_ref()
        ));
        let proved_join = std::thread::spawn(move || proved.check().is_safe());
        assert!(matches!(unproved.check(), McResult::Unknown(Some(3))));
        assert!(proved_join.join().unwrap());
        let witness = unproved.witness().into_bl().unwrap();
        assert_eq!(witness.bad_id, 1);
        assert_eq!(witness.len(), 4);

        // The same CTI is permitted by the original formula and excluded when
        // the newly imported invariant forbids its arbitrary starting state.
        let mut replay = CIllKind::from_prepared(1, Arc::clone(&prepared), Some(witness.clone()));
        assert!(matches!(replay.check(), McResult::Unknown(Some(3))));
        let invariants = Arc::new(LitVvec::from_iter([LitVec::from(latch[0])]));
        let mut blocked = CIllKind::new(1, ts, invariants, Some(witness), 3);
        assert!(blocked.check().is_safe());

        drop((prepared, unproved));
        assert!(weak.upgrade().is_some());
        drop(replay);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn induction_depth_controls_unrolling_and_witness_length() {
        let mut ts = Transys::new();
        let mut latch = Vec::new();
        for _ in 0..6 {
            let var = ts.new_var();
            let next = latch.last().copied().unwrap_or(Lit::constant(false));
            ts.add_latch(var, Some(Lit::constant(false)), next);
            latch.push(var.lit());
        }
        ts.bad.push(latch[5]);

        for depth in [1, 3, 5] {
            let mut kind = CIllKind::new(0, ts.clone(), Arc::new(LitVvec::new()), None, depth);
            assert!(matches!(kind.check(), McResult::Unknown(Some(k)) if k == depth));
            let witness = kind.witness().into_bl().unwrap();
            assert_eq!(witness.len(), depth + 1);

            let mut replay = CIllKind::new(
                0,
                ts.clone(),
                Arc::new(LitVvec::new()),
                Some(witness),
                depth,
            );
            assert!(matches!(replay.check(), McResult::Unknown(Some(k)) if k == depth));
        }

        let mut kind = CIllKind::new(0, ts, Arc::new(LitVvec::new()), None, 6);
        assert!(kind.check().is_safe());
    }
}
