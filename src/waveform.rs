use crate::{RseedMap as HashMap, RseedSet as HashSet};
use enum_as_inner::EnumAsInner;
use logicrs::fol::{Sort, Term, TermType, Value as FolValue};
use std::{
    io::{self, Write},
    ops::Deref,
};
use vcd::{TimescaleUnit, Value, VarType};

use crate::wltransys::certify::WlWitness;

fn simulate_term(term: &Term, values: &mut HashMap<Term, FolValue>) -> FolValue {
    if let Some(value) = values.get(term) {
        return value.clone();
    }
    let value = match term.deref() {
        TermType::Const(value) => FolValue::Bv(value.clone().into()),
        TermType::Var(_) => FolValue::default_from(&term.sort()),
        TermType::Op(op_term) => {
            let operands: Vec<_> = op_term
                .terms
                .iter()
                .map(|operand| simulate_term(operand, values))
                .collect();
            op_term.op.simulate(&operands)
        }
    };
    values.insert(term.clone(), value.clone());
    value
}

fn evaluate_named_terms(witness: &mut WlWitness, observe: &HashSet<Term>) {
    for frame in (0..witness.len()).rev() {
        let mut values = HashMap::default();
        let mut assigned = HashSet::default();
        for value in &witness.input[frame] {
            values.insert(value.t().clone(), FolValue::Bv(value.v().clone()));
            assigned.insert(value.t().clone());
        }
        for value in &witness.state[frame] {
            values.insert(value.t().clone(), value.v().clone());
            assigned.insert(value.t().clone());
        }
        for term in observe {
            if assigned.contains(term) {
                continue;
            }
            let value = simulate_term(term, &mut values);
            if !value.as_bv().unwrap().all_x() {
                witness.state[frame].push(logicrs::fol::TermValue::new(term.clone(), value));
            }
        }
    }
}

#[derive(EnumAsInner, Debug)]
enum Scope {
    Node(HashMap<String, Scope>),
    Var(Term),
}

impl Default for Scope {
    fn default() -> Self {
        Self::Node(Default::default())
    }
}

impl Scope {
    fn insert(&mut self, path: &[&str], term: Term) {
        if path.is_empty() {
            *self = Self::Var(term);
        } else {
            self.as_node_mut()
                .unwrap()
                .entry(path[0].to_string())
                .or_default()
                .insert(&path[1..], term);
        }
    }

    fn define_scope_rec(
        &self,
        writer: &mut vcd::Writer<impl Write>,
        term_ids: &mut HashMap<Term, Vec<vcd::IdCode>>,
    ) -> io::Result<()> {
        match self {
            Scope::Node(node) => {
                for (name, child) in node {
                    match child {
                        Scope::Node(_) => {
                            writer.add_module(name)?;
                            child.define_scope_rec(writer, term_ids)?;
                            writer.upscope()?;
                        }
                        Scope::Var(term) => {
                            let id =
                                writer.add_var(VarType::Wire, term.sort().bv() as _, name, None)?;
                            term_ids.entry(term.clone()).or_default().push(id);
                        }
                    }
                }
            }
            Scope::Var(_) => unreachable!(),
        }
        Ok(())
    }

    fn define_scope(
        &self,
        writer: &mut vcd::Writer<impl Write>,
        term_ids: &mut HashMap<Term, Vec<vcd::IdCode>>,
    ) -> io::Result<()> {
        let node = self.as_node().unwrap();
        if node.values().any(Scope::is_var) {
            writer.add_module("")?;
            self.define_scope_rec(writer, term_ids)?;
            writer.upscope()?;
        } else {
            self.define_scope_rec(writer, term_ids)?;
        }
        Ok(())
    }
}

/// Write a partial word-level witness as a hierarchical VCD.
///
/// `symbols` maps original BTOR terms to their (possibly aliased) hierarchical names.
pub fn wlwitness_vcd(
    mut witness: WlWitness,
    symbols: &HashMap<Term, Vec<String>>,
    out: impl Write,
) -> io::Result<()> {
    let observe = symbols
        .iter()
        .filter(|(term, names)| {
            matches!(term.sort(), Sort::Bv(_))
                && names.iter().any(|name| !name.starts_with("_witness_."))
        })
        .map(|(term, _)| term.clone())
        .collect();
    evaluate_named_terms(&mut witness, &observe);

    let mut writer = vcd::Writer::new(out);
    writer.timescale(1, TimescaleUnit::NS)?;

    let mut present_terms = HashSet::default();
    for frame in &witness.input {
        for tv in frame {
            present_terms.insert(tv.t().clone());
        }
    }
    for frame in &witness.state {
        for tv in frame {
            present_terms.insert(tv.t().clone());
        }
    }

    let mut root = Scope::default();
    for (term, names) in symbols {
        if !present_terms.contains(term) || !matches!(term.sort(), Sort::Bv(_)) {
            continue;
        }
        for name in names {
            if name.starts_with("_witness_.") {
                continue;
            }
            let path: Vec<_> = name.split('.').filter(|part| !part.is_empty()).collect();
            if !path.is_empty() {
                root.insert(&path, term.clone());
            }
        }
    }

    let mut term_ids = HashMap::default();
    root.define_scope(&mut writer, &mut term_ids)?;
    writer.enddefinitions()?;

    for frame in 0..witness.len() {
        writer.timestamp(frame as u64)?;
        let mut values = HashMap::default();
        for tv in &witness.input[frame] {
            values.insert(tv.t().clone(), tv.v().clone());
        }
        for tv in &witness.state[frame] {
            if matches!(tv.t().sort(), Sort::Bv(_)) {
                let tv = tv.into_bv();
                values.insert(tv.t().clone(), tv.v().clone());
            }
        }
        for (term, ids) in &term_ids {
            let value: Vec<Value> = if let Some(value) = values.get(term) {
                (0..value.len())
                    .rev()
                    .map(|bit| {
                        if !value.mask().get(bit) {
                            Value::X
                        } else if value.v().get(bit) {
                            Value::V1
                        } else {
                            Value::V0
                        }
                    })
                    .collect()
            } else {
                vec![Value::X; term.sort().bv()]
            };
            for id in ids {
                writer.change_vector(*id, value.clone())?;
            }
        }
    }
    writer.timestamp(witness.len() as u64)?;
    Ok(())
}
