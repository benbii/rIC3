import Design
import Constraints
import CheckedCut

namespace Btor.Case
open Hybrid.Btor

theorem verified : parseMemoryModel fullText = .ok full ∧ full.Safe :=
  ⟨full_parsed, fullSafety paired linked cut_safe assertions_agree constraints_agree⟩

#audit_axioms verified
end Btor.Case
