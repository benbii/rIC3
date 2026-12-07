import ArrayNative

namespace Btor.Case
open Hybrid.Btor Lean

def fullText := include_str "full.btor2"
def full : MemoryModel := (parseMemoryModel fullText).toOption.getD default
def native : Model := full.words
def cut : Model := (parse (include_str "cut.btor2")).toOption.getD default
def witness : Model := (parse (include_str "witness.btor2")).toOption.getD default

def candidate : Candidate :=
  ((Json.parse (include_str "candidate.json") >>= fromJson?).toOption.getD ⟨0, [], none⟩)

theorem full_parsed : parseMemoryModel fullText = .ok full :=
  memory_parsed fullText (by native_decide)
theorem paired : pairedAssertions native cut = true := by native_decide
theorem linked : wordCut native {cut with constraints := native.constraints} = true := by native_decide
theorem extended : checkedExtension cut witness = true := by native_decide

attribute [irreducible] full cut witness candidate
end Btor.Case
