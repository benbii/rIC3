import ArrayNative
open Hybrid.Btor Lean Std.Sat

def main : IO Unit := do
  let (words, _) ← IO.ofExcept (splitMemory (← IO.FS.readFile "full.btor2"))
  IO.FS.writeFile "native.btor2" words
  let m ← IO.ofExcept (parse (← IO.FS.readFile "witness.btor2"))
  let c : Candidate ← IO.ofExcept (Json.parse (← IO.FS.readFile "candidate.json") >>= fromJson?)
  if c.depth == 0 then throw (IO.userError "zero induction depth")
  for j in c.jobs do
    unless ← (System.FilePath.mk (j.label ++ ".lrat")).pathExists do
      let some cnf := j.cnf m c | throw (IO.userError s!"cannot encode {j.label}")
      IO.FS.writeFile (j.label ++ ".cnf") (CNF.dimacs cnf)
