import AFPublic.StretchedLRFiniteness.EhrhartPolynomials
import Lean.Util.CollectAxioms

#print axioms StretchedLRFiniteness.finite_lrStretch
#print axioms StretchedLRFiniteness.finite_lrEhrhartPolynomials
#print axioms StretchedLRFiniteness.finite_lrPolytopeEhrhartPolynomials

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `AFPublic then
      for decl in data.constNames do
        if let some (.thmInfo _) := env.find? decl then
          let deps ← collectAxioms decl
          let extra := deps.filter fun a => !allowed.contains a
          unless extra.isEmpty do
            throwError "Unexpected axioms in {decl}: {extra}"
          count := count + 1
  if count == 0 then throwError "No theorems found in AFPublic"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations."
