module

-- Import each proof module in full to include private declarations in the audit.
import all AFPublic
import all AFPublic.Shared.LatticePaths.Basic
import all AFPublic.Shared.LatticePaths.Columns
import all AFPublic.Shared.LatticePaths.Complete
import all AFPublic.Shared.LatticePaths.FlaggedSkewSchur
import all AFPublic.Shared.LatticePaths.Grid
import all AFPublic.Shared.LatticePaths.JacobiTrudi
import all AFPublic.Shared.LatticePaths.PathSum
import all AFPublic.Shared.LatticePaths.Planar
import all AFPublic.Shared.MarbergTong.Bruhat
import all AFPublic.Shared.MarbergTong.Character
import all AFPublic.Shared.MarbergTong.Grid
import all AFPublic.Shared.MarbergTong.Insertion
import all AFPublic.Shared.MarbergTong.Keys
import all AFPublic.Shared.MarbergTong.Pipes
import all AFPublic.Shared.MarbergTong.Ranks
import all AFPublic.Shared.MarbergTong.Rotation
import all AFPublic.Shared.MarbergTong.Star
import all AFPublic.Shared.MarbergTong.Tableaux
import all AFPublic.Shared.MarbergTong.Words
import all AFPublic.Shared.Polynomials.FactorialNormalization
import all AFPublic.Shared.Polynomials.Lorentzian
import all AFPublic.Shared.Polynomials.LorentzianCoefficients
import Lean.Util.CollectAxioms

#check LatticePath.flaggedSkewSchur_eq_det
#check LatticePath.flaggedSkewSchurFin_isHomogeneous
#check MvPolynomial.hasLorentzianNormalization_iff_coefficients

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
