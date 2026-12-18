/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RepresentationTheory.FDRep
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
public import Mathlib.Combinatorics.Young.YoungDiagram
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
import Mathlib.Tactic

/-!
# Schur--Hom dimensions for rational Weyl modules

## Main declarations

* `TauCeti.finrank_hom_rationalWeylFDRep`: equal highest weights give dimension one;
  distinct highest weights give dimension zero, including rank zero.
* `TauCeti.finrank_hom_weylFDRepOfShape`: the polynomial-shape version.

This reconstructs the Schur--Hom step of companion
`prelim-the-three-arm-calculation` (revision `6b849680`) from the APIs in the
pinned Tau Ceti dependency `d91980bd`: `WeylModule/Weight/HighestWeight.lean` and
`WeylModule/Rational.lean`. No Tau Ceti source is copied or re-vendored.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] (n : ℕ)

/-- Schur's lemma and highest-weight nonisomorphism give the exact Hom dimension. -/
theorem finrank_hom_rationalWeylFDRep (l l' : DominantWeight n) :
    Module.finrank k (rationalWeylFDRep k n l ⟶ rationalWeylFDRep k n l') =
      if l = l' then 1 else 0 := by
  classical
  rw [FDRep.finrank_hom_simple_simple]
  congr 1
  exact propext (nonempty_iso_rationalWeylFDRep_iff k)

open Classical in
/-- The nonzero polynomial Weyl modules are distinguished by their Young diagrams. -/
theorem finrank_hom_weylFDRepOfShape (lam mu : YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    Module.finrank k (weylFDRepOfShape k n lam ⟶ weylFDRepOfShape k n mu) =
      if lam = mu then 1 else 0 := by
  classical
  let _ : Simple (weylFDRepOfShape k n lam) :=
    (simple_weylFDRepOfShape_iff (k := k) (n := n) lam).mpr hlam
  let _ : Simple (weylFDRepOfShape k n mu) :=
    (simple_weylFDRepOfShape_iff (k := k) (n := n) mu).mpr hmu
  rw [FDRep.finrank_hom_simple_simple]
  congr 1
  exact propext (nonempty_iso_weylFDRepOfShape_iff k hlam)

open Classical in
/-- Schur's lemma for rational Weyl modules in the unbundled representation API. -/
theorem finrank_intertwining_rationalWeylRep (l l' : DominantWeight n) :
    Module.finrank k ((rationalWeylRep k n l).IntertwiningMap
      (rationalWeylRep k n l')) = if l = l' then 1 else 0 := by
  have h := ((FDRep.forget₂HomLinearEquiv
    (rationalWeylFDRep k n l) (rationalWeylFDRep k n l')).symm.trans
      (Rep.homLinearEquiv _ _)).finrank_eq
  rw [← finrank_hom_rationalWeylFDRep k n l l']
  exact h.symm

open Classical in
/-- The same Schur--Hom dimension in the unbundled representation API. -/
theorem finrank_intertwining_weylRepOfShape (lam mu : YoungDiagram)
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    Module.finrank k ((weylRepOfShape k n lam).IntertwiningMap
      (weylRepOfShape k n mu)) = if lam = mu then 1 else 0 := by
  have h := ((FDRep.forget₂HomLinearEquiv
    (weylFDRepOfShape k n lam) (weylFDRepOfShape k n mu)).symm.trans
      (Rep.homLinearEquiv _ _)).finrank_eq
  rw [← finrank_hom_weylFDRepOfShape k n lam mu hlam hmu]
  exact h.symm

end TauCeti
