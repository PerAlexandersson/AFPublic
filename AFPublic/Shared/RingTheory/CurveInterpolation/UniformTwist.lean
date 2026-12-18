/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.UniformSections

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose

/-! # A common twist for all product charts -/

public section

namespace Derivation.LineFrame

open ParameterCurve

/-- Choose one twist for the finitely many product presentations and all coefficient
algebras containing the corresponding product chart. -/
theorem uniform_twist {K F R D J : Type} [Field K] [Field F] [Field R] [Field D]
    [Finite J] [Algebra K F] [Algebra K R] [Algebra R D] [Algebra K D] [IsScalarTower K R D]
    {U V W : Subalgebra K D} {t : D} (h : ReciprocalBounds U V W t)
    (h' : ReciprocalBounds V U W t⁻¹) (T : IntermediateField K D) (hd : T.LinearDisjoint R)
    (hw : W ≤ T.toSubalgebra) {n : ℕ} (e : Fin n → F →ₐ[K] R) (A : J → Subalgebra K F)
    (G H : (Fin n → J) → LineFrame D)
    (hc : ∀ (u : Fin n → J) (B : Subalgebra K R),
      (∀ r, ∀ x ∈ A (u r), e r x ∈ B) →
      (G u).Compatible (G u) (chart B U.toSubring) ∧
      (H u).Compatible (H u) (chart B V.toSubring) ∧
      (G u).Compatible (H u) (chart B W.toSubring)) :
    ∃ m : ℕ, ∀ (u : Fin n → J) (B : Subalgebra K R),
      (∀ r, ∀ x ∈ A (u r), e r x ∈ B) →
      let D' := (H u).scale (t ^ m) (pow_ne_zero m h.ne)
      let I := (G u).frameModule B U.toSubring
      let J' := D'.frameModule B V.toSubring
      D'.Compatible D' (chart B V.toSubring) ∧ (G u).Compatible D' (chart B W.toSubring) ∧
      (∀ i, (G u).w i ∈ J') ∧ I ⊔ J' = (G u).frameModule B W.toSubring ∧
      Module.Projective B ↥(I ⊓ J') ∧ Module.Finite B ↥(I ⊓ J') := by
  classical
  let _ := Fintype.ofFinite (Fin n → J)
  let L (u : Fin n → J) : Subalgebra K R := ⨆ r, (A (u r)).map (e r)
  have hL (u : Fin n → J) (r : Fin n) (x : F) (hx : x ∈ A (u r)) : e r x ∈ L u :=
    (le_iSup (fun i : Fin n ↦ (A (u i)).map (e i)) r) ⟨x, hx, rfl⟩
  have hle (u : Fin n → J) (B : Subalgebra K R)
      (hB : ∀ r, ∀ x ∈ A (u r), e r x ∈ B) : L u ≤ B := by
    refine iSup_le fun r ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hB r x hx
  choose M hM using fun u : Fin n → J ↦
    let g := hc u (L u) (hL u)
    uniform_sections h h' T hd hw g.1 g.2.1 g.2.2
  exact ⟨Finset.univ.sup M, fun u B hB ↦
    hM u _ (Finset.le_sup (Finset.mem_univ u)) B (hle u B hB)⟩

end Derivation.LineFrame
