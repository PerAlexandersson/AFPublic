/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.ProductLog
public import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Denominator values in a product jet -/

public section

namespace ParameterCurve.MarkedFrames

open Derivation.LineFrame

variable {K F E R D I : Type} [Field K] [Field F] [Field E] [Field R] [Field D]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  [Algebra K R] [Algebra K D] [Algebra R D] {n : ℕ}
  {w : I → F} {Z : Derivation ℤ F F} (M : MarkedFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}
  {V : Subalgebra K D} {q : V →ₐ[K] DualNumber K}

/-- Inverse denominator values on the factor charts multiply to an inverse
denominator value on the product chart. -/
theorem jet_denominator
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (J : BaseJet R q) (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D)
    (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
    (hf : ∀ r, ∀ u : M.U, ∃ v : V, f r (u : E) = (v : D) ∧ q v = p u)
    (l : Fin n → I) (hl : ∀ r, w (l r) ≠ 0)
    (L : Fin n → Subalgebra K F) (B : Subalgebra K R)
    (hb : ∀ r, ∀ x ∈ L r, e r x ∈ B)
    (d : Fin n → M.P) (hd : ∀ r, (d r : E) ∈ chart (L r) M.U.toSubring)
    (hn : ∀ r, M.ρ (d r) ≠ 0) (hi : ∀ r, (M.ρ (d r))⁻¹ ∈ L r)
    (hδ : (∏ r, f r (d r : E)) ∈ chart B V.toSubring) :
    (∏ r, f r (M.u (l r))) ≠ 0 ∧
      (J.J ⟨_, chart_mono le_top le_rfl hδ⟩).fst ≠ 0 ∧
      (J.J ⟨_, chart_mono le_top le_rfl hδ⟩).fst⁻¹ ∈ B := by
  let C := chart (⊤ : Subalgebra K R) V.toSubring
  let δ : C := ⟨_, chart_mono le_top le_rfl hδ⟩
  let a (r : Fin n) : chart (⊤ : Subalgebra K F) M.U.toSubring :=
    ⟨_, chart_mono le_top le_rfl (hd r)⟩
  choose b hbD hbJ using fun r ↦ j.map_jet J (e r) (f r) (he r) (hf r) (a r)
  have hprod : δ = ∏ r, b r := by
    apply Subtype.ext
    change (∏ r, f r (d r : E)) = C.subtype (∏ r, b r)
    rw [map_prod]
    exact Finset.prod_congr rfl fun r _ ↦ (hbD r).symm
  let residue : C →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom.comp J.J
  have hvalue : (J.J δ).fst = ∏ r, e r (M.ρ (d r)) := by
    change residue δ = _
    rw [hprod, map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    change (J.J (b r)).fst = _
    rw [hbJ r, SquareZeroJet.coefficientMap_fst, hj (a r) (d r) rfl]
    rfl
  refine ⟨Finset.prod_ne_zero_iff.mpr fun r _ ↦
    (map_ne_zero (f r)).mpr (M.lift_ne_zero _ (hl r)), ?_, ?_⟩
  · change (J.J δ).fst ≠ 0
    rw [hvalue]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ (map_ne_zero (e r)).mpr (hn r)
  · change (J.J δ).fst⁻¹ ∈ B
    rw [hvalue, ← Finset.prod_inv_distrib]
    exact B.prod_mem fun r _ ↦ by simpa only [map_inv₀] using hb r _ (hi r)

end ParameterCurve.MarkedFrames

namespace ParameterCurve.MovingFrames

open Derivation.LineFrame

variable {K F E R D I : Type} [Field K] [Field F] [Field E] [Field R] [Field D]
  [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
  [Algebra K R] [Algebra K D] [Algebra R D] {n : ℕ}
  {w : I → F} {Z : Derivation ℤ F F} (M : MovingFrames K w Z E)
  {p : M.U →ₐ[K] DualNumber K} {j : BaseJet F p}
  {V : Subalgebra K D} {q : V →ₐ[K] DualNumber K}

theorem jet_denominator
    (hj : ∀ (z : chart (⊤ : Subalgebra K F) M.U.toSubring) (y : M.P),
      (z : E) = (y : E) → j.J z = M.stalkJet y)
    (J : BaseJet R q) (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D)
    (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
    (hf : ∀ r, ∀ u : M.U, ∃ v : V, f r (u : E) = (v : D) ∧ q v = p u)
    (l : Fin n → I) (hl : ∀ r, w (l r) ≠ 0)
    (L : Fin n → Subalgebra K F) (B : Subalgebra K R)
    (hb : ∀ r, ∀ x ∈ L r, e r x ∈ B)
    (d : Fin n → M.P) (hd : ∀ r, (d r : E) ∈ chart (L r) M.U.toSubring)
    (hn : ∀ r, M.ρ (d r) ≠ 0) (hi : ∀ r, (M.ρ (d r))⁻¹ ∈ L r)
    (hδ : (∏ r, f r (d r : E)) ∈ chart B V.toSubring) :
    (∏ r, f r (M.u (l r))) ≠ 0 ∧
      (J.J ⟨_, chart_mono le_top le_rfl hδ⟩).fst ≠ 0 ∧
      (J.J ⟨_, chart_mono le_top le_rfl hδ⟩).fst⁻¹ ∈ B :=
  M.marked.jet_denominator hj J e f he hf l hl L B hb d hd hn hi hδ

end ParameterCurve.MovingFrames
