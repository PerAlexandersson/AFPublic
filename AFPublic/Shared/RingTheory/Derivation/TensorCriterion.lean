/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.KaehlerEval
public import AFPublic.Shared.RingTheory.Kaehler.ClosedTensor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Ring
import AFPublic.Shared.RingTheory.Kaehler.ZeroTensor

/-! # Closed forms give alternating tensor identities -/

public section

namespace Derivation

open scoped TensorProduct

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem exists_sum_exact (ω : KaehlerDifferential k L) :
    ∃ (n : ℕ) (u v : Fin n → L), ω = ∑ i, u i • KaehlerDifferential.D k L (v i) := by
  classical
  have hm : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D k L)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  let e := Fintype.equivFin (↥c.support)
  refine ⟨_, fun i ↦ c (e.symm i), fun i ↦ (e.symm i).val, ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort]
  exact (e.symm.sum_comp fun i : ↥c.support ↦ c i • KaehlerDifferential.D k L i).symm

/-- Closedness on the relative derivations implies the alternating tensor test for
the corresponding Kähler differential. -/
theorem tensorClosed_of_closed {ω : KaehlerDifferential k L}
    (h : IsClosedFormOn (relative k L) (kaehlerEval k L ω)) :
    KaehlerDifferential.TensorClosed ω := by
  obtain ⟨n, u, v, hω⟩ := exists_sum_exact ω
  have he (X : Derivation ℤ L L) (hX : X ∈ relative k L) :
      kaehlerEval k L ω X = ∑ i, u i * X (v i) := by
    rw [hω]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(kaehlerEval k L).map_smul, LinearMap.smul_apply, kaehlerEval_D hX, smul_eq_mul]
  have hs (X : Derivation ℤ L L) (hX : X ∈ relative k L)
      (Y : Derivation ℤ L L) (hY : Y ∈ relative k L) :
      (∑ i, (X (u i) * Y (v i) - Y (u i) * X (v i))) = 0 := by
    have hb : ⁅X, Y⁆ ∈ relative k L :=
      vertical_bracket (⊥ : IntermediateField k L) X hX Y hY
    have hterm (i : Fin n) : X (u i * Y (v i)) - Y (u i * X (v i)) =
        (X (u i) * Y (v i) - Y (u i) * X (v i)) +
          u i * ⁅X, Y⁆ (v i) := by
      simp only [leibniz, smul_eq_mul, commutator_apply]
      ring
    have hxy := h X hX Y hY
    simp only [he X hX, he Y hY, he _ hb, map_sum, ← Finset.sum_sub_distrib, hterm,
      Finset.sum_add_distrib] at hxy
    exact add_right_cancel (hxy.trans (zero_add _).symm)
  refine ⟨n, u, v, hω, TensorProduct.eq_zero_of_dual_pair ?_⟩
  intro f g
  let dX := f.compDer (KaehlerDifferential.D k L)
  let dY := g.compDer (KaehlerDifferential.D k L)
  let X := dX.restrictScalars ℤ
  let Y := dY.restrictScalars ℤ
  have hx : X ∈ relative k L := (mem_relative _).mpr dX.map_algebraMap
  have hy : Y ∈ relative k L := (mem_relative _).mpr dY.map_algebraMap
  have hf (a : L) : f (KaehlerDifferential.D k L a) = X a := rfl
  have hg (a : L) : g (KaehlerDifferential.D k L a) = Y a := rfl
  simpa only [map_sum, map_sub, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', hf, hg, mul_comm] using hs X hx Y hy

end Derivation
