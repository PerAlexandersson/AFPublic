/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FrameModule
public import AFPublic.Shared.RingTheory.CurveSections.ChartSplit
import AFPublic.Shared.RingTheory.CurveSections.CompatibleModules
import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # Patching a twisted line over two affine opens -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K F] [Algebra F E]
  {B : Subalgebra K F} {A C : LineFrame E}

/-- A linear combination of generators lies in the module whenever all
the pairings lie in the chart. -/
theorem sum_mem_frameModule {U : Subring E} {s : Fin A.n → E}
    (h : ∀ j i, C.z j * A.w i * s i ∈ chart B U) :
    (∑ i, A.w i * s i) ∈ C.frameModule B U := by
  intro j
  rw [Finset.mul_sum]
  exact (chart B U).sum_mem fun i _ ↦ by rw [← mul_assoc]; exact h j i

variable [Algebra K E] {U V W : Subalgebra K E} {t : E}

/-- After a single large twist, each first generator is a section and the
two chart modules span the overlap. -/
theorem uniform_frame_split (h : ParameterCurve.ReciprocalBounds U V W t)
    (g : A.Compatible A (chart B U.toSubring)) (k : C.Compatible C (chart B V.toSubring))
    (c : A.Compatible C (chart B W.toSubring)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ L : Subalgebra K F, B ≤ L →
      let D := C.scale (t ^ m) (pow_ne_zero m h.ne)
      D.Compatible D (chart L V.toSubring) ∧ A.Compatible D (chart L W.toSubring) ∧
      (∀ i, A.w i ∈ D.frameModule L V.toSubring) ∧
      A.frameModule L U.toSubring ⊔ D.frameModule L V.toSubring =
        A.frameModule L W.toSubring := by
  obtain ⟨N, hN⟩ := h.uniform_chart_split (F := F)
  obtain ⟨L, hL⟩ := h.chart_clear B
    (fun p : Fin C.n × Fin A.n ↦ C.z p.1 * A.w p.2) (fun p ↦ c.2 _ _)
  refine ⟨N + L, fun m hm B hl ↦ ?_⟩
  let R := chart B W.toSubring
  let S := chart B V.toSubring
  let D := C.scale (t ^ m) (pow_ne_zero m h.ne)
  have he (j : Fin C.n) (i : Fin A.n) :
      D.z j * A.w i = t⁻¹ ^ m * (C.z j * A.w i) := by
    change (t ^ m)⁻¹ * C.z j * A.w i = _
    rw [inv_pow, mul_assoc]
  have hD : D.Compatible D S := (k.enlarge hl).scale_both (pow_ne_zero m h.ne)
  have ha (i : Fin A.n) : A.w i ∈ D.frameModule B V.toSubring := by
    intro j
    erw [he j i]
    exact chart_mono hl le_rfl (hL m (by lia) (j, i))
  have hc : A.Compatible D R := by
    constructor
    · intro i j
      change A.z i * (t ^ m * C.w j) ∈ R
      rw [mul_left_comm]
      exact R.mul_mem (Subring.subset_closure (Or.inr (h.first (U.pow_mem h.param m))))
        (chart_mono hl le_rfl (c.1 i j))
    · exact fun j i ↦ chart_mono le_rfl h.second ((mem_frameModule.mp (ha i)) j)
  refine ⟨hD, hc, ha, le_antisymm (sup_le ?_ ?_) ?_⟩
  · exact fun _ hx i ↦ chart_mono le_rfl h.first ((mem_frameModule.mp hx) i)
  · intro x hx
    rw [← D.frame_sum x]
    exact sum_mem_frameModule (A := D) fun i j ↦
      R.mul_mem (hc.1 i j) (chart_mono le_rfl h.second ((mem_frameModule.mp hx) j))
  intro x hx
  choose a ha' b hb' hab using fun i ↦ hN N le_rfl B _ ((mem_frameModule.mp hx) i)
  apply Submodule.mem_sup.mpr
  refine ⟨∑ i, A.w i * a i, sum_mem_frameModule (A := A) (s := a) (fun i j ↦
    (chart B U.toSubring).mul_mem (chart_mono hl le_rfl (g.1 i j)) (ha' j)),
    ∑ i, A.w i * (t ^ N * b i),
    sum_mem_frameModule (A := A) (s := fun i ↦ t ^ N * b i) ?_, ?_⟩
  · intro j i
    erw [he j i]
    have hm' : m = (m - N) + N := by lia
    have hs : t⁻¹ ^ m * t ^ N = t⁻¹ ^ (m - N) := by
      conv_lhs => rw [hm', pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne, one_pow, mul_one]
    rw [mul_mul_mul_comm, hs, ← mul_assoc]
    exact S.mul_mem (chart_mono hl le_rfl (hL (m - N) (by lia) (j, i))) (hb' i)
  · conv_rhs => rw [← A.frame_sum x]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hab, mul_add]

/-- After a single large twist, each first generator is a section and the
two chart modules span the overlap. -/
theorem frame_split (h : ParameterCurve.ReciprocalBounds U V W t)
    (g : A.Compatible A (chart B U.toSubring)) (k : C.Compatible C (chart B V.toSubring))
    (c : A.Compatible C (chart B W.toSubring)) :
    ∃ M : ℕ, ∀ m ≥ M,
      let D := C.scale (t ^ m) (pow_ne_zero m h.ne)
      D.Compatible D (chart B V.toSubring) ∧ A.Compatible D (chart B W.toSubring) ∧
      (∀ i, A.w i ∈ D.frameModule B V.toSubring) ∧
      A.frameModule B U.toSubring ⊔ D.frameModule B V.toSubring =
        A.frameModule B W.toSubring := by
  obtain ⟨M, hM⟩ := uniform_frame_split h g k c
  exact ⟨M, fun m hm ↦ hM m hm B le_rfl⟩

end Derivation.LineFrame
