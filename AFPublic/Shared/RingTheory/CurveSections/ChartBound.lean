/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.LaurentBounds
public import AFPublic.Shared.RingTheory.Derivation.ChartTensor
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import AFPublic.Shared.RingTheory.Derivation.ChartFraction
import AFPublic.Shared.LinearAlgebra.ProjectiveIntersection
import AFPublic.Shared.FieldTheory.LinearDisjointProjection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The bound for sections after extending the coefficient algebra -/

public section

namespace ParameterCurve.ReciprocalBounds

open Derivation.LineFrame

variable {K E F : Type} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra F E] [IsScalarTower K F E] {U V W : Subalgebra K E} {t : E}

/-- Linear disjointness lets us extend the splitting to the larger field. -/
private theorem extend_split (T : IntermediateField K E) (hd : T.LinearDisjoint F)
    (I J : Submodule K E) (hle : I ⊔ J ≤ T.toSubalgebra.toSubmodule) :
    ∃ P : E →ₗ[F] E, (∀ x ∈ I, P x ∈ I ⊓ J) ∧ (∀ x ∈ J, x - P x ∈ I ⊓ J) := by
  obtain ⟨p, q, he, hp, hq⟩ := Submodule.split_sum I J _ rfl
  let L := I ⊔ J
  obtain ⟨g, hg⟩ := p.exists_extend
  obtain ⟨P, h⟩ := hd.extend_linearMap g
  have hP (x : L) : P x = p x :=
    (h _ (hle x.property)).trans (LinearMap.congr_fun hg x)
  refine ⟨P, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let z : L := ⟨x, Submodule.mem_sup_left hx⟩
    rw [show P x = p z from hP z]
    exact hp z hx
  · let z : L := ⟨x, Submodule.mem_sup_right hx⟩
    have hz : x - P x = q z := by rw [show P x = p z from hP z, sub_eq_iff_eq_add', he]
    rw [hz]
    exact hq z hx

/-- An element lying on both charts with the given twist is a linear combination
of finitely many functions from the first chart. All coefficients can be taken
in the original coefficient algebra, without passing to its fraction field. -/
theorem chart_bound (h : ReciprocalBounds U V W t) (B : Subalgebra K F)
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (hw : W ≤ T.toSubalgebra)
    (m : ℕ) :
    ∃ L : Submodule K E, FiniteDimensional K L ∧ L ≤ U.toSubmodule ∧
      ∀ z ∈ chart B U.toSubring, t⁻¹ ^ m * z ∈ chart B V.toSubring →
        z ∈ Submodule.span B (L : Set E) := by
  obtain ⟨L, hl, hL⟩ := h.bound m
  let I := U.toSubmodule
  let J := V.toSubmodule.map (LinearMap.mul K E (t ^ m))
  have hj : J ≤ W.toSubmodule := by
    rintro _ ⟨v, hv, rfl⟩
    exact W.mul_mem (W.pow_mem (h.first h.param) m) (h.second hv)
  obtain ⟨P, hp, hq⟩ := extend_split T hd I J
    ((sup_le (show I ≤ W.toSubmodule from h.first) hj).trans hw)
  have hl' : I ⊓ J ≤ L := by
    rintro _ ⟨hx, v, hv, rfl⟩
    apply hL _ hx
    change t⁻¹ ^ m * (t ^ m * v) ∈ V
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne, one_pow, one_mul]
  refine ⟨I ⊓ J, Submodule.finiteDimensional_of_le hl', inf_le_left, ?_⟩
  let M := Submodule.span B (↑(I ⊓ J) : Set E)
  have aux (f : E →ₗ[F] E) (D : Subring E) (r : E)
      (hf : ∀ x ∈ D, f (r * x) ∈ I ⊓ J) (z : E) (hz : z ∈ chart B D) : f (r * z) ∈ M := by
    obtain ⟨ι, _, a, u, he⟩ := chart_expansion B D hz
    rw [he, Finset.mul_sum, map_sum]
    refine M.sum_mem fun i _ ↦ ?_
    rw [mul_left_comm, ← Algebra.smul_def, map_smul]
    exact M.smul_mem (a i) (Submodule.subset_span (hf _ (u i).property))
  intro z hz hz'
  have hu := aux P U.toSubring 1 (fun x hx ↦ by rw [one_mul]; exact hp x hx) z hz
  have hv := aux (LinearMap.id - P) V.toSubring (t ^ m)
    (fun x hx ↦ hq _ ⟨x, hx, rfl⟩) _ hz'
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h.ne, one_pow, one_mul] at hv
  simpa only [one_mul, LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel]
    using M.add_mem hv hu

/-- A finite module inside the first chart contains all the bounded functions. -/
theorem chart_bound_finite (h : ReciprocalBounds U V W t) (B : Subalgebra K F)
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (hw : W ≤ T.toSubalgebra)
    (m : ℕ) :
    ∃ L : Submodule B E, Module.Finite B L ∧ (∀ z ∈ L, z ∈ chart B U.toSubring) ∧
      ∀ z ∈ chart B U.toSubring, t⁻¹ ^ m * z ∈ chart B V.toSubring → z ∈ L := by
  obtain ⟨L, hl, hu, hb⟩ := h.chart_bound B T hd hw m
  refine ⟨Submodule.span B (L : Set E), ?_, ?_, hb⟩
  · obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hl
    rw [← hs, Submodule.span_span_of_tower]
    exact Module.Finite.of_fg ⟨s, rfl⟩
  intro z hz
  let R := chart B U.toSubring
  induction hz using Submodule.span_induction with
  | mem z hz => exact Subring.subset_closure (Or.inr (hu hz))
  | zero => exact R.zero_mem
  | add _ _ _ _ hx hy => exact R.add_mem hx hy
  | smul b z _ hz =>
    rw [Subalgebra.smul_def, Algebra.smul_def]
    exact R.mul_mem (Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)) hz

end ParameterCurve.ReciprocalBounds
