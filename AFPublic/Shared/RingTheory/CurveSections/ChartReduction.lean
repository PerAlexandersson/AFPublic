/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameExpansion
public import Mathlib.RingTheory.Ideal.Operations
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion

/-! # Reduction of the coefficients of a curve chart -/

public section

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] {B : Subalgebra K F} {W : Subalgebra K E} {y : B →ₐ[K] K}
  {f : chart B W.toSubring →+* E}

/-- Subtracting the evaluated chart element leaves a sum with coefficients in the
kernel of the base point, with constant factors in the original chart. -/
theorem chart_reduction_of_le [IsScalarTower K F E] {U : Subalgebra K E}
    (hf : EvaluatesAt y f) (hu : U ≤ W) (z : chart B W.toSubring)
    (hz : (z : E) ∈ chart B U.toSubring) :
    (z : E) - f z ∈ RingHom.ker y.toRingHom • Submodule.span B (U : Set E) := by
  obtain ⟨I, _, a, w, hw⟩ := chart_expansion B U.toSubring hz
  let v (i : I) : W.toSubring := ⟨w i, hu (w i).property⟩
  have he : f z = ∑ i, algebraMap K E (y (a i)) * (w i : E) := hf I a v z hw
  rw [hw, he, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  let b : B := a i - algebraMap K B (y (a i))
  have hb : b ∈ RingHom.ker y.toRingHom := by
    change y (a i - algebraMap K B (y (a i))) = 0
    rw [map_sub, y.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hbval : algebraMap F E (b : F) = algebraMap F E (a i : F) - algebraMap K E (y (a i)) := by
    change algebraMap F E ((a i : F) - algebraMap K F (y (a i))) = _
    rw [map_sub, ← IsScalarTower.algebraMap_apply K F E]
  have hterm : algebraMap F E (a i : F) * (w i : E) -
      algebraMap K E (y (a i)) * (w i : E) = b • (w i : E) := by
    rw [Subalgebra.smul_def, Algebra.smul_def, hbval, sub_mul]
  rw [hterm]
  exact Submodule.smul_mem_smul hb (Submodule.subset_span (w i).property)

/-- Reduction modulo the kernel of the base point on a single chart. -/
theorem chart_reduction [IsScalarTower K F E] (hf : EvaluatesAt y f)
    (z : chart B W.toSubring) :
    (z : E) - f z ∈ RingHom.ker y.toRingHom • Submodule.span B (W : Set E) :=
  chart_reduction_of_le hf le_rfl z z.property

/-- Evaluation at a base point fixes the constant chart. -/
theorem evaluates_constant (hf : EvaluatesAt y f) (w : E) (hw : w ∈ W) :
    f ⟨w, Subring.subset_closure (Or.inr hw)⟩ = w := by
  let v : Unit → W.toSubring := fun _ ↦ ⟨w, hw⟩
  have he : w = ∑ i : Unit, algebraMap F E ((1 : B) : F) * (v i : E) := by
    simp [v]
  simpa [v] using hf Unit (fun _ ↦ 1) v ⟨w, Subring.subset_closure (Or.inr hw)⟩ he

/-- Evaluation at a base point sends each scalar to its value there. -/
theorem evaluates_scalar (hf : EvaluatesAt y f) (b : B) :
    f ⟨algebraMap F E (b : F), Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)⟩ =
      algebraMap K E (y b) := by
  let z : chart B W.toSubring :=
    ⟨algebraMap F E (b : F), Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)⟩
  have he : (z : E) = ∑ _ : Unit, algebraMap F E (b : F) * ((1 : W.toSubring) : E) := by
    simp [z]
  simpa [z] using hf Unit (fun _ ↦ b) (fun _ ↦ 1) z he

end Derivation.LineFrame
