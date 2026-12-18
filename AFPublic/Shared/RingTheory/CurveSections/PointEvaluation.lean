/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.ChartReduction
public import AFPublic.Shared.RingTheory.Derivation.ChartTensor
public import AFPublic.Shared.RingTheory.Derivation.ChartFraction

import Mathlib.RingTheory.TensorProduct.Maps
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion

/-! # Evaluation of a curve chart at a constant point -/

public section

open scoped TensorProduct

namespace Derivation.LineFrame

variable {K E F : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] {U : Subalgebra K E}

/-- Evaluation at a constant point acts on each finite expansion by evaluating the
curve factors. -/
theorem point_evaluation_expansion (B : Subalgebra K F) (T : IntermediateField K E)
    (hd : T.LinearDisjoint F) (ht : U ≤ T.toSubalgebra) (p : U →ₐ[K] K) :
    ∃ q : chart B U.toSubring →+* B,
      ∀ (I : Type) [Fintype I] (a : I → B) (v : I → U) (z : chart B U.toSubring),
        (z : E) = (∑ i, algebraMap F E (a i : F) * (v i : E)) →
        q z = ∑ i, a i * algebraMap K B (p (v i)) := by
  let : Algebra B (chart B U.toSubring) := chartAlgebra B U.toSubring
  obtain ⟨e, he⟩ := chart_tensor_tmul B U T hd ht
  let ψ : (B ⊗[K] U) →ₐ[K] B :=
    Algebra.TensorProduct.productMap (AlgHom.id K B) ((Algebra.ofId K B).comp p)
  refine ⟨ψ.toRingHom.comp e.symm.toRingEquiv.toRingHom, fun I _ a v z hz ↦ ?_⟩
  let b : B ⊗[K] U := ∑ i, a i ⊗ₜ[K] v i
  have hb : e b = z := by
    apply Subtype.ext
    change (chart B U.toSubring).subtype (e b) = (z : E)
    unfold b
    rw [map_sum, map_sum, hz]
    exact Finset.sum_congr rfl fun i _ ↦ he (a i) (v i)
  have hez : e.symm z = b := by rw [← hb, e.symm_apply_apply]
  change ψ (e.symm z) = _
  rw [hez]
  unfold b
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    Algebra.TensorProduct.productMap_apply_tmul _ _ (a i) (v i)

omit [IsScalarTower K F E] in
/-- Evaluation at a constant point commutes with specialization of the base point. -/
theorem point_evaluation_commutes {B : Subalgebra K F} (p : U →ₐ[K] K)
    (q : chart B U.toSubring →+* B)
    (hq : ∀ (I : Type) [Fintype I] (a : I → B) (v : I → U) (z : chart B U.toSubring),
      (z : E) = (∑ i, algebraMap F E (a i : F) * (v i : E)) →
        q z = ∑ i, a i * algebraMap K B (p (v i)))
    {W : Subalgebra K E} (hu : U ≤ W) (y : B →ₐ[K] K) (f : chart B W.toSubring →+* E)
    (hf : EvaluatesAt y f) (z : chart B U.toSubring)
    (hz : f ⟨_, chart_mono le_rfl hu z.property⟩ ∈ U) : y (q z) = p ⟨_, hz⟩ := by
  obtain ⟨I, _, a, v, he⟩ := chart_expansion B U.toSubring z.property
  let u (i : I) : U := ⟨(v i : E), (v i).property⟩
  let w (i : I) : W.toSubring := ⟨(v i : E), hu (v i).property⟩
  let z' : chart B W.toSubring := ⟨_, chart_mono le_rfl hu z.property⟩
  have he' : f z' = ∑ i, algebraMap K E (y (a i)) * (u i : E) := hf I a w z' he
  have hp : (⟨f z', hz⟩ : U) = ∑ i, algebraMap K U (y (a i)) * u i := by
    apply Subtype.ext
    change f z' = U.val (∑ i, algebraMap K U (y (a i)) * u i)
    rw [he', map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_mul U.val (algebraMap K U (y (a i))) (u i)).symm
  change y (q z) = p (⟨f z', hz⟩ : U)
  rw [hq I a u z he, hp, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]

/-- Evaluation at the mark fixes the base algebra and commutes with specialization of the
base point. -/
theorem point_evaluation (B : Subalgebra K F) (T : IntermediateField K E)
    (hd : T.LinearDisjoint F) (ht : U ≤ T.toSubalgebra) (p : U →ₐ[K] K) :
    ∃ q : chart B U.toSubring →+* B,
      (∀ b : B,
        q ⟨algebraMap F E (b : F), Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)⟩ = b) ∧
      ∀ {W : Subalgebra K E} (hu : U ≤ W) (y : B →ₐ[K] K) (f : chart B W.toSubring →+* E)
        (_hf : EvaluatesAt y f) (z : chart B U.toSubring)
        (hz : f ⟨_, chart_mono le_rfl hu z.property⟩ ∈ U), y (q z) = p ⟨_, hz⟩ := by
  obtain ⟨q, hq⟩ := point_evaluation_expansion B T hd ht p
  refine ⟨q, fun b ↦ ?_, fun {_} hu y f hf z hz ↦ point_evaluation_commutes p q hq hu y f hf z hz⟩
  let z : chart B U.toSubring :=
    ⟨algebraMap F E (b : F), Subring.subset_closure (Or.inl ⟨_, b.property, rfl⟩)⟩
  change q z = b
  have hz : (z : E) = ∑ _ : Unit, algebraMap F E (b : F) * ((1 : U) : E) := by
    simp [z]
  simpa using hq Unit (fun _ ↦ b) (fun _ ↦ 1) z hz

end Derivation.LineFrame
