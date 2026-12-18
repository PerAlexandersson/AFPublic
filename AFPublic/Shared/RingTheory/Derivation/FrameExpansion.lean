/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ConnectionTerms
public import AFPublic.Shared.RingTheory.Derivation.LineProjection
import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import AFPublic.Shared.RingTheory.Derivation.ProductDerivative
import AFPublic.Shared.RingTheory.Derivation.SpecializedDerivative
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Choose

/-! # Expanding a connection difference in finitely many overlap functions -/

public section

namespace Derivation.LineFrame

variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E]

/-- Evaluate the coefficients on a product chart, fixing the curve factors. -/
@[expose] def EvaluatesAt {A : Subalgebra K F} {W : Subring E}
    (y : A →ₐ[K] K) (f : chart A W →+* E) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → A) (v : I → W) (z : chart A W),
    (z : E) = (∑ i, algebraMap F E (a i : F) * (v i : E)) →
      f z = ∑ i, algebraMap K E (y (a i)) * (v i : E)

/-- The specialized change of connection uses only the cross products. -/
@[expose] def transitionValue {R : Subring E} {U V : LineFrame E}
    (h : U.Compatible V R) (f : R →+* E) (Y : Derivation ℤ E E) : E :=
  ∑ j, ∑ i, f ⟨_, h.2 j i⟩ * Y (f ⟨_, h.1 i j⟩)

/-- Retain the finite set of curve factors to be held constant at specialization. -/
@[expose] def IsFrameExpansion (A : Subalgebra K F) (W : Subring E)
    {U V : LineFrame E} (h : U.Compatible V (chart A W)) (C : ConnectionTerms A E) : Prop :=
  ∃ S : Set E, S.Finite ∧ S ⊆ W ∧
    ∀ (k : Type) [Field k] [Algebra k K] (y : A →ₐ[K] K)
      (f : chart A W →+* E), EvaluatesAt y f →
      ∀ (X : Derivation k K K) (Y : Derivation ℤ E E),
        (∀ z, Y (algebraMap K E z) = algebraMap K E (X z)) → (∀ z ∈ S, Y z = 0) →
          C.pointValue y X = transitionValue h f Y

/-- Each pair of cross products gives a block of terms. The factors in the overlap
ring are constant for every derivation of the coefficient field. -/
theorem frame_expansion (A : Subalgebra K F) (W : Subring E)
    {U V : LineFrame E} (h : U.Compatible V (chart A W)) :
    ∃ C : ConnectionTerms A E, (∀ i, C.w i ∈ W) ∧ IsFrameExpansion A W h C ∧
      ∀ (X : Derivation ℤ F F) (Y : Derivation ℤ E E),
        (∀ z, Y (algebraMap F E z) = algebraMap F E (X z)) →
        (∀ z ∈ W, Y z = 0) → C.genericValue X = V.theta Y - U.theta Y := by
  choose I hI a u ha using fun j i ↦ chart_expansion A W (h.2 j i)
  choose J hJ b v hb using fun j i ↦ chart_expansion A W (h.1 i j)
  let C : ConnectionTerms A E :=
    { idx := Σ j, Σ i, I j i × J j i
      fin := inferInstance
      a := fun p ↦ a p.1 p.2.1 p.2.2.1
      b := fun p ↦ b p.1 p.2.1 p.2.2.2
      w := fun p ↦ (u p.1 p.2.1 p.2.2.1 : E) * (v p.1 p.2.1 p.2.2.2 : E) }
  refine ⟨C, fun p ↦ W.mul_mem (u _ _ _).property (v _ _ _).property, ?_,
    fun X Y he hz ↦ ?_⟩
  · let S := ⋃ j, ⋃ i, Set.range (fun p ↦ (v j i p : E))
    refine ⟨S, Set.finite_iUnion fun j ↦ Set.finite_iUnion fun i ↦ Set.finite_range _,
      Set.iUnion_subset fun j ↦ Set.iUnion_subset fun i ↦
        Set.range_subset_iff.mpr fun p ↦ (v j i p).property,
      fun k _ _ y f hf X Y he hz ↦ ?_⟩
    simp only [C, ConnectionTerms.pointValue, Fintype.sum_sigma, transitionValue]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf _ (a j i) (u j i) _ (ha j i), hf _ (b j i) (v j i) _ (hb j i)]
    exact (specialized_derivative (a j i) (u j i) (b j i) (v j i) y X Y he
      (fun p ↦ hz _ (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨i, Set.mem_range_self p⟩⟩))).symm
  rw [sub_theta]
  simp only [C, ConnectionTerms.genericValue, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ha j i, hb j i]
  exact (product_derivative (a j i) (u j i) (b j i) (v j i) X Y he hz).symm

end Derivation.LineFrame
