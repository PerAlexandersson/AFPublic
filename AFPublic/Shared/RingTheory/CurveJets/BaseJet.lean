/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.ChartJet
public import AFPublic.Shared.RingTheory.Derivation.ChartExpansion
import AFPublic.Shared.RingTheory.Derivation.ChartFraction

/-! # Values and first derivatives over a coefficient subalgebra -/

public section

namespace ParameterCurve

open Derivation.LineFrame

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra R E]
  [Algebra K E] {U : Subalgebra K E}

/-- A first jet on the generic chart extending the chosen jet of the constant curve. -/
structure BaseJet (R : Type) [Field R] [Algebra K R] [Algebra R E]
    {U : Subalgebra K E} (p : U →ₐ[K] DualNumber K) where
  J : chart (⊤ : Subalgebra K R) U.toSubring →+* DualNumber R
  scalar : ∀ (a : R) (z : chart (⊤ : Subalgebra K R) U.toSubring),
    (z : E) = algebraMap R E a → J z = ⟨a, 0⟩
  curve : ∀ (u : U) (z : chart (⊤ : Subalgebra K R) U.toSubring), (z : E) = (u : E) →
    J z = ⟨algebraMap K R (p u).fst, algebraMap K R (p u).snd⟩

/-- A homomorphism on a chart is determined on its two sets of generators. -/
theorem chart_hom_ext {S : Type} [CommRing S] (A : Subalgebra K R)
    (f g : chart A U.toSubring →+* S)
    (ha : ∀ (a : A) (z : chart A U.toSubring), (z : E) = algebraMap R E (a : R) → f z = g z)
    (hu : ∀ (u : U) (z : chart A U.toSubring), (z : E) = (u : E) → f z = g z) :
    f = g := by
  ext z
  obtain ⟨I, _, a, u, he⟩ := chart_expansion A U.toSubring z.property
  let C := chart A U.toSubring
  let b (i : I) : C := ⟨_, Subring.subset_closure (Or.inl ⟨_, (a i).property, rfl⟩)⟩
  let v (i : I) : C := ⟨_, Subring.subset_closure (Or.inr (u i).property)⟩
  have hz : z = ∑ i, b i * v i := by
    apply Subtype.ext
    change (z : E) = C.subtype (∑ i, b i * v i)
    rw [map_sum, he]
    rfl
  rw [hz, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, map_mul, ha (a i) (b i) rfl, hu ⟨_, (u i).property⟩ (v i) rfl]

namespace BaseJet

variable {p : U →ₐ[K] DualNumber K}

/-- The jet exists by linear disjointness. -/
theorem exists_jet [IsScalarTower K R E] (T : IntermediateField K E) (hd : T.LinearDisjoint R)
    (hu : U ≤ T.toSubalgebra) (p : U →ₐ[K] DualNumber K) : Nonempty (BaseJet R p) := by
  obtain ⟨J, hs, hc⟩ := chart_jet T hd U hu p
  exact ⟨⟨J, hs, hc⟩⟩

/-- Both coordinates of the jet have coefficients in the original base ring. -/
theorem mem (j : BaseJet R p) {A : Subalgebra K R} (z : chart (⊤ : Subalgebra K R) U.toSubring)
    (hz : (z : E) ∈ chart A U.toSubring) : (j.J z).fst ∈ A ∧ (j.J z).snd ∈ A := by
  let S : Subring (DualNumber R) :=
    { carrier := {x | x.fst ∈ A ∧ x.snd ∈ A}
      one_mem' := ⟨A.one_mem, A.zero_mem⟩
      zero_mem' := ⟨A.zero_mem, A.zero_mem⟩
      add_mem' := fun hx hy ↦ ⟨A.add_mem hx.1 hy.1, A.add_mem hx.2 hy.2⟩
      neg_mem' := fun hx ↦ ⟨A.neg_mem hx.1, A.neg_mem hx.2⟩
      mul_mem' := fun hx hy ↦ ⟨A.mul_mem hx.1 hy.1,
        A.add_mem (A.mul_mem hx.1 hy.2) (A.mul_mem hx.2 hy.1)⟩ }
  let C := chart (⊤ : Subalgebra K R) U.toSubring
  have h : chart A U.toSubring ≤ (S.comap j.J).map C.subtype := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, ha, rfl⟩ | hu)
    · let y : C := ⟨_, Subring.subset_closure (Or.inl ⟨a, trivial, rfl⟩)⟩
      refine ⟨y, show j.J y ∈ S from ?_, rfl⟩
      rw [j.scalar a y rfl]
      exact ⟨ha, A.zero_mem⟩
    · let y : C := ⟨_, Subring.subset_closure (Or.inr hu)⟩
      refine ⟨y, show j.J y ∈ S from ?_, rfl⟩
      rw [j.curve ⟨_, hu⟩ y rfl]
      exact ⟨A.algebraMap_mem _, A.algebraMap_mem _⟩
  obtain ⟨y, hy, he⟩ := h hz
  exact (show y = z from Subtype.ext he) ▸ (show j.J y ∈ S from hy)

end BaseJet

end ParameterCurve
