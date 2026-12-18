/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SelectedDifferential
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Independence of parameters on a balanced chart -/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

/-- A balanced chart has as many parameters as ambient representation coordinates. -/
theorem card_chartVar_eq (τ : AIdx a b ≃ VIdx a b) :
    Fintype.card (ChartVar a b) = Fintype.card (RepVar (a + b)) := by
  change Fintype.card (ChartVar a b) = Fintype.card (RepVar (fun i ↦ a i + b i))
  rw [← card_selectedChartVar (a := a) (b := b)]
  exact Fintype.card_congr ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) τ.symm))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- If the output coordinates of a balanced chart are independent, its parameters are
independent as well. -/
theorem independent_of_chartMap {k K : Type} [Field k] [Field K] [Algebra k K]
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (τ : AIdx a b ≃ VIdx a b) (x : ChartVar a b → K)
    (h : AlgebraicIndependent k (chartMap x)) : AlgebraicIndependent k x := by
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  let E := Algebra.adjoin k (Set.range x)
  let x₀ : ChartVar a b → E := fun i ↦ ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let y₀ : RepVar (a + b) → E := fun i ↦ aeval x₀ (chartPoly a b k i)
  have hy₀ : AlgebraicIndependent k y₀ := by
    apply AlgebraicIndependent.of_comp E.val
    have he : E.val ∘ y₀ = chartMap x := by
      funext i
      change E.val (aeval x₀ (chartPoly a b k i)) = _
      rw [comp_aeval_apply]
      exact aeval_chartPoly x i
    rwa [he]
  have hrange : Set.range x₀ = ((↑) : E → K) ⁻¹' Set.range x := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  have htop : Algebra.adjoin k (Set.range x₀) = ⊤ := by
    rw [hrange, Algebra.adjoin_adjoin_coe_preimage]
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x₀)) E := ⟨fun z ↦ by
    have hz : z ∈ Algebra.adjoin k (Set.range x₀) := by
      rw [htop]
      exact Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : Algebra.adjoin k (Set.range x₀))⟩
  have hcard : Cardinal.mk (ChartVar a b) ≤ Algebra.trdeg k E := by
    simpa only [Cardinal.mk_fintype, card_chartVar_eq τ] using hy₀.cardinalMk_le_trdeg
  have hx₀ : AlgebraicIndependent k x₀ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x₀ hcard).1
  exact hx₀.map' (f := E.val) Subtype.val_injective

end Quiver.RepSpace
