/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InjectiveSmooth
public import AFPublic.Shared.RingTheory.MvPolynomial.FiberDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Moving the source at a fixed target -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

local notation "F" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) F

/-- Independence on the fiber of the target projection in dual determinant bases.
We omit the source coordinate whose matching target section survives. -/
@[expose] def SeparatesOnFiber (a c : Q.Vertex → ℕ) : Prop :=
  ∃ (n : ℕ) (τ : AIdx a (a + c) ≃ VIdx a (a + c))
    (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ a (eulerWeightRight (a + c))))
    (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (a + c) (eulerWeightLeft a))),
    determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val ∧
    chartExtensionRestriction ℂ a c (E 0).val ≠ 0 ∧
    FiberIndependent ℂ (fun i => aeval (diagonalSource ℂ a c) (B i).val)
      (fun i => chartExtensionRestriction ℂ a c (E i).val)

private theorem restriction_primitive {n : ℕ}
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hExt : genericExt a c ℂ = 0)
    (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (a + c) (eulerWeightLeft a)))
    (d : P) (hd : ∀ i, d ∣ chartExtensionRestriction ℂ a c (E i).val) : IsUnit d := by
  let V := semiInvariants ℂ (a + c) (eulerWeightLeft a)
  have hV : V ≠ ⊥ := by
    intro hz
    exact E.ne_zero 0 (Subtype.ext (show (E 0).val = 0 from hz.le (E 0).property))
  apply chartExtensionRestriction_common_divisor_isUnit (eulerWeightLeft a)
    (chartDiagonal_surjective_of_genericExt_eq_zero hExt) hV hp.2.2.2.2.2.2.2.1 d
  intro f hf
  have he := congrArg V.subtype (E.sum_repr ⟨f, hf⟩)
  rw [map_sum] at he
  change d ∣ chartExtensionRestriction ℂ a c (V.subtype ⟨f, hf⟩)
  rw [← he, map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [map_smul, smul_eq_C_mul, map_mul, Submodule.subtype_apply]
  exact dvd_mul_of_dvd_right (hd i) _

private theorem sourceDegree_le_of_restriction_bound {n r : ℕ}
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) (τ : AIdx a (a + c) ≃ VIdx a (a + c))
    (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ a (eulerWeightRight (a + c))))
    (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (a + c) (eulerWeightLeft a)))
    (he : determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val)
    (hb : ∀ i, (chartExtensionRestriction ℂ a c (E i).val).totalDegree ≤ r) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ r + 1 := by
  classical
  let v := diagonalSource ℂ a c
  let ψ := chartExtensionRestriction ℂ a c
  let V := restrictTotalDegree (AIdx c a) F r
  let D := fun w => (evalLeftLine v w ψ (determinantPolynomial τ)).coeff 1
  have hle : Submodule.span F (Set.range D) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    let _ := Fintype.ofFinite (RepVar a)
    have hψ (t : ℂ) : ψ (C t) = C (algebraMap ℂ F t) := by
      simp [ψ, chartExtensionRestriction, chartGenericMap, chartCoefficientEquiv]
      rfl
    unfold D
    rw [coeff_one_evalLeftLine _ (fun i => (B i).val) (fun i => (E i).val)
      he v w ψ hψ, Fintype.linearCombination_apply]
    exact V.sum_mem fun i _ => V.smul_mem _ ((mem_restrictTotalDegree _ _ _).mpr (hb i))
  obtain ⟨m, h, e, bZ, hd, hs⟩ := exists_target_connecting_presentation hp hExt τ
  let A := diagonalSubrep a c
  let T := diagonalQuotient a c
  let M := targetConnectingMatrix A T h e bZ
  obtain ⟨w, hw⟩ := exists_nonzero_target_derivative hp hi τ
  have hw' : D w ∈ Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self w)
  obtain ⟨i, hn⟩ : ∃ i, Matrix.signedMaximalMinor M i ≠ 0 := by
    by_contra! hz
    have hz' : Submodule.span F (Set.range (Matrix.signedMaximalMinor M)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hz i
    exact hw (hz' hw')
  have hm : Matrix.signedMaximalMinor M i ∈ V := by
    apply hle
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  have ht := (Matrix.isHomogeneous_signedMaximalMinor M (fun _ => 1)
    (targetConnectingMatrix_isHomogeneous A T h e bZ) i).totalDegree hn
  rw [hd]
  apply Nat.succ_le_succ
  simpa [ht] using (mem_restrictTotalDegree _ _ _).mp hm

/-- In the injective case of Section 5.1 the connecting minor has degree
one less than the source degree. Bound it by the sum of the derivative orders. -/
theorem sourceDegree_le_choose_two_of_separatesOnFiber (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) (h : SeparatesOnFiber a c) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ (Pair.coeff ⟨Q, a, a + c⟩ - 1).choose 2 + 1 := by
  obtain ⟨n, τ, B, E, he, hw, hf⟩ := h
  have hk : Pair.coeff ⟨Q, a, a + c⟩ = n + 1 := by
    change Module.finrank ℂ (semiInvariants ℂ a (eulerWeightRight (a + c))) = _
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  have hz := diagonalSource_pairing_zero hp.2.2.2.1.1 τ
    (fun i => (B i).val) (fun i => (E i).val) he
  rw [Fintype.linearCombination_apply] at hz
  simp only [smul_eq_C_mul] at hz
  rw [hk, Nat.add_sub_cancel]
  exact sourceDegree_le_of_restriction_bound hp hi hExt τ B E he
    (hf.totalDegree_le_choose_two hw (restriction_primitive hp hExt E) hz)

/-- Fiber independence controls the entire degree, including repeated prime
factors of the maximal minors. -/
theorem sourceDegree_le_of_separatesOnFiber (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) (h : SeparatesOnFiber a c) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ (Pair.coeff ⟨Q, a, a + c⟩ - 1) ^ 2 + 1 := by
  exact (sourceDegree_le_choose_two_of_separatesOnFiber hp hi hExt h).trans
    (Nat.add_le_add_right (Nat.choose_le_pow _ _) 1)

/-- The two remaining inputs for one orientation. In the injective case
we ask for independence over constants, with no numerical degree hypothesis. -/
@[expose] def FiberCriterion (p : Pair) (E : ℕ) : Prop :=
  (InteriorMixedComponent p → min p.sourceDegree p.targetDegree ≤ E) ∧
  (¬ InteriorMixedComponent p → ∀ c : p.quiver.Vertex → ℕ,
    p.target = p.source + c → genericExt p.source c ℂ = 0 → SeparatesOnFiber p.source c)

theorem FiberCriterion.min_degree_le {p : Pair} {E : ℕ}
    (h : FiberCriterion p E) (hp : p.IsReduced)
    (ho : InteriorMixedComponent p ∨ DerivativeObstruction p) :
    min p.sourceDegree p.targetDegree ≤ max E ((p.coeff - 1) ^ 2 + 1) := by
  by_cases hi : InteriorMixedComponent p
  · exact (h.1 hi).trans (le_max_left _ _)
  obtain ⟨c, he, hExt, _⟩ := ho.resolve_left hi
  have hs := h.2 hi c he hExt
  rcases p with ⟨Q, a, b⟩
  change Q.Vertex → ℕ at c
  change b = a + c at he
  subst b
  exact (min_le_left _ _).trans
    ((sourceDegree_le_of_separatesOnFiber hp hi hExt hs).trans (le_max_right _ _))

end StretchedLRFiniteness.Skeleton
