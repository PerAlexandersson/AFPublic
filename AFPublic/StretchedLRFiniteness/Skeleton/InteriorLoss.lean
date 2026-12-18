/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorDegree
public import AFPublic.StretchedLRFiniteness.Skeleton.PrimitiveTransfer
public import AFPublic.StretchedLRFiniteness.Skeleton.TwoSidedNumericalTerminalReduction
import AFPublic.StretchedLRFiniteness.Skeleton.InteriorHom
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import AFPublic.StretchedLRFiniteness.Skeleton.OppositeDeterminant
import AFPublic.StretchedLRFiniteness.Skeleton.ResidualStep
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The two extension dimensions left by a common image

For an interior map the self-Euler degrees split exactly as one plus
a generic Hom dimension at the middle and a generic Ext dimension
at the kernel or cokernel. In the irreducible case only the smaller
of the latter two dimensions still needs a bound.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace AlgebraicGeometry

variable {p : Pair} {a b c : p.quiver.Vertex → ℕ}

open Reduction in
/-- Exact degrees for any balanced removal with both generic Ext vanishings. -/
theorem interior_degree_formulas (hp : p.IsReduced)
    (hs : p.source = a + b) (ht : p.target = b + c)
    (hb : b ≠ 0) (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0)
    (hr : IsPositivePair a c) :
    srcDeg b = 1 + (genericHom a b ℂ : ℤ) + genericHom b c ℂ ∧
    p.sourceDegree = 1 + genericHom b c ℂ + genericExt p.source a ℂ ∧
    p.targetDegree = 1 + genericHom a b ℂ + genericExt c p.target ℂ := by
  obtain ⟨hsa, hct⟩ := interior_hom_vanishing hp hs ht hb hab hbc
  let e (x y : p.quiver.Vertex → ℕ) :=
    eulerForm p.quiver.Vertex (fun i ↦ (x i : ℤ)) (fun i ↦ (y i : ℤ))
  have hl (x y z : p.quiver.Vertex → ℕ) : e (x + y) z = e x z + e y z := by
    unfold e
    simpa only [Pi.add_apply, Nat.cast_add] using!
      eulerForm_add_left (fun i ↦ (x i : ℤ)) (fun i ↦ (y i : ℤ)) (fun i ↦ (z i : ℤ))
  have hr' (x y z : p.quiver.Vertex → ℕ) : e x (y + z) = e x y + e x z :=
    eulerForm_add_right_nat _ _ _
  have hst : e p.source p.target = 0 := hp.1.1.1
  have hac : e a c = 0 := hr.1
  have h₁ : (genericHom a b ℂ : ℤ) - genericExt a b ℂ = e a b :=
    genericHom_sub_genericExt _ _ _
  have h₂ : (genericHom b c ℂ : ℤ) - genericExt b c ℂ = e b c :=
    genericHom_sub_genericExt _ _ _
  have h₃ : (genericHom p.source a ℂ : ℤ) - genericExt p.source a ℂ = e p.source a :=
    genericHom_sub_genericExt _ _ _
  have h₄ : (genericHom c p.target ℂ : ℤ) - genericExt c p.target ℂ = e c p.target :=
    genericHom_sub_genericExt _ _ _
  have h₅ : e p.source b + e p.source c = 0 := (hr' _ _ _).symm.trans (ht ▸ hst)
  have h₆ : e a p.target + e b p.target = 0 := (hl _ _ _).symm.trans (hs ▸ hst)
  have h₇ : e p.source p.source = e p.source a + e p.source b := by rw [hs, hr']
  have h₈ : e p.target p.target = e b p.target + e c p.target := by rw [ht, hl]
  have h₉ : e p.source b = e a b + e b b := by rw [hs, hl]
  have h₁₀ : e p.source c = e a c + e b c := by rw [hs, hl]
  have h₁₁ : e a p.target = e a b + e a c := by rw [ht, hr']
  change 1 - e b b = _ ∧ (1 - e p.source p.source).toNat = _ ∧
    (1 - e p.target p.target).toNat = _
  lia

/-- A rank on the irreducible locus: a nonzero kernel, image `b` and cokernel
with both generic Ext vanishings, a positive residual pair and the determinant as rank closure. -/
structure InteriorRank (p : Pair) (a b c : p.quiver.Vertex → ℕ) : Prop where
  source : p.source = a + b
  target : p.target = b + c
  kernel_ne : a ≠ 0
  image_ne : b ≠ 0
  cokernel_ne : c ≠ 0
  source_ext : genericExt a b ℂ = 0
  target_ext : genericExt b c ℂ = 0
  residual : IsPositivePair a c
  locus : ∃ τ : AIdx p.source p.target ≃ VIdx p.source p.target,
    Irreducible (determinantPolynomial τ) ∧
    @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) p.source p.target b) =
        {x | MvPolynomial.eval x (determinantPolynomial τ) = 0}

theorem exists_interiorRank (hp : p.IsReduced) (hi : InteriorMixedComponent p)
    (hir : p.DetIrreducible) : ∃ a b c, InteriorRank p a b c := by
  obtain ⟨τ, hir⟩ := hir
  obtain ⟨_, f, b, hf, _, _, hs, ht, ha, hb, hc, hab, hbc, hcl⟩ := hi
  have h₁ : p.source = p.source - b + b :=
    funext fun i ↦ (Nat.sub_add_cancel (hs i)).symm
  have h₂ : p.target = b + (p.target - b) :=
    funext fun i ↦ (Nat.add_sub_of_le (ht i)).symm
  exact ⟨_, b, _, h₁, h₂, ha, hb, hc, hab, hbc,
    residual_positive_of_rank_closure hp.1.1 hs ht hb hab hbc hf hcl, τ, hir,
    rank_closure_eq_determinant τ hir hf hb hcl⟩

/-- On an interior rank both generic Hom dimensions at the ends are at most
`(k − 1)²` at coefficient `k`. -/
theorem InteriorRank.hom_le (h : InteriorRank p a b c) (hp : p.IsReduced) :
    genericHom a b ℂ ≤ (p.coeff - 1) ^ 2 ∧ genericHom b c ℂ ≤ (p.coeff - 1) ^ 2 := by
  obtain ⟨hs, ht, -, hb, -, hab, hbc, hr, τ, hir, hcl⟩ := h
  rcases p with ⟨Q, s, t⟩
  change Q.Vertex → ℕ at a b c
  change s = a + b at hs
  change t = b + c at ht
  subst hs ht
  exact (image_degree_and_hom_le_of_irreducible hp hb hab hbc hr τ hir hir hcl).2

/-- On an interior rank the minimum degree differs from the smaller
extension dimension by at most `1 + (k − 1)²` at coefficient `k`. -/
theorem InteriorRank.degree_bounds (h : InteriorRank p a b c) (hp : p.IsReduced) :
    1 + min (genericExt p.source a ℂ) (genericExt c p.target ℂ) ≤
      min p.sourceDegree p.targetDegree ∧
    min p.sourceDegree p.targetDegree ≤
      1 + (p.coeff - 1) ^ 2 + min (genericExt p.source a ℂ) (genericExt c p.target ℂ) := by
  obtain ⟨_, hs, ht⟩ := interior_degree_formulas hp h.source h.target h.image_ne
    h.source_ext h.target_ext h.residual
  obtain ⟨hk, hc⟩ := h.hom_le hp
  lia

/-- Two remaining estimates in the coefficient induction. For irreducible
determinants the open estimate concerns only extensions at the two ends. -/
@[expose] def InteriorExtensionBound : Prop :=
  ∀ k D : ℕ, 4 ≤ k → SmallerLRBound k D →
    ∃ E : ℕ, ∀ p : Pair, p.IsReduced → p.coeff = k → HasLRSubpairRealizations p →
      TwoSidedNumericalTerminalCertificate p →
      (¬ p.DetIrreducible → min p.sourceDegree p.targetDegree ≤ E) ∧
      (p.DetIrreducible → ∀ q : Pair, q = p ∨ q = reciprocalPair p →
        ∀ a b c, InteriorRank q a b c →
          min (genericExt q.source a ℂ) (genericExt c q.target ℂ) ≤ E)

private theorem oriented_min {q : Pair} (h : q = p ∨ q = reciprocalPair p) :
    min q.sourceDegree q.targetDegree = min p.sourceDegree p.targetDegree := by
  rcases h with rfl | rfl
  · rfl
  rw [reciprocalPair_sourceDegree, reciprocalPair_targetDegree, min_comm]

/-- The extension estimate is equivalent to the numerical minimum-degree
bound after reduction. In particular it implies polynomial finiteness. -/
theorem interiorExtensionBound_iff : InteriorExtensionBound ↔ ReducedMinDegreeBoundAboveThree := by
  constructor
  · intro h k D hk hD
    obtain ⟨E, hE⟩ := h k D hk hD
    refine ⟨1 + (k - 1) ^ 2 + E, ?_⟩
    intro p hp hpk hLR ht
    obtain ⟨hred, hir⟩ := hE p hp hpk hLR ht
    by_cases hi : p.DetIrreducible
    · by_cases hd : (p.coeff - 1) ^ 2 + 1 < min p.sourceDegree p.targetDegree
      · obtain ⟨q, hq, hr, hj, hm, he⟩ : ∃ q : Pair, (q = p ∨ q = reciprocalPair p) ∧
            q.IsReduced ∧ q.DetIrreducible ∧ InteriorMixedComponent q ∧ q.coeff = k := by
          rcases interior_of_large_degrees p hp hd with hm | hm
          · exact ⟨p, .inl rfl, hp, hi, hm, hpk⟩
          obtain ⟨τ, hτ⟩ := hi
          exact ⟨_, .inr rfl, reciprocalPair_reduced p hp,
            ⟨_, irreducible_opposite_determinant τ hτ⟩, hm, (reciprocalPair_coeff p).trans hpk⟩
        obtain ⟨a, b, c, hu⟩ := exists_interiorRank hr hm hj
        have hmin := (hu.degree_bounds hr).2
        rw [oriented_min hq, he] at hmin
        exact hmin.trans (Nat.add_le_add_left (hir hi q hq a b c hu) _)
      rw [hpk] at hd
      lia
    exact (hred hi).trans (by lia)
  intro h k D hk hD
  obtain ⟨E, hE⟩ := h k D hk hD
  refine ⟨E, ?_⟩
  intro p hp hpk hLR ht
  have hm := hE p hp hpk hLR ht
  refine ⟨fun _ ↦ hm, ?_⟩
  intro _ q hq a b c hu
  have hr : q.IsReduced := by
    rcases hq with rfl | rfl
    · exact hp
    exact reciprocalPair_reduced p hp
  have hl := (hu.degree_bounds hr).1
  rw [oriented_min hq] at hl
  lia

end StretchedLRFiniteness.Skeleton
