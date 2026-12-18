/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerRestriction
import AFPublic.StretchedLRFiniteness.Skeleton.OppositeDeterminant
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionWeight
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphIndependent
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveIrreducible
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Restricting the determinant to the source extension chart -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {s t a b : Q.Vertex → ℕ} {n : ℕ}

set_option maxHeartbeats 600000 in
-- The two coordinate renamings exchange the blocks and reverse all arrows.
private theorem irreducible_pairing_of_independent_source
    (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (τ : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial τ))
    (f : Fin (n + 1) → MvPolynomial (RepVar s) ℂ)
    (g : Fin (n + 1) → MvPolynomial (RepVar t) ℂ)
    (he : determinantPolynomial τ = ∑ i, rename Sum.inl (f i) * rename Sum.inr (g i))
    {L : Type} [Field L] [Algebra ℂ L] (x : RepVar s → L) (hx : AlgebraicIndependent ℂ x) :
    Irreducible (∑ i, aeval x (f i) • MvPolynomial.map (algebraMap ℂ L) (g i)) := by
  let u := oppositeRepVarEquiv t
  let v := oppositeRepVarEquiv s
  let w := (Equiv.sumCongr v u).trans (Equiv.sumComm _ _)
  let τo := oppositeSchofieldIndex τ
  let sign : ℂ := (-1 : ℂ) ^ Fintype.card (AIdx s t)
  let fo := fun i ↦ C sign * rename u (g i)
  let go := fun i ↦ rename v (f i)
  have hop : determinantPolynomial τo = ∑ i, rename Sum.inl (fo i) * rename Sum.inr (go i) := by
    apply MvPolynomial.funext
    intro z
    have h := eval_opposite_determinant τ (z ∘ w)
    have hz : (z ∘ w) ∘ w.symm = z := by
      funext i
      exact congrArg z (w.apply_symm_apply i)
    change eval ((z ∘ w) ∘ w.symm) (determinantPolynomial τo) =
      sign * eval (z ∘ w) (determinantPolynomial τ) at h
    rw [hz, he] at h
    rw [h, map_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, eval_rename]
    change sign * (eval ((z ∘ Sum.inr) ∘ v) (f i) * eval ((z ∘ Sum.inl) ∘ u) (g i)) =
      eval (z ∘ Sum.inl) (C sign * rename u (g i)) * eval (z ∘ Sum.inr) (rename v (f i))
    rw [map_mul, eval_C, eval_rename, eval_rename]
    ring
  have hp' := reciprocalPair_reduced ⟨Q, s, t⟩ hp
  have hg : Irreducible (atGeometricGenericTarget (determinantPolynomial τo)) :=
    geometric_determinant_irreducible (Q := reciprocalFiniteQuiver Q)
      τo hp'.2.1 hp'.2.2.2.2.1 (irreducible_opposite_determinant τ hir)
  rw [hop] at hg
  let xo := x ∘ v.symm
  have hi : Irreducible (∑ i, aeval xo (go i) • MvPolynomial.map (algebraMap ℂ L) (fo i)) :=
    irreducible_pairing_of_independent_target (Q := reciprocalFiniteQuiver Q)
      fo go hg xo (hx.comp v.symm v.symm.injective)
  have hxo : xo ∘ v = x := by
    funext j
    exact congrArg x (v.symm_apply_apply j)
  have hmap : (∑ i, aeval xo (go i) • MvPolynomial.map (algebraMap ℂ L) (fo i)) =
      C (algebraMap ℂ L sign) *
        rename u (∑ i, aeval x (f i) • MvPolynomial.map (algebraMap ℂ L) (g i)) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [go, fo]
    rw [aeval_rename, hxo, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_rename,
      map_mul, rename_C]
    exact mul_left_comm _ _ _
  have hirename := (congrArg Irreducible hmap).mp hi
  have hu : IsUnit (C (σ := RepVar (fun i : Q.Vertexᵒᵖ ↦ t i.unop))
      (algebraMap ℂ L sign)) :=
    (isUnit_iff_ne_zero.mpr (show sign ≠ 0 by simp [sign])).map (C.comp (algebraMap ℂ L))
  exact (MulEquiv.irreducible_iff (renameEquiv L u)).mp ((irreducible_isUnit_mul hu).mp hirename)

private theorem source_quotient_weight_pos (hp : Pair.IsReduced ⟨Q, a + b, t⟩)
    (ha : a ≠ 0) (hb : b ≠ 0) (hExt : genericExt a b ℂ = 0) :
    0 < weight (eulerWeightRight t) b := by
  obtain ⟨x, hx⟩ := hp.1.2.1.exists_point
  have hs := isDimensionStable_of_subrep_inequalities _ _ hp.2.2.2.1.1 hx.1 hx.2
  have hn : a ≠ a + b := by
    intro he
    apply hb
    funext i
    exact Nat.left_eq_add.mp (congrFun he i)
  have hsub := (forall_hasSubrepOfDim_iff_genericExt_eq_zero (α := a) (β := b)).mpr
    hExt ((arrowCoords _ _ ℂ).symm x)
  have hneg : weight (eulerWeightRight t) a < 0 := hs.2.2 a ha hn hsub
  have hz : weight (eulerWeightRight t) a + weight (eulerWeightRight t) b = 0 := by
    simpa only [weight, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib] using hs.2.1
  lia

variable {ε : Type}

local notation "A" => MvPolynomial (FreeGraphVar ε a b) ℂ
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx b a) F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "x" => chartMap (freeGraphPoint ℂ ε a b)
local notation "V" => semiInvariants ℂ (a + b) (eulerWeightRight t)

set_option maxHeartbeats 600000 in
-- The span identities are used after exchanging the two sets of variables.
variable (ε) in
/-- The determinant restricted to a general source flag is irreducible and has no
nonunit factor in the target variables alone. -/
theorem exists_primitive_source_partner (hp : Pair.IsReduced ⟨Q, a + b, t⟩) (ha : a ≠ 0)
    (hb : b ≠ 0) (hExt : genericExt a b ℂ = 0)
    (τ : AIdx (a + b) t ≃ VIdx (a + b) t) (hir : Irreducible (determinantPolynomial τ)) :
    ∃ T : MvPolynomial (RepVar t ⊕ AIdx b a) F,
      genericRight T =
        aeval (Sum.elim X (C ∘ x) : RepVar t ⊕ RepVar (a + b) → MvPolynomial (RepVar t) Ω)
          (rename Sum.swap (determinantPolynomial τ)) ∧
      Irreducible T ∧ ∀ r : MvPolynomial (RepVar t) F, rename Sum.inl r ∣ T → IsUnit r := by
  let p : Pair := ⟨Q, a + b, t⟩
  have hpos := three_le_coeff_of_reduced p hp
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  have hspan := (sourceEvaluationSpan_determinantPolynomial τ).trans hl
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show p.coeff ≠ 0 by lia)
  have hbas : ∃ (B : Module.Basis (Fin (m + 1)) ℂ V)
      (E : Module.Basis (Fin (m + 1)) ℂ (semiInvariants ℂ t (eulerWeightLeft (a + b)))),
      determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val := by
    change p.coeff = m + 1 at hm
    rw [← hm]
    exact exists_evaluation_bases (determinantPolynomial τ) hspan
      ((targetEvaluationSpan_determinantPolynomial τ).trans hr)
  obtain ⟨B, E, he⟩ := hbas
  have heflip : rename Sum.swap (determinantPolynomial τ) =
      ∑ i, rename Sum.inl (E i).val * rename Sum.inr (B i).val := by
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, rename_swap_rename_inr, rename_rename, mul_comm]
    rfl
  have hne : V ≠ ⊥ := by
    intro hz
    exact B.ne_zero 0 (Subtype.ext (show (B 0).val = 0 from hz.le (B 0).property))
  obtain ⟨W, hw, hg, ht, hm⟩ := freeGraphSections_with_map ε _ hExt hne hp.2.2.2.2.2.1
  let T := partnerRestriction (fun i ↦ (E i).val) (fun i ↦ W (B i).val)
  have hT : genericRight T = aeval (Sum.elim X (C ∘ x) :
      RepVar t ⊕ RepVar (a + b) → MvPolynomial (RepVar t) Ω)
        (rename Sum.swap (determinantPolynomial τ)) := by
    rw [heflip]
    exact generic_partner _ (fun i ↦ (B i).val) _ x (fun i ↦ hw _ (B i).property)
  have hj : Irreducible (genericRight T) := by
    have hu := irreducible_pairing_of_independent_source hp τ hir (fun i ↦ (B i).val)
      (fun i ↦ (E i).val) he x (independent_chartMap_freeGraphPoint ε hExt)
    have hmap (i : Fin (m + 1)) :
        MvPolynomial.map (algebraMap F Ω) (MvPolynomial.map (algebraMap ℂ F) (E i).val) =
        MvPolynomial.map (algebraMap ℂ Ω) (E i).val := by
      rw [map_map, ← IsScalarTower.algebraMap_eq ℂ F Ω]
    unfold T partnerRestriction
    rw [map_sum]
    simp_rw [map_mul, genericRight_rename_inl, genericRight_rename_inr, hmap,
      fun i ↦ hw _ (B i).property]
    simp only [smul_eq_C_mul] at hu
    exact (iff_of_eq (congrArg Irreducible
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))).mpr hu
  let z := fun y : RepVar t → ℂ ↦ specializeRight y (determinantPolynomial τ)
  have hz (y) : z y ∈ V := hspan ▸ Submodule.subset_span (Set.mem_range_self y)
  have heval (y) : specializeRight (algebraMap ℂ F ∘ y) (rename Sum.swap T) = W (z y) := by
    apply IsFractionRing.injective P Ω
    rw [hw _ (hz y)]
    have hswap : rename (Sum.swap ∘ Sum.swap : RepVar (a + b) ⊕ RepVar t → _) =
        AlgHom.id ℂ _ := by
      rw [show (Sum.swap ∘ Sum.swap : RepVar (a + b) ⊕ RepVar t → _) = id from
        funext fun l ↦ by cases l <;> rfl, rename_id]
    have hv := partner_value (fun i ↦ (E i).val) (fun i ↦ (B i).val)
      (fun i ↦ W (B i).val) x (fun i ↦ hw _ (B i).property) y
    rw [← heflip, rename_rename, hswap, AlgHom.id_apply] at hv
    exact hv
  have hu (d : P) (hd : ¬ IsUnit d) : ∃ y, ¬ d ∣ W (z y) := by
    by_contra! h
    apply hd
    apply hg
    intro g hv
    rw [← hspan] at hv
    change g ∈ Submodule.span ℂ (Set.range z) at hv
    induction hv using Submodule.span_induction with
    | mem g hm => obtain ⟨y, rfl⟩ := hm; exact h y
    | zero => rw [map_zero]; exact dvd_zero d
    | add f g _ _ hf hh => rw [map_add]; exact dvd_add hf hh
    | smul a g _ h => rw [smul_eq_C_mul, map_mul]; exact dvd_mul_of_dvd_right h _
  have hi : Irreducible T := by
    apply irreducible_of_genericRight_of_gcdOne hj
    intro d hd
    obtain ⟨y, hy⟩ := hu d hd.not_isUnit
    exact ⟨algebraMap ℂ F ∘ y, by rw [heval]; exact hy⟩
  refine ⟨T, hT, hi, isUnit_of_rename_inl_dvd_of_positive_specialization hi ?_⟩
  obtain ⟨y, hy⟩ := hu 0 not_isUnit_zero
  rw [zero_dvd_iff] at hy
  refine ⟨algebraMap ℂ F ∘ y, ?_⟩
  rw [heval, ht]
  have hn : chartExtensionRestriction ℂ a b (z y) ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hm
    exact hy (by rw [hj, h0, map_zero])
  exact_mod_cast (source_quotient_weight_pos hp ha hb hExt).trans_le
    (weight_le_chartExtensionRestriction_totalDegree (hz y) hn)

end StretchedLRFiniteness.Skeleton
