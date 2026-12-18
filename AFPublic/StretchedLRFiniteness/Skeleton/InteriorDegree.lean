/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorFiber
public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorFour
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GenericSplitGrowth
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeRankLocus
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionWeight
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.MixedExistence
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.OppositeDeterminant
import AFPublic.StretchedLRFiniteness.Skeleton.ResidualStep
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface

/-!
# A uniform bound on the image of the generic morphism

In the irreducible case we estimate the two Euler pairings at the
common image separately, using the target extension chart in each
orientation. Their sum is the negative self-pairing of the image.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver MvPolynomial Quiver.RepSpace AlgebraicGeometry

variable {Q : FiniteAcyclicQuiver} {s t a b c : Q.Vertex → ℕ}

private theorem zero_of_rank (τ : AIdx s t ≃ VIdx s t) (hb : b ≠ 0)
    (x : RepVar s ⊕ RepVar t → ℂ) (hx : x ∈ rankLocus (k := ℂ) s t b) :
    eval x (determinantPolynomial τ) = 0 := by
  let R := (pairCoordsEquiv s t ℂ).symm x
  have he : eval (coords R.1 R.2) (determinantPolynomial τ) = schofieldDet τ R.1 R.2 := by
    rw [schofieldDet_eq_aeval, determinantPolynomial, eval_map]
    rfl
  rw [show coords R.1 R.2 = x from coords_pairCoordsEquiv_symm x] at he
  rw [he]
  by_contra hn
  obtain ⟨f, hf⟩ := hx
  have hf0 : f = 0 := Subtype.ext (((schofieldDet_ne_zero_iff τ _ _).mp hn).le f.property)
  exact hb (hf.symm.trans ((vertexRank_eq_zero_iff f).mpr hf0))

private theorem zeros_eq_of_irreducible_dvd
    {σ : Type} {f g : MvPolynomial σ ℂ} (hf : Irreducible f) (hg : Irreducible g)
    (h : f ∣ g) : {x | eval x f = 0} = {x | eval x g = 0} := by
  ext x
  change eval x f = 0 ↔ eval x g = 0
  have he {u v : ℂ} (hd : u ∣ v) (hu : u = 0) : v = 0 := by
    rwa [hu, zero_dvd_iff] at hd
  exact ⟨he (map_dvd (eval x) h), he (map_dvd (eval x) (hf.associated_of_dvd hg h).symm.dvd)⟩

/-- The extension degree is one when the restricted system is forced
to be a pencil by orthogonality at coefficient four. -/
theorem target_extension_weight_bounds
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hExt : genericExt b c ℂ = 0)
    (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial τ))
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x (determinantPolynomial τ) = 0}) :
    weight (eulerWeightLeft (a + b)) c ≤
      ((Pair.coeff ⟨Q, a + b, b + c⟩ - 1 : ℕ) : ℤ) ^ 2 ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 → genericExt a b ℂ = 0 →
      Pair.coeff ⟨Q, a + b, b + c⟩ ≤ 4 → weight (eulerWeightLeft (a + b)) c = 1) := by
  let p : Pair := ⟨Q, a + b, b + c⟩
  have hpos := three_le_coeff_of_reduced p hp
  obtain ⟨f, hf, hm, hd⟩ := exists_mixed_of_one_lt_circ τ hp.1.1
    (show 1 < p.coeff by lia)
  rw [← zeros_eq_of_irreducible_dvd hf hir hd] at hcl
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show p.coeff ≠ 0 by lia)
  let V := semiInvariants ℂ (b + c) (eulerWeightLeft (a + b))
  have he : ∃ (B : Module.Basis (Fin (n + 1)) ℂ
      (semiInvariants ℂ (a + b) (eulerWeightRight (b + c)))) (E : Module.Basis (Fin (n + 1)) ℂ V),
      determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val := by
    change p.coeff = n + 1 at hn
    rw [← hn]
    exact exists_evaluation_bases (determinantPolynomial τ)
      ((sourceEvaluationSpan_determinantPolynomial τ).trans hl)
      ((targetEvaluationSpan_determinantPolynomial τ).trans hr)
  obtain ⟨B, E, he⟩ := he
  have hne : V ≠ ⊥ := by
    intro hz
    exact E.ne_zero 0 (Subtype.ext (show (E 0).val = 0 from hz.le (E 0).property))
  have hex : ∃ i, chartExtensionRestriction ℂ b c (E i).val ≠ 0 := by
    by_contra! h
    apply (not_isUnit_zero : ¬ IsUnit (0 : MvPolynomial (AIdx c b) (ChartDiagonalField ℂ b c)))
    apply chartExtensionRestriction_common_divisor_isUnit _
      (chartDiagonal_surjective_of_genericExt_eq_zero hExt) hne hp.2.2.2.2.2.2.2.1
    intro g hg
    have hu := congrArg V.subtype (E.sum_repr ⟨g, hg⟩)
    rw [map_sum] at hu
    change 0 ∣ chartExtensionRestriction ℂ b c (V.subtype ⟨g, hg⟩)
    rw [zero_dvd_iff, ← hu, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, smul_eq_C_mul, map_mul, Submodule.subtype_apply, h, mul_zero]
  obtain ⟨i, hi⟩ := hex
  have hw := weight_le_chartExtensionRestriction_totalDegree (E i).property hi
  have hu := degree_control_on_rank_chart hp hExt τ B E he hir hf hm hd hcl i
  constructor
  · change _ ≤ ((p.coeff - 1 : ℕ) : ℤ) ^ 2
    rw [hn, Nat.succ_sub_one]
    exact hw.trans (by exact_mod_cast (show _ ≤ n ^ 2 by simpa only [sq] using hu.1))
  intro ha hb hc hab hk
  obtain ⟨x, hx⟩ := hp.1.2.1.exists_point
  obtain ⟨y, hy⟩ := hp.1.2.2.1.exists_point
  have hA := Reduction.isDimensionStable_of_subrep_inequalities _ _ hp.2.2.2.1.1 hx.1 hx.2
  have hW := Reduction.isDimensionStable_of_subrep_inequalities _ _ hp.2.2.2.2.1.1 hy.1 hy.2
  have hcard : Fintype.card (Fin (n + 1)) ≤ 4 := by
    rw [Fintype.card_fin]
    exact hn.symm.trans_le hk
  obtain ⟨L, _, d, hrank⟩ := exists_target_rank_two_of_four B E τ he ha hb hc hab hExt
    hA hW (semiInvariants_ne_bot_of_genericHom_eq_zero τ hp.1.1.2) hne
    hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hcard
  have hle := hw.trans (Int.ofNat_le.mpr (hu.2 L d hrank))
  have hproper : b ≠ b + c := by
    intro heq
    apply hc
    exact funext fun v ↦ Nat.left_eq_add.mp (congrFun heq v)
  have hneg := hW.2.2 b hb hproper
    ((forall_hasSubrepOfDim_iff_genericExt_eq_zero (α := b) (β := c)).mpr hExt _)
  have hz : weight (eulerWeightLeft (a + b)) b + weight (eulerWeightLeft (a + b)) c = 0 := by
    simpa only [weight, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib] using hW.2.1
  lia

theorem target_extension_weight
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hExt : genericExt b c ℂ = 0)
    (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial τ))
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x (determinantPolynomial τ) = 0}) :
    weight (eulerWeightLeft (a + b)) c ≤
      ((Pair.coeff ⟨Q, a + b, b + c⟩ - 1 : ℕ) : ℤ) ^ 2 :=
  (target_extension_weight_bounds hp hExt τ hir hcl).1

private theorem mixed_dvd_any_index (τ : AIdx s t ≃ VIdx s t)
    {f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ} (hf : Irreducible f)
    (hb : b ≠ 0)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) s t b) = {x | eval x f = 0}) :
    f ∣ determinantPolynomial τ := by
  apply dvd_of_forall_eval_eq_zero hf
  intro x hx
  have hm : x ∈ @closure _ (affineZariskiTopology ℂ _) (rankLocus (k := ℂ) s t b) := by
    rw [hcl]
    exact hx
  rw [closure_affineZariski_eq_zariskiClosure, zariskiClosure_apply] at hm
  exact hm (determinantPolynomial τ) (zero_of_rank τ hb)

/-- An irreducible equation of the rank closure cuts out the same zero set as an
irreducible determinant. -/
theorem rank_closure_eq_determinant (τ : AIdx s t ≃ VIdx s t)
    (hir : Irreducible (determinantPolynomial τ))
    {f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ} (hf : Irreducible f) (hb : b ≠ 0)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) s t b) = {x | eval x f = 0}) :
    @closure _ (affineZariskiTopology ℂ _) (rankLocus (k := ℂ) s t b) =
      {x | eval x (determinantPolynomial τ) = 0} :=
  hcl.trans (zeros_eq_of_irreducible_dvd hf hir (mixed_dvd_any_index τ hf hb hcl))

open Reduction in
theorem opposite_rank_closure (τ : AIdx s t ≃ VIdx s t)
    (hb : b ≠ 0)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) s t b) = {x | eval x (determinantPolynomial τ) = 0}) :
    @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (fun i : Q.Vertexᵒᵖ ↦ t i.unop) (fun i ↦ s i.unop)
        (fun i ↦ b i.unop)) =
      {x | eval x (determinantPolynomial (oppositeSchofieldIndex τ)) = 0} := by
  let e := (Equiv.sumCongr (oppositeRepVarEquiv s) (oppositeRepVarEquiv t)).trans
    (Equiv.sumComm _ _)
  have hn : (fun i : Q.Vertexᵒᵖ ↦ b i.unop) ≠ 0 :=
    fun h ↦ hb (funext fun i ↦ congrFun h (Opposite.op i))
  rw [closure_affineZariski_eq_zariskiClosure, zariskiClosure_apply] at hcl ⊢
  apply Set.Subset.antisymm
  · intro x hx
    exact hx _ (zero_of_rank (Q := reciprocalFiniteQuiver Q) (oppositeSchofieldIndex τ) hn)
  intro x hx
  have hx' : (x ∘ e) ∘ e.symm = x := by funext i; simp
  have hz : eval (x ∘ e) (determinantPolynomial τ) = 0 := by
    apply (eval_opposite_determinant_zero_iff τ (x ∘ e)).mp
    rw [show (x ∘ e) ∘ e.symm = x from hx']
    exact hx
  have hy : x ∘ e ∈ zeroLocus ℂ (vanishingIdeal ℂ (rankLocus (k := ℂ) s t b)) := by
    rw [hcl]
    exact hz
  intro g hg
  have he : rename e.symm g ∈ vanishingIdeal ℂ (rankLocus (k := ℂ) s t b) := by
    intro w hw
    rw [aeval_eq_eval, eval_rename]
    exact hg _ (rankLocus_opposite s t b w hw)
  have hh := hy _ he
  rw [aeval_eq_eval, eval_rename, hx'] at hh
  exact hh

private theorem weight_of_decomposition
    (hp : Pair.IsReduced ⟨Q, s, t⟩) (hs : s = a + b) (ht : t = b + c)
    (hExt : genericExt b c ℂ = 0)
    (τ : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial τ))
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) s t b) = {x | eval x (determinantPolynomial τ) = 0}) :
    eulerForm Q.Vertex (fun i ↦ (s i : ℤ)) (fun i ↦ (c i : ℤ)) ≤
      ((Pair.coeff ⟨Q, s, t⟩ - 1 : ℕ) : ℤ) ^ 2 := by
  subst s t
  have h := target_extension_weight hp hExt τ hir hcl
  rwa [eulerWeightLeft_eq_coordLeftEulerWeight, Reduction.weight_coordLeftEulerWeight] at h

open Reduction in
/-- Removing the common image of an interior component removes a vector
of bounded self-Euler degree whenever the determinant is irreducible. -/
theorem image_degree_and_hom_le_of_irreducible
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hb : b ≠ 0)
    (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0)
    (hr : IsPositivePair a c)
    (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial τ))
    {f : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ} (hf : Irreducible f)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x f = 0}) :
    srcDeg b ≤ 1 + 2 * ((Pair.coeff ⟨Q, a + b, b + c⟩ - 1 : ℕ) : ℤ) ^ 2 ∧
    genericHom a b ℂ ≤ (Pair.coeff ⟨Q, a + b, b + c⟩ - 1) ^ 2 ∧
    genericHom b c ℂ ≤ (Pair.coeff ⟨Q, a + b, b + c⟩ - 1) ^ 2 := by
  let p : Pair := ⟨Q, a + b, b + c⟩
  have he := hcl.trans (zeros_eq_of_irreducible_dvd hf hir (mixed_dvd_any_index τ hf hb hcl))
  have hu := target_extension_weight hp hbc τ hir he
  rw [eulerWeightLeft_eq_coordLeftEulerWeight, weight_coordLeftEulerWeight] at hu
  let op (d : Q.Vertex → ℕ) := fun i : Q.Vertexᵒᵖ ↦ d i.unop
  have hv := weight_of_decomposition (Q := reciprocalFiniteQuiver Q)
    (s := op (b + c)) (t := op (a + b))
    (a := op c) (b := op b) (c := op a) (reciprocalPair_reduced p hp)
    (add_comm (op b) (op c)) (add_comm (op a) (op b))
    (genericExt_opposite_eq_zero hab) (oppositeSchofieldIndex τ)
    (irreducible_opposite_determinant τ hir) (opposite_rank_closure τ hb he)
  change eulerForm Q.Vertexᵒᵖ (fun i ↦ ((b + c) i.unop : ℤ)) (fun i ↦ (a i.unop : ℤ)) ≤
    (((reciprocalPair p).coeff - 1 : ℕ) : ℤ) ^ 2 at hv
  rw [eulerForm_opposite_nat a (b + c), reciprocalPair_coeff] at hv
  have h0 := hp.1.1.1
  change eulerForm Q.Vertex (fun i ↦ ((a + b) i : ℤ)) (fun i ↦ ((b + c) i : ℤ)) = 0 at h0
  have hr0 := hr.1
  change _ ≤ ((p.coeff - 1 : ℕ) : ℤ) ^ 2 at hu
  have hadd (x y z : Q.Vertex → ℕ) :
      eulerForm Q.Vertex (fun i ↦ ((x + y) i : ℤ)) (fun i ↦ (z i : ℤ)) =
        eulerForm Q.Vertex (fun i ↦ (x i : ℤ)) (fun i ↦ (z i : ℤ)) +
        eulerForm Q.Vertex (fun i ↦ (y i : ℤ)) (fun i ↦ (z i : ℤ)) := by
    simpa only [Pi.add_apply, Nat.cast_add] using!
      eulerForm_add_left (fun i ↦ (x i : ℤ)) (fun i ↦ (y i : ℤ)) (fun i ↦ (z i : ℤ))
  rw [hadd] at hu
  rw [eulerForm_add_right_nat] at hv
  rw [hadd, eulerForm_add_right_nat, eulerForm_add_right_nat] at h0
  have h₁ := genericHom_sub_genericExt a b ℂ
  have h₂ := genericHom_sub_genericExt b c ℂ
  rw [hab, Nat.cast_zero, sub_zero] at h₁
  rw [hbc, Nat.cast_zero, sub_zero] at h₂
  refine ⟨?_, ?_, ?_⟩
  · change srcDeg b ≤ 1 + 2 * ((p.coeff - 1 : ℕ) : ℤ) ^ 2
    unfold srcDeg
    linarith
  · change genericHom a b ℂ ≤ (p.coeff - 1) ^ 2
    exact_mod_cast (show (genericHom a b ℂ : ℤ) ≤ ((p.coeff - 1 : ℕ) : ℤ) ^ 2 by linarith)
  change genericHom b c ℂ ≤ (p.coeff - 1) ^ 2
  exact_mod_cast (show (genericHom b c ℂ : ℤ) ≤ ((p.coeff - 1 : ℕ) : ℤ) ^ 2 by linarith)

/-- Removing the common image of an interior component removes a vector
of bounded self-Euler degree whenever the determinant is irreducible. -/
theorem image_degree_le_of_irreducible
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hb : b ≠ 0)
    (hab : genericExt a b ℂ = 0) (hbc : genericExt b c ℂ = 0)
    (hr : IsPositivePair a c)
    (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial τ))
    {f : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ} (hf : Irreducible f)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x f = 0}) :
    srcDeg b ≤ 1 + 2 * ((Pair.coeff ⟨Q, a + b, b + c⟩ - 1 : ℕ) : ℤ) ^ 2 := by
  exact (image_degree_and_hom_le_of_irreducible hp hb hab hbc hr τ hir hf hcl).1

/-- The same common image has bounded degree and, at coefficient four,
leaves a residual pair of coefficient one. -/
theorem bounded_rank_image_of_interior (p : Pair) (hp : p.IsReduced)
    (hi : InteriorMixedComponent p) (hir : p.DetIrreducible) :
    ∃ a b c : p.quiver.Vertex → ℕ,
      p.source = a + b ∧ p.target = b + c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      genericExt a b ℂ = 0 ∧ genericExt b c ℂ = 0 ∧ IsPositivePair a c ∧
      srcDeg b ≤ 1 + 2 * ((p.coeff - 1 : ℕ) : ℤ) ^ 2 ∧
      genericHom a b ℂ ≤ (p.coeff - 1) ^ 2 ∧ genericHom b c ℂ ≤ (p.coeff - 1) ^ 2 ∧
      (p.coeff ≤ 4 → circ ℂ a c = 1) ∧
      ∃ τ : AIdx p.source p.target ≃ VIdx p.source p.target,
        Irreducible (determinantPolynomial τ) ∧
        @closure _ (affineZariskiTopology ℂ _)
          (rankLocus (k := ℂ) p.source p.target b) =
            {x | eval x (determinantPolynomial τ) = 0} := by
  obtain ⟨τ, hir⟩ := hir
  obtain ⟨_, f, b, hf, _, _, hs, ht, ha, hb, hc, hab, hbc, hcl⟩ := hi
  have hr := residual_positive_of_rank_closure hp.1.1 hs ht hb hab hbc hf hcl
  have h₁ : p.source = p.source - b + b :=
    funext fun i ↦ (Nat.sub_add_cancel (hs i)).symm
  have h₂ : p.target = b + (p.target - b) :=
    funext fun i ↦ (Nat.add_sub_of_le (ht i)).symm
  have hfour := fun hk ↦ residual_circ_one_of_le_four p hp hk _ _ _ h₁ h₂ ha hb hc hab hbc hr
  have hz := hcl.trans (zeros_eq_of_irreducible_dvd hf hir (mixed_dvd_any_index τ hf hb hcl))
  refine ⟨_, b, _, h₁, h₂, ha, hb, hc, hab, hbc, hr, ?_⟩
  suffices srcDeg b ≤ 1 + 2 * ((p.coeff - 1 : ℕ) : ℤ) ^ 2 ∧
      genericHom (p.source - b) b ℂ ≤ (p.coeff - 1) ^ 2 ∧
      genericHom b (p.target - b) ℂ ≤ (p.coeff - 1) ^ 2 from
    ⟨this.1, this.2.1, this.2.2, hfour, τ, hir, hz⟩
  clear hfour hs ht ha hc
  generalize p.source - b = a at h₁ hab hr ⊢
  generalize p.target - b = c at h₂ hbc hr ⊢
  rcases p with ⟨Q, s, t⟩
  change Q.Vertex → ℕ at a b c
  change s = a + b at h₁
  change t = b + c at h₂
  subst s t
  exact image_degree_and_hom_le_of_irreducible hp hb hab hbc hr τ hir hf hcl

/-- The same common image has bounded degree and, at coefficient four,
leaves a residual pair of coefficient one. -/
theorem bounded_image_of_interior (p : Pair) (hp : p.IsReduced)
    (hi : InteriorMixedComponent p) (hir : p.DetIrreducible) :
    ∃ a b c : p.quiver.Vertex → ℕ,
      p.source = a + b ∧ p.target = b + c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      genericExt a b ℂ = 0 ∧ genericExt b c ℂ = 0 ∧ IsPositivePair a c ∧
      srcDeg b ≤ 1 + 2 * ((p.coeff - 1 : ℕ) : ℤ) ^ 2 ∧
      (p.coeff ≤ 4 → circ ℂ a c = 1) := by
  obtain ⟨a, b, c, hs, ht, ha, hb, hc, hab, hbc, hr, hd, _, _, hfour, _⟩ :=
    bounded_rank_image_of_interior p hp hi hir
  exact ⟨a, b, c, hs, ht, ha, hb, hc, hab, hbc, hr, hd, hfour⟩

end StretchedLRFiniteness.Skeleton
