/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GeometricRelation
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FlatChart
public import AFPublic.Shared.RingTheory.MvPolynomial.FlatCoefficients
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentCoprime
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveIrreducible
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphIndependent
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphSections
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionWeight
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Restricting one member of an ordered pair of solutions

In the ordered incidence of `factors-proposition-3`, vary the extension
defining the first quotient. The other mark does not use these variables.
We study factors independent of this extension.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

section Restrict

variable {σ τ υ ι K : Type} [Fintype ι] [Field K] [Algebra ℂ K]

/-- Retain the source variables and insert polynomial target evaluations. -/
@[expose] noncomputable def partnerRestriction
    (f : ι → MvPolynomial σ ℂ) (w : ι → MvPolynomial υ K) :
    MvPolynomial (σ ⊕ υ) K :=
  ∑ i, rename Sum.inl (MvPolynomial.map (algebraMap ℂ K) (f i)) * rename Sum.inr (w i)

private theorem specialize_product {k : Type} [Field k]
    (x : σ → k) (f : MvPolynomial σ k) (g : MvPolynomial τ k) :
    specializeRight x (rename Sum.swap (rename Sum.inl f * rename Sum.inr g)) =
      C (eval x f) * g := by
  have hh : (specializeRight x (σ := τ)).comp (rename Sum.inr).toRingHom = C.comp (eval x) := by
    apply ringHom_ext <;> simp [specializeRight]
  have hr : rename Sum.swap (rename Sum.inl f : MvPolynomial (σ ⊕ τ) k) =
      rename Sum.inr f := by rw [rename_rename]; rfl
  rw [map_mul, hr, rename_swap_rename_inr, map_mul, specializeRight_rename_inl]
  exact congrArg (· * g) (RingHom.congr_fun hh f)

local notation "R" => MvPolynomial υ K
local notation "L" => FractionRing R
local notation "η" => algebraMap R L

theorem partner_value (f : ι → MvPolynomial σ ℂ) (g : ι → MvPolynomial τ ℂ)
    (w : ι → R) (y : τ → L) (hw : ∀ i, η (w i) = aeval y (g i)) (x : σ → ℂ) :
    η (specializeRight (algebraMap ℂ K ∘ x) (rename Sum.swap (partnerRestriction f w))) =
      aeval y (specializeRight x
        (rename Sum.swap (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i)))) := by
  simp only [partnerRestriction, map_sum, specialize_product]
  simp only [map_mul, hw, aeval_C]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h : eval (algebraMap ℂ K ∘ x) (MvPolynomial.map (algebraMap ℂ K) (f i)) =
      algebraMap ℂ K (eval x (f i)) := by
    have he : (eval (algebraMap ℂ K ∘ x)).comp (MvPolynomial.map (algebraMap ℂ K)) =
        (algebraMap ℂ K).comp (eval x) := by
      apply ringHom_ext <;> simp
    exact RingHom.congr_fun he _
  rw [h]
  exact (IsScalarTower.algebraMap_apply ℂ K L _).symm

end Restrict

variable {Q : FiniteAcyclicQuiver} {s b c : Q.Vertex → ℕ} {n : ℕ} {ε : Type}

local notation "A" => MvPolynomial (FreeGraphVar ε b c) ℂ
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx c b) F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "y" => chartMap (freeGraphPoint ℂ ε b c)
local notation "V" => semiInvariants ℂ (b + c) (eulerWeightLeft s)

set_option maxHeartbeats 600000 in
-- The specialization compares evaluation maps through two successive fraction fields.
private theorem restriction_primitive
    (hp : Pair.IsReduced ⟨Q, s, b + c⟩) (hExt : genericExt b c ℂ = 0)
    (τ : AIdx s (b + c) ≃ VIdx s (b + c)) (hir : Irreducible (determinantPolynomial τ))
    (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ s (eulerWeightRight (b + c))))
    (E : Module.Basis (Fin (n + 1)) ℂ V)
    (he : determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val)
    (hspan : targetEvaluationSpan (determinantPolynomial τ) = V)
    (W : MvPolynomial (RepVar (b + c)) ℂ →+* P)
    (hw : ∀ g ∈ V, ρ (W g) = aeval y g)
    (hg : ∀ d : P, (∀ g ∈ V, d ∣ W g) → IsUnit d)
    (ht : ∀ g, (W g).totalDegree = (chartExtensionRestriction ℂ b c g).totalDegree)
    (hm : ∃ j : ChartDiagonalField ℂ b c →+* F, ∀ g,
      W g = MvPolynomial.map j (chartExtensionRestriction ℂ b c g))
    (hpos : 0 < weight (eulerWeightLeft s) c) :
    let T := partnerRestriction (fun i ↦ (B i).val) (fun i ↦ W (E i).val)
    Irreducible T ∧ ∀ r : MvPolynomial (RepVar s) F, rename Sum.inl r ∣ T → IsUnit r := by
  intro T
  have hh := geometric_determinant_irreducible τ hp.2.1 hp.2.2.2.2.1 hir
  rw [he] at hh
  have hj : Irreducible (genericRight T) := by
    have hu := irreducible_pairing_of_independent_target (fun i ↦ (B i).val)
      (fun i ↦ (E i).val) hh y (independent_chartMap_freeGraphPoint ε hExt)
    have hmap (i : Fin (n + 1)) :
        MvPolynomial.map (algebraMap F Ω) (MvPolynomial.map (algebraMap ℂ F) (B i).val) =
        MvPolynomial.map (algebraMap ℂ Ω) (B i).val := by
      rw [map_map, ← IsScalarTower.algebraMap_eq ℂ F Ω]
    unfold T partnerRestriction
    rw [map_sum]
    simp_rw [map_mul, genericRight_rename_inl, genericRight_rename_inr, hmap,
      fun i ↦ hw _ (E i).property]
    simp only [smul_eq_C_mul] at hu
    exact (iff_of_eq (congrArg Irreducible
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))).mpr hu
  let z := fun x : RepVar s → ℂ ↦ specializeRight x (rename Sum.swap (determinantPolynomial τ))
  have hz (x) : z x ∈ V := hspan ▸ Submodule.subset_span (Set.mem_range_self x)
  have heval (x) :
      specializeRight (algebraMap ℂ F ∘ x) (rename Sum.swap T) = W (z x) := by
    apply IsFractionRing.injective P Ω
    rw [hw _ (hz x)]
    unfold z
    rw [he]
    exact partner_value _ (fun i ↦ (E i).val) _ y (fun i ↦ hw _ (E i).property) x
  have hu (d : P) (hd : ¬ IsUnit d) : ∃ x, ¬ d ∣ W (z x) := by
    by_contra! h
    apply hd
    apply hg
    intro g hv
    rw [← hspan] at hv
    change g ∈ Submodule.span ℂ (Set.range z) at hv
    induction hv using Submodule.span_induction with
    | mem g hm => obtain ⟨x, rfl⟩ := hm; exact h x
    | zero => rw [map_zero]; exact dvd_zero d
    | add f g _ _ hf hh => rw [map_add]; exact dvd_add hf hh
    | smul a g _ h => rw [smul_eq_C_mul, map_mul]; exact dvd_mul_of_dvd_right h _
  have hi : Irreducible T := by
    apply irreducible_of_genericRight_of_gcdOne hj
    intro d hd
    obtain ⟨x, hx⟩ := hu d hd.not_isUnit
    exact ⟨algebraMap ℂ F ∘ x, by rw [heval]; exact hx⟩
  refine ⟨hi, isUnit_of_rename_inl_dvd_of_positive_specialization hi ?_⟩
  obtain ⟨x, hx⟩ := hu 0 not_isUnit_zero
  rw [zero_dvd_iff] at hx
  refine ⟨algebraMap ℂ F ∘ x, ?_⟩
  rw [heval, ht]
  have hn : chartExtensionRestriction ℂ b c (z x) ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hm
    exact hx (by rw [hj, h0, map_zero])
  exact_mod_cast hpos.trans_le (weight_le_chartExtensionRestriction_totalDegree (hz x) hn)

section General

variable {σ τ υ ι K : Type} [Fintype ι] [Field K] [Algebra ℂ K]
local notation "R₀" => MvPolynomial υ K
local notation "L" => FractionRing R₀
local notation "η" => algebraMap R₀ L

theorem generic_partner (f : ι → MvPolynomial σ ℂ) (g : ι → MvPolynomial τ ℂ)
    (w : ι → R₀) (v : τ → L) (hw : ∀ i, η (w i) = aeval v (g i)) :
    genericRight (partnerRestriction f w) =
      aeval (Sum.elim X (C ∘ v) : σ ⊕ τ → MvPolynomial σ L)
        (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i)) := by
  have hh : (aeval (R := ℂ) (X : σ → MvPolynomial σ L)).toRingHom =
      MvPolynomial.map (algebraMap ℂ L) := by
    apply ringHom_ext <;> simp
  have hc : (aeval (R := ℂ) (C ∘ v : τ → MvPolynomial σ L)).toRingHom =
      C.comp (aeval v).toRingHom := by
    apply ringHom_ext <;> simp
  unfold partnerRestriction
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, genericRight_rename_inl, genericRight_rename_inr, map_map,
    ← IsScalarTower.algebraMap_eq ℂ K L, hw, map_mul, aeval_rename, aeval_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact congrArg₂ (· * ·) (RingHom.congr_fun hh (f i)).symm (RingHom.congr_fun hc (g i)).symm

omit [Algebra ℂ K] in
/-- After flat base change in the source coordinates, any nonzero polynomial in a
disjoint extension block remains relatively prime to the first determinant. -/
theorem isRelPrime_of_flat_separate {S δ : Type} [CommRing S] [IsDomain S] [Infinite K]
    [Algebra (MvPolynomial σ K) S] [Module.Flat (MvPolynomial σ K) S]
    {T : MvPolynomial (σ ⊕ υ) K} (hn : T ≠ 0)
    (hp : ∀ r : MvPolynomial σ K, rename Sum.inl r ∣ T → IsUnit r)
    {G : MvPolynomial δ S} (hg : G ≠ 0) :
    IsRelPrime (rename Sum.inl (MvPolynomial.map (algebraMap (MvPolynomial σ K) S)
      (sumAlgEquiv K υ σ (rename Sum.swap T)))) (rename Sum.inr G) := by
  refine isRelPrime_independent_of_primitive _ _ ?_ hg (isUnit_of_C_dvd_map_of_flat hn hp)
  intro h
  have h0 := isUnit_of_C_dvd_map_of_flat hn hp (0 : S) (by rw [h]; exact dvd_zero _)
  exact not_isUnit_zero h0

end General

private theorem weight_pos (hp : Pair.IsReduced ⟨Q, s, b + c⟩) (hb : b ≠ 0) (hc : c ≠ 0)
    (hExt : genericExt b c ℂ = 0) : 0 < weight (eulerWeightLeft s) c := by
  obtain ⟨u, hu⟩ := hp.1.2.2.1.exists_point
  have ht := Reduction.isDimensionStable_of_subrep_inequalities _ _ hp.2.2.2.2.1.1 hu.1 hu.2
  have hn : b ≠ b + c := by
    intro he
    apply hc
    funext i
    exact Nat.left_eq_add.mp (congrFun he i)
  have he := (forall_hasSubrepOfDim_iff_genericExt_eq_zero (α := b) (β := c)).mpr
    hExt ((arrowCoords _ _ ℂ).symm u)
  have hneg : weight (eulerWeightLeft s) b < 0 := ht.2.2 b hb hn he
  have hz : weight (eulerWeightLeft s) b + weight (eulerWeightLeft s) c = 0 := by
    simpa only [weight, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib] using ht.2.1
  lia

variable (ε) in
/-- The determinant restricted to a general target flag is an irreducible
polynomial in the source and extension entries. Its coefficients in the
extension variables have no common nonunit source factor. -/
theorem exists_primitive_partner (hp : Pair.IsReduced ⟨Q, s, b + c⟩) (hb : b ≠ 0) (hc : c ≠ 0)
    (hExt : genericExt b c ℂ = 0)
    (τ : AIdx s (b + c) ≃ VIdx s (b + c)) (hir : Irreducible (determinantPolynomial τ)) :
    ∃ T : MvPolynomial (RepVar s ⊕ AIdx c b) F,
      genericRight T =
        aeval (Sum.elim X (C ∘ y) : RepVar s ⊕ RepVar (b + c) → MvPolynomial (RepVar s) Ω)
          (determinantPolynomial τ) ∧
      Irreducible T ∧ ∀ r : MvPolynomial (RepVar s) F, rename Sum.inl r ∣ T → IsUnit r := by
  let p : Pair := ⟨Q, s, b + c⟩
  have hpos := three_le_coeff_of_reduced p hp
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  have hspan := (targetEvaluationSpan_determinantPolynomial τ).trans hr
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show p.coeff ≠ 0 by lia)
  have he : ∃ (B : Module.Basis (Fin (m + 1)) ℂ (semiInvariants ℂ s (eulerWeightRight (b + c))))
      (E : Module.Basis (Fin (m + 1)) ℂ V),
      determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val := by
    change p.coeff = m + 1 at hm
    rw [← hm]
    exact exists_evaluation_bases (determinantPolynomial τ)
      ((sourceEvaluationSpan_determinantPolynomial τ).trans hl) hspan
  obtain ⟨B, E, he⟩ := he
  have hne : V ≠ ⊥ := by
    intro hz
    exact E.ne_zero 0 (Subtype.ext (show (E 0).val = 0 from hz.le (E 0).property))
  obtain ⟨W, hw, hg, ht, hm⟩ := freeGraphSections_with_map ε _ hExt hne hp.2.2.2.2.2.2.2.1
  refine ⟨partnerRestriction (fun i ↦ (B i).val) (fun i ↦ W (E i).val), ?_,
    restriction_primitive hp hExt τ hir B E he hspan W hw hg ht hm (weight_pos hp hb hc hExt)⟩
  rw [he]
  exact generic_partner _ (fun i ↦ (E i).val) _ y (fun i ↦ hw _ (E i).property)

variable {a : Q.Vertex → ℕ}

variable (ε) in
/-- On a source chart where a full Hom minor is invertible, the first
determinant is coprime to every nonzero polynomial in a disjoint block.
The source chart coordinates are allowed as coefficients on both sides. -/
theorem coprime_on_partner_chart (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩)
    (hb : b ≠ 0) (hc : c ≠ 0) (hExt : genericExt b c ℂ = 0)
    (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial τ)) :
    ∃ T : MvPolynomial (RepVar (a + b) ⊕ AIdx c b) F,
      genericRight T =
        aeval (Sum.elim X (C ∘ y) :
          RepVar (a + b) ⊕ RepVar (b + c) → MvPolynomial (RepVar (a + b)) Ω)
          (determinantPolynomial τ) ∧
      ∀ (e : AIdx a b ↪ VIdx a b) (S δ : Type) [CommRing S] [IsDomain S]
        [Algebra (MvPolynomial (ChartVar a b) F) S] [IsLocalization.Away (chartDiagonalMinor F e) S]
        (G : MvPolynomial δ S), G ≠ 0 →
        let φ := (algebraMap (MvPolynomial (ChartVar a b) F) S).comp
          (eval₂Hom C (chartPoly a b F))
        IsRelPrime (rename Sum.inl (MvPolynomial.map φ
          (sumAlgEquiv F (AIdx c b) (RepVar (a + b)) (rename Sum.swap T)))) (rename Sum.inr G) := by
  obtain ⟨T, ht, hi, hprim⟩ := exists_primitive_partner ε hp hb hc hExt τ hir
  refine ⟨T, ht, ?_⟩
  intro e S δ _ _ _ _ G hg φ
  let _ := φ.toAlgebra
  let _ : Module.Flat (MvPolynomial (RepVar (a + b)) F) S :=
    chartMap_flat_at_diagonalMinor F e (L := S)
  exact isRelPrime_of_flat_separate hi.ne_zero hprim hg

end StretchedLRFiniteness.Skeleton
