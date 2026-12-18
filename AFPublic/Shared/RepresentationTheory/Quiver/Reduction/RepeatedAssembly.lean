/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedFactor
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import AFPublic.Shared.Combinatorics.LatticePoints.SimplexGrowth
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDegree
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Multiplicity
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Repeated-factor assembly before squarefreeness

## Main declarations

* `stableMultiplicityFamily_of_double_decomposition`: construct the repeated stable family.
* `lrDim_eq_zero_of_stretch_eq_one`: the elementary degree-zero consequence of Fulton.
* `repeatedFactorNumerics_of_stableMultiplicityFamily`: the full numerical certificate.
* `squaredFactorHasRepeatedNumerics_of_spanning_comparison`: nonvacuous B9.
* `no_squared_factor_of_large_degree_of_spanning_comparison`: the large-degree obstruction.

Source: companion `reduction-theorem-2` and `reduction-squarefreeness-of-unit-sections`;
Derksen--Weyman, arXiv:math/0608288v2, Theorems 2.3 and 2.23 and Proposition 3.3.
All geometric and invariant-theoretic hypotheses are explicit. No squarefreeness premise
is used in constructing the repeated-factor certificate.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open LittlewoodRichardson

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- With sincerity and acyclicity, a positive circle coefficient has the prescribed
perpendicular dimensions, rather than only a target with the same supported weight. -/
theorem euler_hom_eq_zero_of_circ_pos {a d : Q → ℕ} {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (hDS : DeterminantalSpanning ℂ a)
    (ha : ∀ v, 0 < a v) (hd : 0 < circ ℂ a d) :
    eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0 ∧
      genericHom a d ℂ = 0 := by
  obtain ⟨e, _, hw, he, hH, _⟩ := hDS.exists_data
    ((circ_pos_iff_semiInvariants_ne_bot hDS d).mp hd)
  have hde : d = e := eulerWeightRight_injective_of_acyclic hQ
    (funext fun v ↦ hw v (Nat.ne_of_gt (ha v)))
  subst e
  exact ⟨he, hH⟩

/-- Stable decompositions extended to the zero dimension by an empty family. -/
theorem exists_stable_decomposition_with_zero {a d : Q → ℕ}
    (hSD : EffectiveStableDecomposition a)
    (hE : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0)
    (hH : genericHom a d ℂ = 0) :
    ∃ (n : ℕ) (u : Fin n → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i))
      (m : Fin n → ℕ),
      (∀ i, 0 < m i) ∧ (∀ i, IsDimensionStable (leftEulerWeight a) (U i)) ∧
      d = fun v ↦ ∑ i, m i * u i v := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, Fin.elim0, (fun i ↦ Fin.elim0 i), Fin.elim0,
      (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i), by funext v; simp⟩
  · obtain ⟨n, u, U, m, _, hm, _, hU, ht⟩ := hSD d hd hE hH
    exact ⟨n, u, U, m, hm, hU, ht⟩

/-- Two copies of a nonzero effective dimension and an effective complement produce
an actual repeated stable family. Equal dimensions are merged using stable representatives. -/
theorem stableMultiplicityFamily_of_double_decomposition {a b e C : Q → ℕ}
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning ℂ a) (ha : ∀ v, 0 < a v)
    (hSD : EffectiveStableDecomposition a) (he0 : e ≠ 0)
    (he : 0 < circ ℂ a e) (hC : 0 < circ ℂ a C) (hb : b = C + 2 • e) :
    Nonempty (StableMultiplicityFamily a b) := by
  obtain ⟨heE, heH⟩ := euler_hom_eq_zero_of_circ_pos hQ hDS ha he
  obtain ⟨hCE, hCH⟩ := euler_hom_eq_zero_of_circ_pos hQ hDS ha hC
  obtain ⟨n, u, U, m, hn, hm, _, hU, ht⟩ := hSD e he0 heE heH
  obtain ⟨l, v, V, r, hr, hV, hs⟩ := exists_stable_decomposition_with_zero hSD hCE hCH
  let w : Fin n ⊕ Fin l → Q → ℕ := Sum.elim u v
  let W : ∀ i, CoordRep ℂ Q (w i) := fun i ↦ Sum.casesOn i U V
  let t : Fin n ⊕ Fin l → ℕ := Sum.elim (fun i ↦ 2 * m i) r
  apply merge_stable_families w W t
  · intro i
    cases i with
    | inl i => exact Nat.mul_pos (by decide) (hm i)
    | inr i => exact hr i
  · intro i
    cases i with
    | inl i => exact hU i
    | inr i => exact hV i
  · rw [hb, ht, hs]
    funext x
    simp only [Fintype.sum_sum_type, w, t, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    ring
  · exact ⟨Sum.inl ⟨0, hn⟩, by
      change 2 ≤ 2 * m ⟨0, hn⟩
      have := hm ⟨0, hn⟩
      lia⟩

/-- Effectivity is preserved by nonnegative scalar multiplication. -/
theorem circ_nsmul_pos {a d : Q → ℕ} (hDS : DeterminantalSpanning ℂ a)
    (hd : 0 < circ ℂ a d) (N : ℕ) : 0 < circ ℂ a (N • d) := by
  apply (circ_pos_iff_semiInvariants_ne_bot hDS _).mpr
  rw [eulerWeightRight_nsmul]
  exact semiInvariants_nsmul_ne_bot_of_ne_bot
    ((circ_pos_iff_semiInvariants_ne_bot hDS d).mp hd) N

/-- Every nonnegative sum of effective dimensions is effective, including the empty sum. -/
theorem circ_weighted_sum_pos {I : Type} [Fintype I] {a : Q → ℕ}
    (hDS : DeterminantalSpanning ℂ a) (u : I → Q → ℕ)
    (hu : ∀ i, 0 < circ ℂ a (u i)) (n : I → ℕ) :
    0 < circ ℂ a (fun v ↦ ∑ i, n i * u i v) := by
  classical
  have hsum : ∀ s : Finset I, 0 < circ ℂ a (∑ i ∈ s, n i • u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      apply (circ_pos_iff_semiInvariants_ne_bot hDS _).mpr
      simpa only [Finset.sum_empty, eulerWeightRight_zero] using
        (semiInvariants_zero_ne_bot (k := ℂ) (α := a))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact circ_add_pos hDS (circ_nsmul_pos hDS (hu i) (n i)) ih
  have hdim : (∑ i, n i • u i) = (fun v ↦ ∑ i, n i * u i v) := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hdim]
  exact hsum Finset.univ

/-- Multiplication by a nonzero section gives monotonicity along an effective addition. -/
theorem circ_le_circ_add {a x y : Q → ℕ} (hDS : DeterminantalSpanning ℂ a)
    (hy : 0 < circ ℂ a y) : circ ℂ a x ≤ circ ℂ a (x + y) := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((circ_pos_iff_semiInvariants_ne_bot hDS y).mp hy)
  unfold circ
  rw [eulerWeightRight_add x y]
  exact finrank_semiInvariants_le_add (θ := eulerWeightRight x) hDS hs hs0

/-- Constant positive stretching has zero polytope dimension, by elementary lattice growth. -/
theorem lrDim_eq_zero_of_stretch_eq_one (lam mu nu : YoungDiagram)
    (h : ∀ N : ℕ, 1 ≤ N → lrStretch lam mu nu N = 1) : lrDim lam mu nu = 0 := by
  let r := lrRank lam mu nu
  have h₁ : lam.colLen 0 ≤ r := le_max_left _ _
  have h₂ : mu.colLen 0 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : nu.colLen 0 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  let P := lrPolytopeAt r lam mu nu
  obtain ⟨z, hz⟩ := nonempty_intPoints_lrPolytopeAt h₁ h₂ h₃ (by rw [h 1 le_rfl]; decide)
  have hbound : Module.finrank ℚ (vectorSpan ℚ P.toSet) ≤ 0 := by
    apply LatticeCount.finrank_vectorSpan_le_of_encard_dilate_le P.convex_toSet
      ⟨_, LatticeCount.mem_intPoints.mp hz⟩ (C := 1) (e := 0)
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [← (P.finite_intPoints hN).cast_ncard_eq]
    change ((P.ehrhart N : ℕ) : ℕ∞) ≤ _
    rw [ehrhart_lrPolytopeAt h₁ h₂ h₃ hN, h N hN]
    simp
  exact Nat.eq_zero_of_le_zero hbound

/-- The fixed-source consequence of ordinary LR subpair realizations needed here.
Only the reciprocal ray is used by this reduction. -/
def HasReciprocalLRSubpairRealizations (a : Q → ℕ) : Prop :=
  ∀ d : Q → ℕ,
    eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (d v : ℤ)) = 0 →
    genericHom a d ℂ = 0 →
    ∃ lam mu nu : YoungDiagram, ReciprocalLRRealization a d lam mu nu

/-- Construct the entire numerical certificate from an actual repeated stable family.
The target is assumed stable, not squarefree; the gcd-one premise is written explicitly. -/
theorem repeatedFactorNumerics_of_stableMultiplicityFamily {a b : Q → ℕ}
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning ℂ a) (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : HasReciprocalLRSubpairRealizations a)
    (hFulton : ∀ d : Q → ℕ, ReciprocalFultonAt (k := ℂ) a d)
    (F : StableMultiplicityFamily a b) : Nonempty (RepeatedFactorNumerics a b) := by
  classical
  let := F.indexFintype
  obtain ⟨i₁, hi₁⟩ := F.repeated
  obtain ⟨i₀, _, hmax⟩ := Finset.univ.exists_max_image F.m ⟨i₁, Finset.mem_univ _⟩
  let M := F.m i₀
  have hM : 2 ≤ M := hi₁.trans (hmax i₁ (Finset.mem_univ _))
  have heff : ∀ i, 0 < circ ℂ a (F.u i) := fun i ↦
    circ_pos_of_stable hDS (F.U i) (F.stable i)
  let b₀ : Q → ℕ := fun v ↦ ∑ i, F.u i v
  have hb₀ : 0 < circ ℂ a b₀ := by
    simpa only [one_mul] using circ_weighted_sum_pos hDS F.u heff (fun _ ↦ 1)
  obtain ⟨hb₀E, hb₀H⟩ := euler_hom_eq_zero_of_circ_pos hQ hDS ha hb₀
  obtain ⟨lam, mu, nu, hreal⟩ := hLR b₀ hb₀E hb₀H
  have hunit : lrStretch lam.transpose mu.transpose nu.transpose 1 = circ ℂ a b₀ := by
    simpa only [one_smul] using hreal 1 le_rfl
  let n : F.Index → ℕ := fun i ↦ if i = i₀ then 1 else F.m i
  have hn : ∀ i, 1 ≤ n i := by
    intro i
    by_cases hi : i = i₀
    · simp [n, hi]
    · simpa [n, hi] using Nat.succ_le_of_lt (F.positive i)
  let C : Q → ℕ := fun v ↦ ∑ i, n i * F.u i v
  let r : Q → ℕ := fun v ↦ ∑ i, (n i - 1) * F.u i v
  have hC : 0 < circ ℂ a C := circ_weighted_sum_pos hDS F.u heff n
  have hr : 0 < circ ℂ a r := circ_weighted_sum_pos hDS F.u heff (fun i ↦ n i - 1)
  have hCb₀ : C = b₀ + r := by
    funext v
    simp only [C, b₀, r, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hni := hn i
    rw [show n i = 1 + (n i - 1) by lia, add_mul, one_mul,
      Nat.add_sub_cancel_left]
  have hstart : circ ℂ a b₀ ≤ circ ℂ a C := by
    rw [hCb₀]
    exact circ_le_circ_add hDS hr
  have htotal : b = C + (M - 1) • F.u i₀ := by
    refine F.total.trans ?_
    funext v
    change (∑ i, F.m i * F.u i v) =
      (∑ i, n i * F.u i v) + (M - 1) * F.u i₀ v
    calc
      _ = ∑ i, (n i + if i = i₀ then M - 1 else 0) * F.u i v := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        by_cases hi : i = i₀
        · subst i
          simp only [n, ite_true]
          change M = 1 + (M - 1)
          lia
        · simp [n, hi]
      _ = _ := by
        simp [add_mul, Finset.sum_add_distrib, ite_mul]
  have hmult := multiplicity_le_of_effective_segment hQ hDS ha htotal
    (Or.inr hC) (F.stable i₀).1 (heff i₀) hM hgcd hstart
  have hu : ∀ i, ∃ v, 0 < F.u i v := by
    intro i
    by_contra! h
    apply (F.stable i).1
    funext v
    exact Nat.eq_zero_of_le_zero (h v)
  have hbStable : ∃ B : CoordRep ℂ Q (fun v ↦ ∑ i, F.m i * F.u i v),
      IsDimensionStable (leftEulerWeight a) B := by
    rwa [← F.total]
  have hconnected : CutStronglyConnected (fun i j ↦ 0 < extArrows F.U i j) := by
    have hc := localExt_cutStronglyConnected F.u F.U F.m (leftEulerWeight a)
      F.positive hu (fun i ↦ (F.stable i).2.1) hbStable
    simpa only [extArrows, Nat.cast_pos] using hc
  refine ⟨{
    Index := F.Index
    indexFintype := F.indexFintype
    index_nonempty := ⟨i₀⟩
    u := F.u
    U := F.U
    dim_nonzero := fun i ↦ (F.stable i).1
    nonisomorphic := F.nonisomorphic
    stable := F.stable
    weight_zero := fun i ↦ (F.stable i).2.1
    connected := hconnected
    hom_delta := finrank_homSpace_stable_family F.u F.U F.stable F.nonisomorphic
    mult := fun i ↦ (F.m i : ℤ)
    maxMult := (M : ℤ)
    mult_bound := ?_
    repeated := by exact_mod_cast hM
    max_attained := ⟨i₀, rfl⟩
    total := ?_
    lam := lam
    mu := mu
    nu := nu
    realization := hreal
    coefficient_pos := by rwa [hunit]
    multiplicity_bound := by rw [hunit]; exact hmult
    fulton := ?_ }⟩
  · intro i
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hmax i (Finset.mem_univ _)⟩
  · funext v
    have heq := congrFun F.total v
    exact_mod_cast heq
  · intro h1
    have hb1 : circ ℂ a b₀ = 1 := hunit.symm.trans h1
    apply lrDim_eq_zero_of_stretch_eq_one
    intro N hN
    rw [hreal N hN]
    exact hFulton b₀ hb1 N (by lia)

/-- Nonvacuous B9: a squared factor gives repeated numerics under pre-squarefreeness
hypotheses. The numerical slice is not needed to construct the certificate. -/
theorem squaredFactorHasRepeatedNumerics_of_stableDecomposition {a b : Q → ℕ}
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : DeterminantalSpanning ℂ a) (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : HasReciprocalLRSubpairRealizations a)
    (hSD : EffectiveStableDecomposition a)
    (hFulton : ∀ d : Q → ℕ, ReciprocalFultonAt (k := ℂ) a d) :
    SquaredFactorHasRepeatedNumerics a b := by
  intro s hs hs0 f hf hdiv
  obtain ⟨e, C, he0, hb, he, hC⟩ :=
    exists_effective_double_decomposition_of_sq_dvd hQ hDS ha hs hs0 hf hdiv
  obtain ⟨F⟩ := stableMultiplicityFamily_of_double_decomposition hQ hDS ha hSD he0 he hC hb
  exact repeatedFactorNumerics_of_stableMultiplicityFamily hQ hDS ha hgcd hstable hLR hFulton F

/-- The certificate theorem with reciprocal Fulton discharged by transposition.
The two DS families and two supported span comparisons are retained explicitly. -/
theorem squaredFactorHasRepeatedNumerics_of_spanning_comparison {a b : Q → ℕ}
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ d : Q → ℕ, DeterminantalSpanning ℂ d)
    (hDop : ∀ d : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ d)
    (hC : SupportedDeterminantSpanComparison ℂ Q)
    (hCop : SupportedDeterminantSpanComparison ℂ Qᵒᵖ)
    (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : HasReciprocalLRSubpairRealizations a)
    (hSD : EffectiveStableDecomposition a) : SquaredFactorHasRepeatedNumerics a b := by
  exact squaredFactorHasRepeatedNumerics_of_stableDecomposition hQ (hD a) ha hgcd hstable
    hLR hSD (fun d ↦ reciprocalFultonAt_of_spanning_comparison hQ hD hDop hC hCop a d)

/-- The large-degree obstruction with only stable decomposition and the numerical slice
as geometric inputs. All invariant-theory and LR dictionary hypotheses remain visible. -/
theorem no_squared_factor_of_large_degree_of_spanning_comparison
    {a b : Q → ℕ} {D : ℕ} {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ d : Q → ℕ, DeterminantalSpanning ℂ d)
    (hDop : ∀ d : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ d)
    (hC : SupportedDeterminantSpanComparison ℂ Q)
    (hCop : SupportedDeterminantSpanComparison ℂ Qᵒᵖ)
    (ha : ∀ v, 0 < a v)
    (hgcd : ∀ p : MvPolynomial (RepVar a) ℂ, Irreducible p →
      ∃ s ∈ semiInvariants ℂ a (eulerWeightRight b), ¬ p ∣ s)
    (hstable : ∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B)
    (hLR : HasReciprocalLRSubpairRealizations a)
    (hSD : EffectiveStableDecomposition a)
    (hslice : localQuiver_cycleDimension_le_lrDim (Q := Q))
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hq : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0)
    (hlarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) <
      1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ))) :
    ∀ s ∈ semiInvariants ℂ a (eulerWeightRight b), s ≠ 0 →
      ∀ f : MvPolynomial (RepVar a) ℂ, ¬ IsUnit f → ¬ f ^ 2 ∣ s := by
  exact no_squared_factor_of_large_degree hslice
    (squaredFactorHasRepeatedNumerics_of_spanning_comparison hQ hD hDop hC hCop ha hgcd
      hstable hLR hSD) hsmall hq hlarge

end Quiver.RepSpace.Reduction
