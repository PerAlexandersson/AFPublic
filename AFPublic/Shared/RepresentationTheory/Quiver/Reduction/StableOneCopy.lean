/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedAssembly
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DirectSum
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Stable one-copy dimensions without a local slice -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open Finset LittlewoodRichardson

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {k : Type*} [Field k] {I : Type} [Fintype I]

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem weight_add_dimension (θ : Q → ℤ) (d e : Q → ℕ) :
    weight θ (d + e) = weight θ d + weight θ e := by
  simp [weight, Nat.cast_add, mul_add, Finset.sum_add_distrib]

omit [∀ i j : Q, Fintype (i ⟶ j)] [Fintype I] in
/-- A subobject supported on a finite set of stable summands has nonpositive weight.
If its weight is nonnegative, each projection-kernel step contributes either zero or one
whole stable factor, so its dimension is a subset sum. Nonisomorphism is unnecessary here. -/
theorem subrep_dimension_eq_sum_subset_of_weight_nonneg [Finite I]
    (u : I → Q → ℕ) (U : ∀ i, CoordRep k Q (u i)) (θ : Q → ℤ)
    (hU : ∀ i, IsDimensionStable θ (U i)) (K : Subrep (piRep U))
    (hw : 0 ≤ weight θ (fun v ↦ Module.finrank k (K.carrier v))) :
    weight θ (fun v ↦ Module.finrank k (K.carrier v)) = 0 ∧
      ∃ s : Finset I, (fun v ↦ Module.finrank k (K.carrier v)) =
        fun v ↦ ∑ i ∈ s, u i v := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have filtration : ∀ s : Finset I, ∀ K : Subrep (piRep U),
      (∀ v (x : K.carrier v) i, i ∉ s → x.val i = 0) →
      0 ≤ weight θ (fun v ↦ Module.finrank k (K.carrier v)) →
      weight θ (fun v ↦ Module.finrank k (K.carrier v)) = 0 ∧
        ∃ t ⊆ s, (fun v ↦ Module.finrank k (K.carrier v)) =
          fun v ↦ ∑ i ∈ t, u i v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro L hs _
      have hz (v : Q) : L.carrier v = ⊥ := by
        apply le_antisymm ?_ bot_le
        intro x hx
        change x = 0
        funext i
        exact hs v ⟨x, hx⟩ i (by simp)
      have hzero : (fun v ↦ Module.finrank k (L.carrier v)) = 0 := by
        funext v
        rw [hz]
        simp
      refine ⟨by rw [hzero]; simp [weight], ∅, by simp, ?_⟩
      funext v
      simp [hz]
    | @insert i s hi ih =>
      intro L hs hwL
      let f : homSpace L.restrict (U i) := (homSpacePiEquiv L.restrict U) L.inclusion i
      let R := Subrep.range f
      let N : Subrep (piRep U) := {
        carrier := fun v ↦ (LinearMap.ker (f.val v)).map (L.carrier v).subtype
        map_le := by
          intro v w a y hy
          obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
          refine ⟨L.restrict v w a x, ?_, rfl⟩
          exact (Subrep.ker f).map_le v w a ⟨x, hx, rfl⟩ }
      have hdim (v : Q) : Module.finrank k (L.carrier v) =
          Module.finrank k (N.carrier v) + Module.finrank k (R.carrier v) := by
        change _ = Module.finrank k ((LinearMap.ker (f.val v)).map
          (L.carrier v).subtype) + Module.finrank k (LinearMap.range (f.val v))
        rw [Submodule.finrank_map_subtype_eq]
        exact (LinearMap.finrank_range_add_finrank_ker (f.val v)).symm.trans (by lia)
      have hwadd : weight θ (fun v ↦ Module.finrank k (L.carrier v)) =
          weight θ (fun v ↦ Module.finrank k (N.carrier v)) +
            weight θ (fun v ↦ Module.finrank k (R.carrier v)) := by
        rw [show (fun v ↦ Module.finrank k (L.carrier v)) =
          (fun v ↦ Module.finrank k (N.carrier v)) +
            (fun v ↦ Module.finrank k (R.carrier v)) from funext hdim]
        exact weight_add_dimension _ _ _
      have hR := (hU i).subrep_weight_nonpos R
      have hNs : ∀ v (x : N.carrier v) j, j ∉ s → x.val j = 0 := by
        intro v x j hj
        obtain ⟨y, hy, heq⟩ := x.property
        change (L.carrier v).subtype y = x.val at heq
        rw [← heq]
        by_cases hji : j = i
        · subst j
          exact hy
        · exact hs v y j (by simp [hji, hj])
      obtain ⟨hNzero, t, hts, ht⟩ := ih N hNs (by lia)
      have hRzero : weight θ (fun v ↦ Module.finrank k (R.carrier v)) = 0 := by lia
      refine ⟨by lia, ?_⟩
      rcases (hU i).subrep_dimension_eq R hRzero with hRdim | hRdim
      · refine ⟨t, hts.trans (Finset.subset_insert _ _), ?_⟩
        funext v
        have hv := congrFun ht v
        have hr := congrFun hRdim v
        simpa [hv, hr] using hdim v
      · refine ⟨insert i t, Finset.insert_subset_insert i hts, ?_⟩
        funext v
        rw [Finset.sum_insert (fun hit ↦ hi (hts hit))]
        have hv := congrFun ht v
        have hr := congrFun hRdim v
        rw [hdim, hv, hr, add_comm]
  obtain ⟨hz, s, _, hs⟩ := filtration Finset.univ K (by simp) hw
  exact ⟨hz, s, hs⟩

omit [Fintype I] in
private theorem eulerForm_finset_sum_left (s : Finset I) (u : I → Q → ℤ)
    (e : Q → ℤ) :
    eulerForm Q (fun v ↦ ∑ i ∈ s, u i v) e = ∑ i ∈ s, eulerForm Q (u i) e := by
  calc
    _ = eulerForm Q (fun v ↦ ∑ i : s, u i.val v) e := by
      congr 1
      funext v
      exact (Finset.sum_coe_sort s (fun i ↦ u i v)).symm
    _ = ∑ i : s, eulerForm Q (u i.val) e := eulerForm_sum_left _ _
    _ = _ := Finset.sum_coe_sort s (fun i ↦ eulerForm Q (u i) e)

omit [Fintype I] in
private theorem eulerForm_finset_sum_right (s : Finset I) (d : Q → ℤ)
    (u : I → Q → ℤ) :
    eulerForm Q d (fun v ↦ ∑ i ∈ s, u i v) = ∑ i ∈ s, eulerForm Q d (u i) := by
  calc
    _ = eulerForm Q d (fun v ↦ ∑ i : s, u i.val v) := by
      congr 1
      funext v
      exact (Finset.sum_coe_sort s (fun i ↦ u i v)).symm
    _ = ∑ i : s, eulerForm Q d (u i.val) := eulerForm_sum_right _ _
    _ = _ := Finset.sum_coe_sort s (fun i ↦ eulerForm Q d (u i))

/-- Every nonempty proper cut of a strongly connected stable family has negative
Euler pairing. Schur's off-diagonal vanishing is the only Hom input. -/
theorem eulerForm_subset_compl_neg [DecidableEq I] (u : I → Q → ℕ)
    (U : ∀ i, CoordRep ℂ Q (u i)) (θ : Q → ℤ)
    (hU : ∀ i, IsDimensionStable θ (U i)) (hiso : FactorsPairwiseNonisomorphic u U)
    (hc : CutStronglyConnected (fun i j ↦ 0 < extArrows U i j))
    (s : Finset I) (hs : s.Nonempty) (hproper : s ≠ Finset.univ) :
    eulerForm Q (fun v ↦ ((∑ i ∈ s, u i v : ℕ) : ℤ))
      (fun v ↦ ((∑ j ∈ sᶜ, u j v : ℕ) : ℤ)) < 0 := by
  classical
  have he (i j : I) (hi : i ∈ s) (hj : j ∈ sᶜ) :
      eulerForm Q (fun v ↦ (u i v : ℤ)) (fun v ↦ (u j v : ℤ)) =
        -extArrows U i j := by
    have hij : i ≠ j := by
      intro h
      subst j
      exact (Finset.mem_compl.mp hj) hi
    have h := finrank_homSpace_sub_finrank_extSpace (U i) (U j)
    rw [finrank_homSpace_stable_of_ne u U hU hiso hij] at h
    simpa [extArrows] using h.symm
  have heq : eulerForm Q (fun v ↦ ((∑ i ∈ s, u i v : ℕ) : ℤ))
      (fun v ↦ ((∑ j ∈ sᶜ, u j v : ℕ) : ℤ)) =
      -(∑ i ∈ s, ∑ j ∈ sᶜ, extArrows U i j) := by
    simp only [Nat.cast_sum]
    rw [eulerForm_finset_sum_left]
    simp_rw [eulerForm_finset_sum_right]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j hj ↦ he i j hi hj)
  obtain ⟨i, hi, j, hj, hij⟩ := hc s hs hproper
  have hjc : j ∈ sᶜ := Finset.mem_compl.mpr hj
  have hnonneg : ∀ i j, 0 ≤ extArrows U i j := fun _ _ ↦ Int.natCast_nonneg _
  have hinner := Finset.single_le_sum (fun j _ ↦ hnonneg i j) hjc
  have houter : (∑ j ∈ sᶜ, extArrows U i j) ≤
      ∑ i ∈ s, ∑ j ∈ sᶜ, extArrows U i j :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hnonneg i j)) hi
  rw [heq]
  lia

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Strong connectivity makes every destabilizing subdimension absent at some point.
We test a universal subdimension on the one-copy direct sum, then apply Schofield to
the negative Euler pairing of the resulting proper cut. -/
theorem exists_not_hasSubrepOfDim_of_stable_sum [∀ i j : Q, Finite (i ⟶ j)]
    (u : I → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i)) (θ : Q → ℤ)
    (hU : ∀ i, IsDimensionStable θ (U i)) (hiso : FactorsPairwiseNonisomorphic u U)
    (hc : CutStronglyConnected (fun i j ↦ 0 < extArrows U i j))
    (d : Q → ℕ) (hd0 : d ≠ 0) (hdtotal : d ≠ fun v ↦ ∑ i, u i v)
    (hw : 0 ≤ weight θ d) :
    ∃ A : CoordRep ℂ Q (fun v ↦ ∑ i, u i v), ¬ HasSubrepOfDim A d := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  by_contra! hall
  let b : Q → ℕ := fun v ↦ ∑ i, u i v
  let e : ∀ v, (∀ i, Fin (u i v) → ℂ) ≃ₗ[ℂ] (Fin (b v) → ℂ) :=
    fun v ↦ LinearEquiv.ofFinrankEq _ _ (by simp [b, Module.finrank_pi_fintype])
  let A := transport e (piRep U)
  let f : homSpace A (piRep U) := ⟨fun v ↦ (e v).symm.toLinearMap, by
    rw [mem_homSpace]
    intro v w a
    ext x
    simp [A, transport]⟩
  obtain ⟨K, hK⟩ := (hall A).of_injective f (fun v ↦ (e v).symm.injective)
  have hdim : (fun v ↦ Module.finrank ℂ (K.carrier v)) = d := funext hK
  obtain ⟨_, s, hs⟩ := subrep_dimension_eq_sum_subset_of_weight_nonneg u U θ hU K
    (by rwa [hdim])
  have hd : d = fun v ↦ ∑ i ∈ s, u i v := hdim.symm.trans hs
  have hs0 : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hd0 (funext fun v ↦ by simpa using congrFun hd v)
  have hsproper : s ≠ Finset.univ := by
    rintro rfl
    exact hdtotal (by simpa using hd)
  let c : Q → ℕ := fun v ↦ ∑ i ∈ sᶜ, u i v
  have htotal : (fun v ↦ d v + c v) = b := by
    funext v
    simp only [hd, c, b]
    exact Finset.sum_add_sum_compl s (fun i ↦ u i v)
  have hgen : genericExt d c ℂ = 0 :=
    forall_hasSubrepOfDim_iff_genericExt_eq_zero.mp (htotal.symm ▸ hall)
  have hneg : eulerForm Q (fun v ↦ (d v : ℤ)) (fun v ↦ (c v : ℤ)) < 0 := by
    rw [hd]
    exact eulerForm_subset_compl_neg u U θ hU hiso hc s hs0 hsproper
  have heuler := genericHom_sub_genericExt d c ℂ
  rw [hgen, Nat.cast_zero, sub_zero] at heuler
  have hpos : (0 : ℤ) ≤ genericHom d c ℂ := Int.natCast_nonneg _
  lia

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A general representation of the one-copy dimension is stable. The finite family
of closed destabilizing subdimension loci is simultaneously avoided. -/
theorem generically_stable_sum_of_ext_cutStronglyConnected [Nonempty I]
    [∀ i j : Q, Finite (i ⟶ j)]
    (u : I → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i)) (θ : Q → ℤ)
    (hU : ∀ i, IsDimensionStable θ (U i)) (hiso : FactorsPairwiseNonisomorphic u U)
    (hc : CutStronglyConnected (fun i j ↦ 0 < extArrows U i j)) :
    MvPolynomial.Generically ℂ fun x : RepVar (fun v ↦ ∑ i, u i v) → ℂ ↦
      IsDimensionStable θ ((arrowCoords _ _ ℂ).symm x) := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  let b : Q → ℕ := fun v ↦ ∑ i, u i v
  have hb : b ≠ 0 := by
    intro hz
    let i : I := Classical.choice inferInstance
    apply (hU i).1
    funext v
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (u j v))
      (Finset.mem_univ i)
    have hv := congrFun hz v
    change (∑ j, u j v) = 0 at hv
    change u i v = 0
    lia
  have hw : weight θ b = 0 := by
    simp only [weight, b, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i _ ↦ (hU i).2.1)
  let D := ∀ v, Fin (b v + 1)
  let Bad := {d : D // (fun v ↦ (d v).val) ≠ 0 ∧
    (fun v ↦ (d v).val) ≠ b ∧ 0 ≤ weight θ (fun v ↦ (d v).val)}
  have hbad (d : Bad) : MvPolynomial.Generically ℂ fun x : RepVar b → ℂ ↦
      ¬ HasSubrepOfDim ((arrowCoords b b ℂ).symm x) (fun v ↦ (d.val v).val) := by
    obtain ⟨A, hA⟩ := exists_not_hasSubrepOfDim_of_stable_sum u U θ hU hiso hc
      _ d.property.1 d.property.2.1 d.property.2.2
    apply MvPolynomial.generically_iff_exists_isOpen_nonempty.mpr
    refine ⟨_, (isClosed_setOf_hasSubrepOfDim _ _).isOpen_compl, ?_, fun _ hx ↦ hx⟩
    refine ⟨arrowCoords b b ℂ A, ?_⟩
    change ¬ HasSubrepOfDim ((arrowCoords b b ℂ).symm (arrowCoords b b ℂ A)) _
    exact ((arrowCoords b b ℂ).symm_apply_apply A).symm ▸ hA
  have hfinite : ∀ s : Finset Bad, MvPolynomial.Generically ℂ
      fun x : RepVar b → ℂ ↦ ∀ d ∈ s,
        ¬ HasSubrepOfDim ((arrowCoords b b ℂ).symm x) (fun v ↦ (d.val v).val) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact MvPolynomial.Generically.of_forall (by simp)
    | @insert d s _ ih =>
      apply ((hbad d).and ih).mono
      intro x hx e he
      rcases Finset.mem_insert.mp he with he | he
      · subst e
        exact hx.1
      · exact hx.2 e he
  apply (hfinite Finset.univ).mono
  intro x hx
  refine ⟨hb, hw, ?_⟩
  intro d hd0 hdb hd
  obtain ⟨K, hK⟩ := hd
  have hle (v : Q) : d v ≤ b v := by
    rw [← hK v]
    simpa using Submodule.finrank_le (K.carrier v)
  by_contra hn
  let bad : Bad := ⟨fun v ↦ ⟨d v, by have := hle v; lia⟩, hd0, hdb, by lia⟩
  exact hx bad (Finset.mem_univ _) ⟨K, hK⟩

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The nonempty stable locus supplied by the generic one-copy theorem. -/
theorem exists_stable_sum_of_ext_cutStronglyConnected [Nonempty I]
    [∀ i j : Q, Finite (i ⟶ j)]
    (u : I → Q → ℕ) (U : ∀ i, CoordRep ℂ Q (u i)) (θ : Q → ℤ)
    (hU : ∀ i, IsDimensionStable θ (U i)) (hiso : FactorsPairwiseNonisomorphic u U)
    (hc : CutStronglyConnected (fun i j ↦ 0 < extArrows U i j)) :
    ∃ A : CoordRep ℂ Q (fun v ↦ ∑ i, u i v), IsDimensionStable θ A := by
  obtain ⟨x, hx⟩ :=
    (generically_stable_sum_of_ext_cutStronglyConnected u U θ hU hiso hc).exists_point
  exact ⟨_, hx⟩

/-- Schur's lemma identifies the local cycle dimension with the ordinary Euler degree. -/
theorem stable_oneCopy_cycleDimension (u : I → Q → ℕ)
    (U : ∀ i, CoordRep ℂ Q (u i)) (θ : Q → ℤ)
    (hU : ∀ i, IsDimensionStable θ (U i)) (hiso : FactorsPairwiseNonisomorphic u U) :
    cycleDimension (extArrows U) = 1 -
      eulerForm Q (fun v ↦ ((∑ i, u i v : ℕ) : ℤ))
        (fun v ↦ ((∑ i, u i v : ℕ) : ℤ)) := by
  classical
  have he (i j : I) : eulerForm Q (fun v ↦ (u i v : ℤ)) (fun v ↦ (u j v : ℤ)) =
      (if i = j then 1 else 0) - extArrows U i j := by
    have h := finrank_homSpace_sub_finrank_extSpace (U i) (U j)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      finrank_homSpace_stable_family u U hU hiso] at h
    exact h.symm
  simpa only [Nat.cast_sum] using oneCopy_cycleDimension (fun i v ↦ (u i v : ℤ))
    (extArrows U) he

/-- The ordinary stable-ray degree comparison, with no local-quiver data.
For an acyclic quiver, an actual stable target and a reciprocal LR realization imply
that its Euler degree is at most the reciprocal LR degree. This proposition supplies no
proof of stable-orbit/Hilbert growth; in particular count equality alone does not prove it. -/
def StableReciprocalRayDegreeLowerBound : Prop :=
  ∀ (height : Q → ℕ), IsAcyclicBy height →
    ∀ (a b : Q → ℕ) (lam mu nu : YoungDiagram),
      (∃ B : CoordRep ℂ Q b, IsDimensionStable (leftEulerWeight a) B) →
      ReciprocalLRRealization a b lam mu nu →
      1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) ≤
        (lrDim lam.transpose mu.transpose nu.transpose : ℤ)

/-- The old local-quiver numerical consumer follows from the one-copy theorem and
only the ordinary stable-ray degree comparison, under acyclicity. -/
theorem localQuiver_cycleDimension_le_lrDim_of_stableRay
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hdegree : StableReciprocalRayDegreeLowerBound (Q := Q)) :
    localQuiver_cycleDimension_le_lrDim (Q := Q) := by
  intro I inst
  let _ := inst
  intro a u U lam mu nu hI _hnonzero hiso hstable _hweight hc hreal
  let _ := hI
  rw [stable_oneCopy_cycleDimension u U _ hstable hiso]
  exact hdegree height hQ a _ lam mu nu
    (exists_stable_sum_of_ext_cutStronglyConnected u U _ hstable hiso hc) hreal

/-- The repeated-factor bound with the local slice hypothesis discharged. -/
theorem repeatedFactorNumerics_bound_of_stableRay {a b : Q → ℕ}
    (F : RepeatedFactorNumerics a b) {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hdegree : StableReciprocalRayDegreeLowerBound (Q := Q)) {D : ℕ}
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hq : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0) :
    1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) ≤
      1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) :=
  repeatedFactorNumerics_bound F
    (localQuiver_cycleDimension_le_lrDim_of_stableRay hQ hdegree) hsmall hq

/-- At large degree, a squared factor is impossible using only the ordinary stable-ray
comparison and the separately supplied repeated-factor certificate construction. -/
theorem no_squared_factor_of_large_degree_of_stableRay
    {a b : Q → ℕ} {D : ℕ} {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hdegree : StableReciprocalRayDegreeLowerBound (Q := Q))
    (hrealize : SquaredFactorHasRepeatedNumerics a b)
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (hq : eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) < 0)
    (hlarge : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) <
      1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ))) :
    ∀ s ∈ semiInvariants ℂ a (eulerWeightRight b), s ≠ 0 →
      ∀ f : MvPolynomial (RepVar a) ℂ, ¬ IsUnit f → ¬ f ^ 2 ∣ s :=
  no_squared_factor_of_large_degree
    (localQuiver_cycleDimension_le_lrDim_of_stableRay hQ hdegree)
    hrealize hsmall hq hlarge

end Quiver.RepSpace.Reduction
