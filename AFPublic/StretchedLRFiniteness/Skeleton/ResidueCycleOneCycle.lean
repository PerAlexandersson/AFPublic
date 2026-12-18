/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleEdgeAlgebra
import AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeModelAssembly
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleDeterminant
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleAssignedLabels
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleMovingDetection
public import AFPublic.StretchedLRFiniteness.Skeleton.Inputs
public import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime

/-! # One detected test cycle suffices for the final P7 consumer -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- An actual test arrow detected on some geometric pair component. Labels at the
ends of different edges need not agree. -/
@[expose]
def detectedArrow (t u : Fin D.count) : Prop :=
  D.extArrow t u ∧ ∃ a b, D.NonzeroMovingConnectingMap D.geometricLabels t u a b

/-- The nonempty relation here is only for the specified detected edge. -/
theorem detectedArrow_nonempty {t u : Fin D.count} (h : D.detectedArrow t u) :
    ∃ a b, D.polynomialResidueRelation D.geometricLabels t u a b := by
  obtain ⟨_, a, b, hab⟩ := h
  exact ⟨a, b, (D.relation_iff_nonzero_connecting D.geometricLabels t u a b).mpr hab⟩

end TestDecomposition

section Alignment

variable {p : Pair} {D : TestDecomposition p}

local notation "labels" => D.geometricLabels

/-- Compatible labels along a finite simple path, with a prescribed initial label. -/
private theorem labels_on_path {n : ℕ} (v : Fin (n + 1) → Fin D.count)
    (hstep : ∀ i : Fin n, D.detectedArrow (v i.castSucc) (v i.succ))
    (hinj : Function.Injective v) (a : Fin (labels (v 0)).count) :
    ∃ lab : ∀ i, Fin (labels (v i)).count,
      lab 0 = a ∧ ∀ i : Fin n, D.polynomialResidueRelation labels (v i.castSucc) (v i.succ)
        (lab i.castSucc) (lab i.succ) := by
  induction n with
  | zero =>
    exact ⟨fun i ↦ Fin.cases a (fun j ↦ j.elim0) i, rfl, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := (D.edgeSurjective labels (v 0) (v 1)
      (D.detectedArrow_nonempty (hstep 0))).1 a
    obtain ⟨lab, hlab, hrel⟩ := ih (fun i ↦ v i.succ)
      (fun i ↦ hstep i.succ) (hinj.comp (Fin.succ_injective _)) b
    refine ⟨Fin.cons a lab, rfl, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change D.polynomialResidueRelation labels (v 0) (v (Fin.succ 0)) a (lab 0)
      simpa only [Fin.succ_zero_eq_one, hlab] using hb
    · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hrel j

/-- Fullness is needed only for the selected closing edge. All other labels are
chosen by the proved row-surjectivity theorem. -/
theorem edge_exists_labelled_cycle (t u : Fin D.count) (hne : t ≠ u)
    (hExt : D.detectedArrow t u) (hreturn : Relation.ReflTransGen D.detectedArrow u t)
    (hfull : ∀ i j, D.polynomialResidueRelation labels t u i j) : Nonempty (EdgeLabelledCycle
      labels t u) := by
  classical
  obtain ⟨n, hn, v, hinj, harrow, hcross⟩ :=
    Relation.exists_simple_cycle_through_edge hne hExt hreturn
  obtain ⟨last, hlast, hfirst, hlastval⟩ := hcross
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  let a : Fin (labels (v 0)).count :=
    ⟨0, (labels (v 0)).count_pos (D.generic_irreducible (v 0))⟩
  obtain ⟨lab, _, hrel⟩ := labels_on_path v (fun i ↦ by
    have hr : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simpa only [hr] using harrow i.castSucc) hinj a
  refine ⟨⟨n + 1, hn, finRotate _, Relation.finRotate_isCycleSuccessor _, v, hinj,
    (fun i ↦ (harrow i).1), ⟨last, hlast, hfirst⟩, lab, ?_⟩⟩
  intro i
  by_cases hi : i.val < n
  · have hr : finRotate (n + 1) i = (⟨i.val, hi⟩ : Fin n).succ := finRotate_of_lt hi
    rw [hr]
    exact hrel ⟨i.val, hi⟩
  · have heq : i = Fin.last n := Fin.ext (by
      simp only [Fin.val_last]
      have := i.isLt
      lia)
    subst i
    have hlastEq : last = Fin.last n := Fin.ext (by simp only [Fin.val_last]; lia)
    subst last
    have hfull' : ∀ a b, D.polynomialResidueRelation labels (v (Fin.last n)) (v (finRotate _
      (Fin.last n))) a b := by
      rw [hlast, hfirst]
      exact hfull
    exact hfull' _ _

end Alignment

namespace EdgeCompletedResidueTuple

variable {p : Pair} {D : TestDecomposition p}
  {labels : ∀ t, GeometricFactorLabels (D.test t).polynomial}
  {t u : Fin D.count} {C : EdgeLabelledCycle labels t u}

open scoped Classical in
/-- The actual squarefree cycle coefficient is nonzero. -/
theorem cycle_coefficient_ne_zero (T : EdgeCompletedResidueTuple D labels C) :
    (T.sourcePullback (determinantPolynomial D.indexing)).coeff
      (Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp)) ≠ 0 := by
  rw [T.normalized_full_determinant.2, MvPolynomial.coeff_C_mul,
    Matrix.coeff_det_normalized_cycle _ T.normalized_full_determinant.1 C.next
      (fun i ↦ (T.residueUnit i).val) T.normalized_residual_block]
  exact mul_ne_zero T.fullNormalization.determinantUnit.ne_zero
    (mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign C.next).ne_zero)
      (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (T.residueUnit i).ne_zero)))

/-- Distinct assigned groups kill the same coefficient. The group identities and
constant normalization are proved from the edge witnesses, with no global relation. -/
theorem false_of_different_groups (T : EdgeCompletedResidueTuple D labels C)
    (hp : p.IsReduced) (hgroups : D.group t ≠ D.group u) : False := by
  classical
  let : NeZero C.length := ⟨by have := C.length_ge_two; lia⟩
  obtain ⟨i, hi, hnext⟩ := C.crossing
  have hz (j : Fin C.length) := T.group_zero_of_label_dvd j
    (D.assigned_label_dvd_splitGroupPolynomial hp labels (C.test j) (C.label j))
  have hdiv : D.groupPolynomial (D.group t) * D.groupPolynomial (D.group u) ∣
      determinantPolynomial D.indexing := by
    have hd := (Finset.prod_dvd_prod_of_subset {D.group t, D.group u} Finset.univ
      D.groupPolynomial (Finset.subset_univ _)).trans D.group_factorization.symm.dvd
    simpa only [Finset.prod_pair hgroups] using hd
  obtain ⟨h, hh⟩ := map_dvd T.sourcePullback hdiv
  have hzero := MvPolynomial.cycle_two_factors_coeff_eq_zero C.next C.cyclic
    (T.group_weight_zero (D.group t)) (T.group_weight_zero (D.group u))
    (by simpa only [hi] using hz i) (by simpa only [hnext] using hz (C.next i)) h
  have hfull : T.sourcePullback (determinantPolynomial D.indexing) =
      T.sourcePullback (D.groupPolynomial (D.group t)) *
        T.sourcePullback (D.groupPolynomial (D.group u)) * h := by
    simpa only [map_mul] using hh
  rw [← hfull] at hzero
  exact T.cycle_coefficient_ne_zero hzero

end EdgeCompletedResidueTuple

/-- A detected cross-group edge with a detected return path. Loop erasure produces
one simple cycle on actual tests. No detection of any unused arrow is required. -/
@[expose]
def OneDetectedCrossGroupCycle {p : Pair} (D : TestDecomposition p) : Prop :=
  ∃ t u, D.group t ≠ D.group u ∧ D.detectedArrow t u ∧
    Relation.ReflTransGen D.detectedArrow u t

/-- The narrow pointwise geometric premise: choose one decomposition and one
cross-group cycle with actual nonzero moving residues on all of its edges. -/
@[expose]
def OneDetectedCrossGroupCycleWithModel (Model : Pair → Type*) : Prop :=
  ∀ p : Pair, p.IsReduced → Model p → ¬ p.DetIrreducible →
    ∃ D : TestDecomposition p, OneDetectedCrossGroupCycle D

/-- The weakest scope needed by the paper consumer: detection is only required
beyond a bound, with the smaller-coefficient and LR realization premises retained. -/
@[expose]
def OneDetectedCrossGroupCycleBoundedWithModel (Model : Pair → Type*) : Prop :=
  ∀ k A : ℕ, 1 ≤ k → SmallerLRBound k A → ∃ B : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p → Model p →
      ¬ p.DetIrreducible → B < p.sourceDegree → B < p.targetDegree →
        ∃ D : TestDecomposition p, OneDetectedCrossGroupCycle D

/-- The pointwise version implies the minimal bounded scope, with bound zero. -/
theorem oneDetectedCycleBounded_of_pointwise {Model : Pair → Type*}
    (h : OneDetectedCrossGroupCycleWithModel Model) :
    OneDetectedCrossGroupCycleBoundedWithModel Model := by
  intro _ _ _ _
  exact ⟨0, fun p _ hp _ model hred _ _ ↦ h p hp model hred⟩

/-- A single actual cycle gives the existing finite relation. Fullness of its selected
crossing edge aligns the labels; simultaneous specialization contradicts fullness. -/
theorem testRelation_of_one_detected_cycle {p : Pair} (hp : p.IsReduced)
    (D : TestDecomposition p) (h : OneDetectedCrossGroupCycle D) :
    Nonempty (TestRelation p) := by
  obtain ⟨t, u, hgroups, hExt, hreturn⟩ := h
  apply D.edgeTestRelation D.geometricLabels t u hgroups hExt.1
    (D.detectedArrow_nonempty hExt)
  intro hfull
  obtain ⟨C⟩ := edge_exists_labelled_cycle t u
    (fun h ↦ hgroups (congrArg D.group h)) hExt hreturn hfull
  obtain ⟨T⟩ := EdgeCompletedResidueTuple.exists_tuple D D.geometricLabels C
  exact T.false_of_different_groups hp hgroups

/-- Direct implication to the exact P7 consumer, retaining its original degree scope. -/
theorem coreLemma3WithModel_of_one_detected_cycle_bounded {Model : Pair → Type*}
    (h : OneDetectedCrossGroupCycleBoundedWithModel Model) : CoreLemma3WithModel Model := by
  intro k A hk hsmall
  obtain ⟨B, hB⟩ := h k A hk hsmall
  refine ⟨B, ?_⟩
  intro p hpk hp hLR model hred hs ht
  obtain ⟨D, hD⟩ := hB p hpk hp hLR model hred hs ht
  exact testRelation_of_one_detected_cycle hp D hD

/-- The old all-decomposition detector remains sufficient. Self-loops in an Ext
return path are erased; no detector on a diagonal edge is needed. -/
theorem oneDetectedCycle_of_geometric_detection {Model : Pair → Type*}
    (hFactor : FactorGroupDecompositionInput) (hRefine : TerminalTestRefinementInput)
    (h : GeometricResidueDetectionWithModel Model) :
    OneDetectedCrossGroupCycleWithModel Model := by
  intro p hp model hred
  obtain ⟨D⟩ := exists_testDecomposition hFactor hRefine p hp hred
  obtain ⟨t, u, hgroups, hExt⟩ := D.exists_cross_group_arrow hp hred
  have hm := (geometricResidueDetection_iff_moving_connecting.mp h) p hp model D
  have htu : t ≠ u := fun h ↦ hgroups (congrArg D.group h)
  refine ⟨D, t, u, hgroups, ⟨hExt, hm t u htu hExt⟩, ?_⟩
  have hreturn := (D.testExtGraph_cutStronglyConnected hp).reachable u t
  exact hreturn.lift' id (fun a b hab ↦ by
    by_cases he : a = b
    · subst b
      exact .refl
    · exact .single ⟨hab, hm a b he hab⟩)

end StretchedLRFiniteness.Skeleton
