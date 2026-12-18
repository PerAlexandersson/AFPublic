/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericMovingSupport
public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorLoss
import AFPublic.StretchedLRFiniteness.Skeleton.SpanningInputs
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Connectivity
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Construction
import AFPublic.StretchedLRFiniteness.Skeleton.DiagonalMixedPrime
import Mathlib.Tactic

/-!
# A cut of split arrows in a reducible test system

For `core-lemma-3`, take a minimal reachable set of detected arrows.
The cycle argument puts it inside one factor group. Every positive
Ext arrow leaving this set splits on every semistable chart.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- A nonempty proper cut inside a single group. There is a positive Ext
arrow leaving it, but every such arrow splits on every chart. -/
@[expose] def SplitCut (S : Finset (Fin D.count)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ (∃ g, ∀ i ∈ S, D.group i = g) ∧
  (∃ i ∈ S, ∃ j, j ∉ S ∧ D.extArrow i j) ∧
  ∀ i ∈ S, ∀ j ∉ S, D.extArrow i j → D.SplitsOnCharts i j

/-- Under the LR realization hypothesis a detected cycle cannot cross groups. -/
theorem no_detected_cycle (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p) :
    ¬ OneDetectedCrossGroupCycle D := by
  intro hc
  obtain ⟨T⟩ := testRelation_of_one_detected_cycle hp D hc
  exact T.false_of_globalSpanning_and_diagonalSmoothPoint
    PaperInputs.globalFactorDeterminantalSpanning
    (supportedDiagonalSmoothPointInput_of_mixedPrimeSimple
      PaperInputs.supportedDiagonalMixedPrimeSimplicity) hp hLR

/-- Every test decomposition of a reduced reducible pair with LR subpair
realizations has a single-group cut on which all outgoing arrows split. -/
theorem exists_splitCut (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p)
    (hred : ¬ p.DetIrreducible) : ∃ S, D.SplitCut S := by
  classical
  obtain ⟨u, v, huv, _⟩ := D.exists_cross_group_arrow hp hred
  let reach (i : Fin D.count) :=
    Finset.univ.filter (Relation.ReflTransGen D.detectedArrow i)
  have hr (i j) : j ∈ reach i ↔ Relation.ReflTransGen D.detectedArrow i j := by
    simp [reach]
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ (fun i ↦ (reach i).card)
    ⟨u, Finset.mem_univ _⟩
  have he (i) (hi : i ∈ reach t) : reach i = reach t := by
    refine Finset.eq_of_subset_of_card_le ?_ (ht i (Finset.mem_univ _))
    exact fun j hj ↦ (hr t j).mpr (((hr t i).mp hi).trans ((hr i j).mp hj))
  have hg (i) (hi : i ∈ reach t) : D.group i = D.group t := by
    have hback : Relation.ReflTransGen D.detectedArrow i t :=
      (hr i t).mp (by rw [he i hi]; exact (hr t t).mpr .refl)
    have hpath := (hr t i).mp hi
    clear hi
    induction hpath with
    | refl => rfl
    | @tail a b hta hab ih =>
      have hba := hback.trans hta
      have habg : D.group a = D.group b := by
        by_contra hn
        exact D.no_detected_cycle hp hLR ⟨a, b, hn, hab, hba⟩
      exact habg.symm.trans (ih (.head hab hback))
  have hs : (reach t).Nonempty := ⟨t, (hr t t).mpr .refl⟩
  have hn : reach t ≠ Finset.univ := by
    intro ht'
    exact huv ((hg u (by simp [ht'])).trans (hg v (by simp [ht'])).symm)
  refine ⟨reach t, hs, hn, ⟨D.group t, hg⟩,
    D.testExtGraph_cutStronglyConnected hp _ hs hn, ?_⟩
  intro i hi j hj hExt
  by_contra h
  have hij := D.detectedArrow_of_not_splitsOnCharts hp (fun e : i = j ↦ hj (e ▸ hi)) hExt h
  exact hj ((hr t j).mpr (((hr t i).mp hi).tail hij))

end TestDecomposition

/-- The factor decomposition is also supplied by the existing proved inputs. -/
theorem exists_splitCut_of_reducible {p : Pair} (hp : p.IsReduced)
    (hLR : HasLRSubpairRealizations p) (hred : ¬ p.DetIrreducible) :
    ∃ D : TestDecomposition p, ∃ S, D.SplitCut S := by
  obtain ⟨D⟩ := exists_testDecomposition PaperInputs.factorGroupDecomposition
    PaperInputs.terminalTestRefinement p hp hred
  exact ⟨D, D.exists_splitCut hp hLR hred⟩

end StretchedLRFiniteness.Skeleton
