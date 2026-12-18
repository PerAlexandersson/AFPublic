/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.JordanHolder
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.Tactic

/-!
# Stable subquotients give covers in the actual zero-weight subobject lattice

## Main declarations

* `zeroWeight_eq_of_le_of_dimension_eq`: comparable actual subobjects of equal dimension agree.
* `zeroWeight_covBy_of_stable_factor`: the actual stable-factor criterion used at each step
  of the universal-extension composition flag.

Source: companion revision 6b849680, `models-proposition-1`, source-composition-flag paragraph.
The remaining hypothesis concerns actual subrepresentations of a specified stable factor.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable {V : Q → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
variable [∀ v, FiniteDimensional k (V v)]
variable {A : RepSpace k Q V} {θ : Q → ℤ} {hA : IsSemistable θ A}

/-- Comparable actual subspaces of equal vertex dimensions coincide. -/
theorem zeroWeight_eq_of_le_of_dimension_eq {S T : ZeroWeightSubobject A θ hA}
    (hST : S ≤ T) (hd : zeroWeightDimension A θ S = zeroWeightDimension A θ T) : S = T := by
  exact Subtype.ext (funext fun v ↦ Submodule.eq_of_le_of_finrank_eq (hST v) (congrFun hd v))

/-- A specified stable factor leaves no intermediate zero-weight subobject. -/
theorem zeroWeight_covBy_of_stable_factor {S T : ZeroWeightSubobject A θ hA}
    {e : Q → ℕ} (E : CoordRep k Q e) (hE : IsDimensionStable θ E) (hST : S ≤ T)
    (hdim : zeroWeightDimension A θ T = zeroWeightDimension A θ S + e)
    (hquot : ∀ W : ZeroWeightSubobject A θ hA, S ≤ W → W ≤ T →
      HasSubrepOfDim E (fun v ↦ zeroWeightDimension A θ W v - zeroWeightDimension A θ S v)) :
    S ⋖ T := by
  classical
  have hlt : S < T := by
    refine lt_of_le_of_ne hST fun heq ↦ hE.1 (funext fun v ↦ ?_)
    have hv := congrFun hdim v
    rw [heq] at hv
    simp only [Pi.add_apply] at hv
    change e v = 0
    lia
  apply covBy_iff_wcovBy_and_lt.mpr
  refine ⟨wcovBy_iff_le_and_eq_or_eq.mpr ⟨hST, ?_⟩, hlt⟩
  intro W hSW hWT
  let d := fun v ↦ zeroWeightDimension A θ W v - zeroWeightDimension A θ S v
  have hle (v : Q) : zeroWeightDimension A θ S v ≤ zeroWeightDimension A θ W v :=
    Submodule.finrank_mono (hSW v)
  have hw : weight θ d = 0 := by
    have hS := S.property.2
    have hW := W.property.2
    change weight θ (zeroWeightDimension A θ S) = 0 at hS
    change weight θ (zeroWeightDimension A θ W) = 0 at hW
    have heq : weight θ d = weight θ (zeroWeightDimension A θ W) -
        weight θ (zeroWeightDimension A θ S) := by
      simp only [weight, d, Nat.cast_sub (hle _), mul_sub, Finset.sum_sub_distrib]
    rw [heq, hS, hW, sub_self]
  obtain ⟨K, hK⟩ := hquot W hSW hWT
  have hk : (fun v ↦ Module.finrank k (K.carrier v)) = d := funext hK
  have hcases := hE.subrep_dimension_eq K (by rw [hk]; exact hw)
  rw [hk] at hcases
  rcases hcases with hzero | hfull
  · left
    symm
    apply zeroWeight_eq_of_le_of_dimension_eq hSW
    funext v
    have hv := congrFun hzero v
    change zeroWeightDimension A θ W v - zeroWeightDimension A θ S v = 0 at hv
    have := hle v
    lia
  · right
    apply zeroWeight_eq_of_le_of_dimension_eq hWT
    funext v
    have hv := congrFun hfull v
    have ht := congrFun hdim v
    change zeroWeightDimension A θ W v - zeroWeightDimension A θ S v = e v at hv
    simp only [Pi.add_apply] at ht
    have := hle v
    lia

end Quiver.RepSpace.Reduction
