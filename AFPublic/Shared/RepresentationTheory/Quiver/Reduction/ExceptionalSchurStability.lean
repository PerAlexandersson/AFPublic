/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability

/-!
# Every Schur rigid representation is stable for an explicit weight

## Main declarations

* `exceptionalStabilityWeight`: the antisymmetrized Euler character.
* `hom_to_proper_subrep_subsingleton_of_schur`: no maps into a proper subobject.
* `isDimensionStable_of_schur_rigid`: actual stability, without a quotient or orbit theorem.

Source: companion revision 6b849680, `models-proposition-1`, dimension-cone paragraph.
We use only the coordinate Hom/Ext identity and heredity. This supplies generic alignment with
the fixed exceptional object, rather than assuming a dense-orbit provider.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable {e : Q → ℕ} (E : CoordRep k Q e)

/-- The explicit character d ↦ Euler(e,d) - Euler(d,e). -/
def exceptionalStabilityWeight (e : Q → ℕ) : Q → ℤ :=
  coordLeftEulerWeight e + eulerWeightRight e

/-- Its weight is exactly the antisymmetrized Euler pairing. -/
theorem weight_exceptionalStabilityWeight (d : Q → ℕ) :
    weight (exceptionalStabilityWeight e) d =
      eulerForm Q (fun v ↦ (e v : ℤ)) (fun v ↦ (d v : ℤ)) -
        eulerForm Q (fun v ↦ (d v : ℤ)) (fun v ↦ (e v : ℤ)) := by
  change weight (coordLeftEulerWeight e + eulerWeightRight e) d = _
  rw [show weight (coordLeftEulerWeight e + eulerWeightRight e) d =
    weight (coordLeftEulerWeight e) d + weight (eulerWeightRight e) d from by
      simp [weight, add_mul, Finset.sum_add_distrib]]
  rw [weight_coordLeftEulerWeight, weight_eulerWeightRight]
  ring

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A nonzero coordinate representation has nonzero identity. -/
theorem homSpaceId_ne_zero_of_dimension_ne_zero (he : e ≠ 0) : homSpaceId E ≠ 0 := by
  classical
  intro h
  apply he
  ext v
  have hid : (LinearMap.id : Module.End k (Fin (e v) → k)) = 0 :=
    congrFun (congrArg Subtype.val h) v
  by_contra hv
  let j : Fin (e v) := ⟨0, Nat.pos_of_ne_zero hv⟩
  have hval := congrFun (LinearMap.congr_fun hid (Pi.single j (1 : k))) j
  simp at hval

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A proper subobject of a Schur object receives only the zero map from that object. -/
theorem hom_to_proper_subrep_subsingleton_of_schur (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (K : Subrep E)
    (hproper : (fun v ↦ Module.finrank k (K.carrier v)) ≠ e) :
    Subsingleton (homSpace E K.restrict) := by
  classical
  have hid := homSpaceId_ne_zero_of_dimension_ne_zero E he
  have hscalar := (finrank_eq_one_iff_of_ne_zero' (homSpaceId E) hid).mp hEnd
  have hfzero (f : homSpace E K.restrict) : f = 0 := by
    obtain ⟨c, hc⟩ := hscalar (homSubtypePush E K f)
    have hc0 : c = 0 := by
      by_contra hcn
      apply hproper
      funext v
      have htop : K.carrier v = ⊤ := by
        refine top_unique fun y _ ↦ ?_
        have hcy : c • y ∈ K.carrier v := by
          have hh := congrArg (fun g ↦ g.val v y) hc
          change c • y = (f.val v y : Fin (e v) → k) at hh
          rw [hh]
          exact (f.val v y).property
        exact (K.carrier v).smul_mem_iff hcn |>.mp hcy
      rw [htop, finrank_top]
      simp
    have hz : homSubtypePush E K f = 0 := by rw [← hc, hc0, zero_smul]
    exact Subtype.ext (funext fun v ↦ LinearMap.ext fun x ↦
      Subtype.ext (congrArg (fun g ↦ g.val v x) hz))
  exact ⟨fun f g ↦ (hfzero f).trans (hfzero g).symm⟩

/-- Schur rigidity gives actual stability at the explicit antisymmetrized Euler weight. -/
theorem isDimensionStable_of_schur_rigid (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (hExt : Subsingleton (extSpace E E)) :
    IsDimensionStable (exceptionalStabilityWeight e) E := by
  classical
  refine ⟨he, ?_, ?_⟩
  · rw [weight_exceptionalStabilityWeight]
    exact sub_self _
  · intro d hd0 hde ⟨K, hK⟩
    have hproper : (fun v ↦ Module.finrank k (K.carrier v)) ≠ e := by simpa only [hK] using hde
    let := hom_to_proper_subrep_subsingleton_of_schur E he hEnd K hproper
    let := subsingleton_extSpace_restrict hExt K
    have hnonzero : K.inclusion ≠ 0 := by
      intro hz
      apply hd0
      funext v
      rw [← hK v]
      apply Submodule.finrank_eq_zero.mpr
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      change x = 0
      exact congrArg (fun f ↦ f.val v ⟨x, hx⟩) hz
    have hpos : 0 < Module.finrank k (homSpace K.restrict E) := by
      by_contra hn
      have hzero : Module.finrank k (homSpace K.restrict E) = 0 := by lia
      let := (Module.finrank_zero_iff (R := k)).mp hzero
      exact hnonzero (Subsingleton.elim _ _)
    have h₁ := finrank_homSpace_sub_finrank_extSpace E K.restrict
    have h₂ := finrank_homSpace_sub_finrank_extSpace K.restrict E
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h₁ h₂
    rw [weight_exceptionalStabilityWeight]
    simp_rw [hK] at h₁ h₂
    lia

end Quiver.RepSpace.Reduction
