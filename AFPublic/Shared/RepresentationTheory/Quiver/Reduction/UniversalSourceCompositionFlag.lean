/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalSourcePrefixes
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExtensionSemistability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroWeightStableCovers
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.JordanHolder

/-!
# Stable composition flags of the actual universal extension

## Main declarations

* `UniversalSourceExtension.zeroWeightPrefix`: the actual old quotient prefixes.
* `UniversalSourceExtension.compositionFlag`: the distinguished stable source followed
  by exactly the stored number of exceptional stable factors.

Source: companion revision 6b849680, `models-proposition-1`, source-composition-flag paragraph.
Ambient semistability follows from the actual finite prefix kernels and the two factors;
covers are proved from actual quotient maps.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable {a e : Q → ℕ} {E : CoordRep k Q e} {U : CoordRep k Q a}

namespace UniversalSourceExtension

variable (T : UniversalSourceExtension E U) (θ : Q → ℤ)

/-- Every actual finite prefix is semistable when the source and exceptional factor are. -/
theorem prefix_semistable (hU : IsSemistable θ U) (hE : IsSemistable θ E)
    (r : ℕ) (hr : r ≤ T.multiplicity) : IsSemistable θ (T.quotientPrefix r).restrict := by
  induction r with
  | zero =>
    exact IsSemistable.of_injective hU
      (T.initialPrefixMap (T.quotientPrefix 0) (fun _ ↦ le_refl _))
      (T.initialPrefixMap_injective (T.quotientPrefix 0) (fun _ ↦ le_refl _))
  | succ r ih =>
    let f := T.prefixComponent r (by lia) (T.quotientPrefix (r + 1))
    apply isSemistable_of_kernel_and_target f _ hE
    exact IsSemistable.of_injective (ih (by lia))
      (T.prefixKernelMap r (by lia) (T.quotientPrefix (r + 1))
        (fun v ↦ T.prefix_mono (Nat.le_succ r) v) (fun _ ↦ le_refl _))
      (fun v ↦ (T.prefixKernelEquiv r (by lia) (T.quotientPrefix (r + 1))
        (fun w ↦ T.prefix_mono (Nat.le_succ r) w) (fun _ ↦ le_refl _) v).injective)

/-- Semistability of the actual extension follows algebraically from the two stable factors. -/
theorem isSemistable (hU : IsSemistable θ U) (hE : IsSemistable θ E) :
    IsSemistable θ T.total := by
  let f : homSpace T.total (T.quotientPrefix T.multiplicity).restrict := ⟨fun v ↦ {
    toFun x := ⟨x, by rw [T.prefix_top]; trivial⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }, by
      rw [mem_homSpace]
      intros
      exact LinearMap.ext fun _ ↦ Subtype.ext rfl⟩
  apply IsSemistable.of_injective (T.prefix_semistable θ hU hE T.multiplicity (le_refl _)) f
  intro v x y h
  exact congrArg (fun z : (T.quotientPrefix T.multiplicity).carrier v ↦ z.val) h

omit [Quiver Q] in
private theorem weight_sum_copies (r : ℕ) (ha : weight θ a = 0) (he : weight θ e = 0) :
    weight θ (fun v ↦ a v + r * e v) = 0 := by
  have h : weight θ (fun v ↦ a v + r * e v) = weight θ a + (r : ℤ) * weight θ e := by
    simp only [weight, Nat.cast_add, Nat.cast_mul, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rw [h, ha, he, mul_zero, add_zero]

/-- Every actual quotient prefix has weight zero when both stable factors do. -/
theorem prefix_weight_zero (r : ℕ) (hr : r ≤ T.multiplicity)
    (ha : weight θ a = 0) (he : weight θ e = 0) :
    weight θ (fun v ↦ Module.finrank k ((T.quotientPrefix r).carrier v)) = 0 := by
  simp_rw [T.prefix_finrank r hr]
  exact weight_sum_copies θ r ha he

/-- The extension's total weight is zero for the same character. -/
theorem total_weight_zero (ha : weight θ a = 0) (he : weight θ e = 0) :
    weight θ T.dimension = 0 := by
  rw [T.dimension_eq]
  change weight θ (fun v ↦ a v + T.multiplicity * e v) = 0
  exact weight_sum_copies θ T.multiplicity ha he

/-- The actual prefixes as members of the old zero-weight subobject lattice. -/
def zeroWeightPrefix (hT : IsSemistable θ T.total) (ha : weight θ a = 0)
    (he : weight θ e = 0) (r : ℕ) (hr : r ≤ T.multiplicity) :
    ZeroWeightSubobject T.total θ hT :=
  ⟨(T.quotientPrefix r).carrier, (T.quotientPrefix r).map_le,
    T.prefix_weight_zero θ r hr ha he⟩

/-- Stability of the prescribed old source gives the first actual lattice cover. -/
theorem zeroWeightPrefix_first (hT : IsSemistable θ T.total)
    (hU : IsDimensionStable θ U) (hE : IsDimensionStable θ E) :
    (⊥ : ZeroWeightSubobject T.total θ hT) ⋖
      T.zeroWeightPrefix θ hT hU.2.1 hE.2.1 0 (Nat.zero_le _) := by
  apply zeroWeight_covBy_of_stable_factor U hU bot_le
  · rw [zeroWeightDimension_bot, zero_add]
    funext v
    change Module.finrank k ((T.quotientPrefix 0).carrier v) = a v
    simpa only [zero_mul, add_zero] using T.prefix_finrank 0 (Nat.zero_le _) v
  · intro W _ hW
    let S : Subrep T.total := ⟨W.val, W.property.1⟩
    let f := T.initialPrefixMap S hW
    refine ⟨Subrep.range f, fun v ↦ ?_⟩
    have hb := congrFun (zeroWeightDimension_bot T.total θ hT) v
    change Module.finrank k (LinearMap.range (f.val v)) =
      zeroWeightDimension T.total θ W v - zeroWeightDimension T.total θ ⊥ v
    simp only [hb, Pi.zero_apply, Nat.sub_zero]
    change Module.finrank k (LinearMap.range (f.val v)) = Module.finrank k (S.carrier v)
    exact LinearMap.finrank_range_of_inj (T.initialPrefixMap_injective S hW v)

/-- Projection onto the next actual stable exceptional copy gives each subsequent cover. -/
theorem zeroWeightPrefix_step (hT : IsSemistable θ T.total)
    (hU : IsDimensionStable θ U) (hE : IsDimensionStable θ E)
    (r : ℕ) (hr : r < T.multiplicity) :
    T.zeroWeightPrefix θ hT hU.2.1 hE.2.1 r (Nat.le_of_lt hr) ⋖
      T.zeroWeightPrefix θ hT hU.2.1 hE.2.1 (r + 1) (Nat.succ_le_of_lt hr) := by
  apply zeroWeight_covBy_of_stable_factor E hE
    (fun v ↦ T.prefix_mono (Nat.le_succ r) v)
  · exact funext fun v ↦ T.prefix_finrank_step r hr v
  · exact fun W hlo hhi ↦ T.prefix_subquotient_dimension r hr ⟨W.val, W.property.1⟩ hlo hhi

/-- The actual composition flag ends at the entire prescribed old universal extension. -/
theorem compositionFlag (hT : IsSemistable θ T.total)
    (hU : IsDimensionStable θ U) (hE : IsDimensionStable θ E) :
    TwoFactorFlag (zeroWeightDimension T.total θ) a e
      (zeroWeightTop T.total θ hT (T.total_weight_zero θ hU.2.1 hE.2.1)) T.multiplicity := by
  have hflag (r : ℕ) (hr : r ≤ T.multiplicity) :
      TwoFactorFlag (zeroWeightDimension T.total θ) a e
        (T.zeroWeightPrefix θ hT hU.2.1 hE.2.1 r hr) r := by
    induction r with
    | zero =>
      apply TwoFactorFlag.first _ (T.zeroWeightPrefix_first θ hT hU hE)
      funext v
      change Module.finrank k ((T.quotientPrefix 0).carrier v) = a v
      simpa only [zero_mul, add_zero] using T.prefix_finrank 0 hr v
    | succ r ih =>
      apply TwoFactorFlag.step (ih (by lia)) (T.zeroWeightPrefix_step θ hT hU hE r (by lia))
      funext v
      exact T.prefix_finrank_step r (by lia) v
  have htop : T.zeroWeightPrefix θ hT hU.2.1 hE.2.1 T.multiplicity (le_refl _) =
      zeroWeightTop T.total θ hT (T.total_weight_zero θ hU.2.1 hE.2.1) :=
    Subtype.ext (funext T.prefix_top)
  rw [← htop]
  exact hflag T.multiplicity (le_refl _)

end UniversalSourceExtension

end Quiver.RepSpace.Reduction
