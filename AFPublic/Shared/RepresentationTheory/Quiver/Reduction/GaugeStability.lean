/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import Mathlib.Tactic

/-!
# Actual subobject transport under gauge changes

## Main declarations

* `gaugeSubrepPullback`: inverse-image subspaces with the actual arrow compatibility.
* `gaugeSubrepPullbackEquiv`: actual linear equivalences on those subspaces.
* `IsDimensionStable.gauge_smul`: gauge invariance of strict stability.

Source: companion revision 6b849680, `sec:models`, the initial stable presenting open.
This elementary coordinate transport uses no orbit quotient or geometric provider.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q] {b : Q → ℕ}

/-- Pull back an actual subrepresentation along the actual change of vertex bases. -/
def gaugeSubrepPullback (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
    (B : CoordRep k Q b) (K : Subrep (g • B)) : Subrep B where
  carrier i := (K.carrier i).comap (g i).toLinearMap
  map_le i j a := by
    rintro y ⟨x, hx, rfl⟩
    have h := K.map_le i j a (Submodule.mem_map_of_mem hx)
    change (g j) (B i j a x) ∈ K.carrier j
    change (g j) (B i j a ((g i).symm ((g i) x))) ∈ K.carrier j at h
    simpa only [LinearEquiv.symm_apply_apply] using h

/-- The pulled-back subspace is actually linearly equivalent to the original subspace. -/
def gaugeSubrepPullbackEquiv (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k))
    (B : CoordRep k Q b) (K : Subrep (g • B)) (i : Q) :
    (gaugeSubrepPullback g B K).carrier i ≃ₗ[k] K.carrier i where
  toFun x := ⟨g i x.val, x.property⟩
  invFun x := ⟨(g i).symm x.val, by
    change g i ((g i).symm x.val) ∈ K.carrier i
    simpa only [LinearEquiv.apply_symm_apply] using x.property⟩
  left_inv x := Subtype.ext ((g i).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((g i).apply_symm_apply x.val)
  map_add' x y := by apply Subtype.ext; exact (g i).map_add x.val y.val
  map_smul' c x := by apply Subtype.ext; exact (g i).map_smul c x.val

variable [Fintype Q] {χ : Q → ℤ} {B : CoordRep k Q b}

/-- Stability is preserved by every actual change of vertex bases. -/
theorem IsDimensionStable.gauge_smul (hB : IsDimensionStable χ B)
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) : IsDimensionStable χ (g • B) := by
  refine ⟨hB.1, hB.2.1, ?_⟩
  intro d hd0 hdb ⟨K, hK⟩
  apply hB.2.2 d hd0 hdb
  refine ⟨gaugeSubrepPullback g B K, ?_⟩
  intro i
  exact (gaugeSubrepPullbackEquiv g B K i).finrank_eq.trans (hK i)

end Quiver.RepSpace.Reduction
