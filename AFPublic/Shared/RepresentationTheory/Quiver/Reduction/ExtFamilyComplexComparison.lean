/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExtFamilyComplexMaps
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomBlockComposition
import Mathlib.Tactic

/-! # The Ext-family inclusions form an actual subcomplex -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction.FiniteExtFamily

variable {k Q R : Type} [Field k] [Quiver.{0} Q] [Fintype R] [Quiver.{0} R]
variable (d : R → Q → ℕ)
variable (ξ : ∀ i j : R, ((i ⟶ j) → k) →ₗ[k]
  ArrowMaps k Q (fun v ↦ Fin (d i v) → k) (fun v ↦ Fin (d j v) → k))

/-- Composing on the right only changes the multiplicity matrix, not the chosen Ext cochain. -/
theorem cochainLift_after_vertexLift (x y z : R → ℕ)
    (η : ArrowMaps k R (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (z i) → k))
    (f : VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k)) :
    arrowAfterVertex (cochainLift d ξ y z η) (vertexLift d x y f) =
      cochainLift d ξ x z (arrowAfterVertex η f) := by
  classical
  apply arrowBlockEquiv.injective
  funext p q v w b
  rcases p with ⟨i, s⟩
  rcases q with ⟨j, r⟩
  rw [arrowAfterVertex_block, cochainLift_block, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp_rw [vertexLift_block_same, cochainLift_block, LinearMap.comp_smul,
      LinearMap.comp_id]
    have hcoeff : (fun a ↦ η i j a (f i (Pi.single s 1)) r) =
        ∑ t : Fin (y i), f i (Pi.single s 1) t •
          (fun a ↦ η i j a (Pi.single t 1) r) := by
      funext a
      have hstd : f i (Pi.single s 1) =
          ∑ t, f i (Pi.single s 1) t • (Pi.single t (1 : k)) := by
        simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
          (Finset.univ_sum_single (f i (Pi.single s 1))).symm
      have hη := congrArg (fun u ↦ η i j a u r) hstd
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hη
    change (∑ t : Fin (y i), f i (Pi.single s 1) t •
      (ξ i j (fun a ↦ η i j a (Pi.single t 1) r) v w b)) =
        ξ i j (fun a ↦ η i j a (f i (Pi.single s 1)) r) v w b
    rw [hcoeff, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
  · refine fun l _ hli ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [vertexLift_block_ne d x y f ⟨i, s⟩ ⟨l, t⟩ hli.symm v, LinearMap.comp_zero]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

/-- Composing on the left also only changes the multiplicity matrix. -/
theorem vertexLift_after_cochainLift (x y z : R → ℕ)
    (g : VertexMaps k R (fun i ↦ Fin (y i) → k) (fun i ↦ Fin (z i) → k))
    (η : ArrowMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k)) :
    vertexAfterArrow (vertexLift d y z g) (cochainLift d ξ x y η) =
      cochainLift d ξ x z (vertexAfterArrow g η) := by
  classical
  apply arrowBlockEquiv.injective
  funext p q v w b
  rcases p with ⟨i, s⟩
  rcases q with ⟨j, r⟩
  rw [vertexAfterArrow_block, cochainLift_block, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp_rw [vertexLift_block_same, cochainLift_block, LinearMap.smul_comp,
      LinearMap.id_comp]
    have hcoeff : (fun a ↦ g j (η i j a (Pi.single s 1)) r) =
        ∑ t : Fin (y j), g j (Pi.single t 1) r •
          (fun a ↦ η i j a (Pi.single s 1) t) := by
      funext a
      have hstd : η i j a (Pi.single s 1) =
          ∑ t, η i j a (Pi.single s 1) t • (Pi.single t (1 : k)) := by
        simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
          (Finset.univ_sum_single (η i j a (Pi.single s 1))).symm
      have hg := congrArg (fun u ↦ g j u r) hstd
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hg
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        hg.trans (Finset.sum_congr rfl fun t _ ↦
          mul_comm (η i j a (Pi.single s 1) t) (g j (Pi.single t 1) r))
    change (∑ t : Fin (y j), g j (Pi.single t 1) r •
      (ξ i j (fun a ↦ η i j a (Pi.single s 1) t) v w b)) =
        ξ i j (fun a ↦ g j (η i j a (Pi.single s 1)) r) v w b
    rw [hcoeff, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
  · refine fun l _ hlj ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [vertexLift_block_ne d y z g ⟨l, t⟩ ⟨j, r⟩ hlj w, LinearMap.zero_comp]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- The actual new two-term Hom complex embeds in the actual old Hom complex.
This is the exact chain-map equality, not just preservation of kernel dimensions. -/
theorem homDifferential_lifts (S : ∀ i, CoordRep k Q (d i)) (x y : R → ℕ)
    (X : CoordRep k R x) (Y : CoordRep k R y)
    (f : VertexMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k)) :
    homDifferential (base d S x + linearPart d ξ x X)
      (base d S y + linearPart d ξ y Y) (vertexLift d x y f) =
        cochainLift d ξ x y (homDifferential X Y f) := by
  rw [homDifferential_add_arrows, vertexLift_base_differential, zero_add]
  change arrowAfterVertex (cochainLift d ξ y y Y) (vertexLift d x y f) -
    vertexAfterArrow (vertexLift d x y f) (cochainLift d ξ x x X) = _
  rw [cochainLift_after_vertexLift, vertexLift_after_cochainLift, ← map_sub]
  rfl

end Quiver.RepSpace.Reduction.FiniteExtFamily
