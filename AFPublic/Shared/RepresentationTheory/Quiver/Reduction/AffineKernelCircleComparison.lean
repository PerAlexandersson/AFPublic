/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.KernelRestrictionRank
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SchofieldKernelSpaces
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection

/-! # Circle comparison from transverse restrictions and the constant-unit kernel identity -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k X Y : Type} [Field k]

/-- Multiplication by one constant unit preserves the complete row span. -/
theorem rowSpan_unit_mul (u : kˣ) (c : X → Y → k) :
    rowSpan (fun x ↦ (u : k) • c x) = rowSpan c := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  · rintro _ ⟨x, rfl⟩
    have hx := Submodule.smul_mem
      (rowSpan (fun x ↦ (u : k) • c x)) (↑u⁻¹ : k)
        (Submodule.subset_span (Set.mem_range_self x))
    simp only [smul_smul, Units.inv_mul, one_smul] at hx
    exact hx

variable {Q R : Type} [Infinite k] [Quiver.{0} Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] [Quiver.{0} R] [Fintype R]
variable [∀ i j : R, Fintype (i ⟶ j)]

/-- Both transverse injections and fixed-target DW compare the complete determinant spaces.
The dimensions may have zero coordinates, and both representation arguments vary freely. -/
theorem circ_eq_of_kernel_comparison {a b : Q → ℕ} {x y : R → ℕ}
    (F : CoordRep k R x → CoordRep k Q a) (G : CoordRep k R y → CoordRep k Q b)
    (τ : AIdx a b ≃ VIdx a b) (σ : AIdx x y ≃ VIdx x y)
    (hs : semiInvariants k a (eulerWeightRight b) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B))
    (hs' : semiInvariants k x (eulerWeightRight y) =
      Submodule.span k (Set.range fun B : CoordRep k R y ↦ schofieldPolyLeft σ B))
    (hF : Function.Injective (fun p : semiInvariants k a (eulerWeightRight b) ↦
      fun X : CoordRep k R x ↦ MvPolynomial.eval (arrowCoords a a k (F X)) p.val))
    (hG : Function.Injective (fun p : semiInvariants k b (coordLeftEulerWeight a) ↦
      fun Y : CoordRep k R y ↦ MvPolynomial.eval (arrowCoords b b k (G Y)) p.val))
    (u : kˣ) (hu : ∀ X Y, schofieldDet τ (F X) (G Y) = (u : k) * schofieldDet σ X Y) :
    circ k a b = circ k x y := by
  let c := schofieldKernel (k := k) τ
  let c' := schofieldKernel (k := k) σ
  let eS := schofieldSourceKernelEquiv τ hs
  let eT := schofieldTargetKernelEquiv (k := k) τ
  let eS' := schofieldSourceKernelEquiv σ hs'
  let : FiniteDimensional k (semiInvariants k a (eulerWeightRight b)) :=
    Module.Finite.of_injective
      (Submodule.inclusion (semiInvariants_le_restrictTotalDegree_of_span τ hs))
      (Submodule.inclusion_injective _)
  let : FiniteDimensional k (rowSpan c) := Module.Finite.equiv eS
  have hr : Function.Injective (fun p : rowSpan c ↦ fun X ↦ p.val (F X)) := by
    have hev (p : rowSpan c) (X : CoordRep k R x) :
        MvPolynomial.eval (arrowCoords a a k (F X)) (eS.symm p).val = p.val (F X) :=
      (schofieldSourceKernelEquiv_apply τ hs (eS.symm p) (F X)).symm.trans
        (congrFun (congrArg Subtype.val (eS.apply_symm_apply p)) (F X))
    intro p q hpq
    refine eS.symm.injective (hF (funext fun X ↦ ?_))
    exact (hev p X).trans ((congrFun hpq X).trans (hev q X).symm)
  have hc : Function.Injective (fun p : columnSpan c ↦ fun Y ↦ p.val (G Y)) := by
    intro p q hpq
    let r := eT.symm p
    let s := eT.symm q
    have hrs : (⟨r.val, schofieldTargetSpan_le τ r.property⟩ :
        semiInvariants k b (coordLeftEulerWeight a)) =
        ⟨s.val, schofieldTargetSpan_le τ s.property⟩ := by
      refine hG (funext fun Y ↦ ?_)
      have hp : MvPolynomial.eval (arrowCoords b b k (G Y)) r.val = p.val (G Y) :=
        (schofieldTargetKernelEquiv_apply τ r (G Y)).symm.trans
          (congrFun (congrArg Subtype.val (eT.apply_symm_apply p)) (G Y))
      have hq : MvPolynomial.eval (arrowCoords b b k (G Y)) s.val = q.val (G Y) :=
        (schofieldTargetKernelEquiv_apply τ s (G Y)).symm.trans
          (congrFun (congrArg Subtype.val (eT.apply_symm_apply q)) (G Y))
      exact hp.trans ((congrFun hpq Y).trans hq.symm)
    exact eT.symm.injective (Subtype.ext
      (congrArg (fun z : semiInvariants k b (coordLeftEulerWeight a) ↦ z.val) hrs))
  have hRank := finrank_kernel_restriction c G F hr hc
  have hkernel : (fun Y X ↦ c (G Y) (F X)) = fun Y ↦ (u : k) • c' Y := by
    funext Y X
    exact hu X Y
  rw [hkernel, rowSpan_unit_mul] at hRank
  exact eS.finrank_eq.trans (hRank.symm.trans eS'.finrank_eq.symm)

end Quiver.RepSpace.Reduction
