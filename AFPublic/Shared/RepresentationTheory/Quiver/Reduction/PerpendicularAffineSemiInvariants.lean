/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineCircle
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
import Mathlib.Algebra.MvPolynomial.Funext
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineTransverse
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineDeterminant
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineExtFamily
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEulerIsometry
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! # The actual restriction identifies the complete semi-invariant spaces -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Substitution by the literal affine polynomial coordinates of F. -/
def affineExtFamily_restrictionLinear (x : P.Vertex → ℕ) :
    MvPolynomial (RepVar (P.simpleDimensionMap hT hQ x)) k →ₗ[k]
      MvPolynomial (RepVar x) k :=
  (MvPolynomial.aeval (P.affineExtFamily_polynomials hT hQ x)).toLinearMap

omit [IsAlgClosed k] [CharZero k] in
/-- Polynomial substitution evaluates to the actual old family at every new point. -/
theorem affineExtFamily_restriction_eval (x : P.Vertex → ℕ) (X : CoordRep k P.Vertex x)
    (p : MvPolynomial (RepVar (P.simpleDimensionMap hT hQ x)) k) :
    MvPolynomial.eval (arrowCoords x x k X) (P.affineExtFamily_restrictionLinear hT hQ x p) =
      MvPolynomial.eval
        (arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
          (P.affineExtFamily hT hQ x X)) p := by
  change MvPolynomial.eval _ (MvPolynomial.aeval _ p) = _
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  apply congrArg (fun z : RepVar (P.simpleDimensionMap hT hQ x) → k ↦ MvPolynomial.eval z p)
  funext c
  simpa only [MvPolynomial.aeval_eq_eval] using P.eval_affineExtFamily_polynomials hT hQ x X c

/-- Fixed-target Schofield generators lift, and the two slice injections force the full image. -/
theorem affineExtFamily_semiInvariants_map (x y : P.Vertex → ℕ)
    (hxy : eulerForm P.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0) :
    (semiInvariants k (P.simpleDimensionMap hT hQ x)
      (eulerWeightRight (P.simpleDimensionMap hT hQ y))).map
        (P.affineExtFamily_restrictionLinear hT hQ x) =
      semiInvariants k x (eulerWeightRight y) := by
  classical
  let A := P.simpleDimensionMap hT hQ x
  let B := P.simpleDimensionMap hT hQ y
  let L := P.affineExtFamily_restrictionLinear hT hQ x
  let S := semiInvariants k A (eulerWeightRight B)
  let S' := semiInvariants k x (eulerWeightRight y)
  have hi := P.simpleDimensionMapZ_euler_isometry hT hQ
    (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ))
  rw [P.simpleDimensionMap_map_nat, P.simpleDimensionMap_map_nat] at hi
  let τ := schofieldIndexOfEulerZero x y hxy
  let σ := schofieldIndexOfEulerZero A B (hi.symm.trans hxy)
  obtain ⟨u, hu⟩ := P.affineExtFamily_schofieldDet hT hQ x y τ σ
  have hS' := sourceDeterminantalSpanningInput_of_acyclic (P.acyclicBy hT hQ)
    (fun a ↦ Spanning.determinantalSpanning_charZero_of_acyclic (k := k) a (P.acyclicBy hT hQ))
  have hle : S' ≤ S.map L := by
    rw [show S' = _ from hS' x y τ]
    apply Submodule.span_le.mpr
    rintro _ ⟨Y, rfl⟩
    refine ⟨(↑u⁻¹ : k) • schofieldPolyLeft σ (P.affineExtFamily hT hQ y Y),
      Submodule.smul_mem S _ (schofieldPolyLeft_mem_semiInvariants σ _), ?_⟩
    refine MvPolynomial.funext fun z ↦ ?_
    let X : CoordRep k P.Vertex x := (arrowCoords x x k).symm z
    have hz : arrowCoords x x k X = z := LinearEquiv.apply_symm_apply _ z
    rw [← hz]
    change MvPolynomial.eval (arrowCoords x x k X)
      (P.affineExtFamily_restrictionLinear hT hQ x _) = _
    rw [P.affineExtFamily_restriction_eval, MvPolynomial.smul_eval,
      eval_schofieldPolyLeft, eval_schofieldPolyLeft, hu]
    exact Units.inv_mul_cancel_left u _
  have hL : Function.Injective (L.domRestrict S) :=
    P.affineExtFamily_restriction_injective hT hQ x (eulerWeightRight B)
  let eqv := (LinearEquiv.ofInjective (L.domRestrict S) hL).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict S L))
  let : FiniteDimensional k S :=
    (Spanning.determinantalSpanning_charZero_of_acyclic (k := k) A hQ).finiteDimensional _
  let : FiniteDimensional k (S.map L) := Module.Finite.equiv eqv
  have hrank : Module.finrank k S' = Module.finrank k (S.map L) :=
    (P.affineExtFamily_circ hT hQ x y hxy).symm.trans eqv.finrank_eq
  exact (Submodule.eq_of_le_of_finrank_eq hle hrank).symm

/-- The complete-space equivalence is the actual polynomial restriction to the affine Ext family. -/
def affineExtFamily_semiInvariantsEquiv (x y : P.Vertex → ℕ)
    (hxy : eulerForm P.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0) :
    semiInvariants k (P.simpleDimensionMap hT hQ x)
      (eulerWeightRight (P.simpleDimensionMap hT hQ y)) ≃ₗ[k]
        semiInvariants k x (eulerWeightRight y) :=
  (LinearEquiv.ofInjective
    ((P.affineExtFamily_restrictionLinear hT hQ x).domRestrict _)
      (P.affineExtFamily_restriction_injective hT hQ x _)).trans
    (LinearEquiv.ofEq _ _ ((LinearMap.range_domRestrict _ _).trans
      (P.affineExtFamily_semiInvariants_map hT hQ x y hxy)))

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
