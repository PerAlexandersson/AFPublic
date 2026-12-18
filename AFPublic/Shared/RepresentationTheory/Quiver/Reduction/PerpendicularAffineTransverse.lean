/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineExtFamily
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteSliceRestriction
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomComplexTransport

/-! # Transversality in the actual finite coordinate representation spaces -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The actual linear part of F on arrow-entry coordinate spaces. -/
def affineExtFamily_linearCoordinates (x : P.Vertex → ℕ) :
    (RepVar x → k) →ₗ[k] (RepVar (P.simpleDimensionMap hT hQ x) → k) :=
  FiniteExtFamily.coordinateLinearPart (P.extFamilyDimensions hT hQ) (P.simpleExtLift hT hQ) x

/-- The exact coordinate transversality statement required by affine-slice restriction. -/
theorem affineExtFamily_transverse (x : P.Vertex → ℕ) :
    ∀ v : RepVar (P.simpleDimensionMap hT hQ x) → k,
      ∃ (H : VertexMaps k Q (fun i ↦ Fin (P.simpleDimensionMap hT hQ x i) → k)
          (fun i ↦ Fin (P.simpleDimensionMap hT hQ x i) → k)) (z : RepVar x → k),
        v = arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
          (-(homDifferential (P.affineExtFamily hT hQ x 0)
            (P.affineExtFamily hT hQ x 0) H)) + P.affineExtFamily_linearCoordinates hT hQ x z := by
  intro v
  let d := P.extFamilyDimensions hT hQ
  let S := P.extFamilySimples hT hQ
  let ξ := P.simpleExtLift hT hQ
  let s : ∀ v, FiniteExtFamily.Space (k := k) d x v ≃ₗ[k]
      (Fin (P.simpleDimensionMap hT hQ x v) → k) := FiniteExtFamily.coordinates d x
  let B := FiniteExtFamily.base d S x
  let A := arrowTransportEquiv s s
  let C := arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
  let z := A.symm (C.symm v)
  obtain ⟨H, X, hZ⟩ := P.affineExtFamily_block_transverse hT hQ x z
  let Hc := vertexTransportEquiv s s H
  have hB : P.affineExtFamily hT hQ x 0 = transport s B :=
    FiniteExtFamily.coordinateFamily_zero d S ξ x
  have hd := homDifferential_transport s s B B H
  change homDifferential (transport s B) (transport s B) Hc = A (homDifferential B B H) at hd
  simp only [← hB] at hd
  have hZc := congrArg (fun Z ↦ C (A Z)) hZ
  have hz : C (A z) = v := by rw [A.apply_symm_apply, C.apply_symm_apply]
  rw [hz, A.map_add, C.map_add] at hZc
  refine ⟨-Hc, arrowCoords x x k X, ?_⟩
  simp only [map_neg, neg_neg]
  rw [hd]
  change v = C (A (homDifferential B B H)) + C (A
    (FiniteExtFamily.linearPart d ξ x ((arrowCoords x x k).symm (arrowCoords x x k X))))
  rwa [LinearEquiv.symm_apply_apply]

/-- The family has exactly the advertised affine-linear arrow-coordinate formula. -/
theorem affineExtFamily_coordinate_formula (x : P.Vertex → ℕ) (X : CoordRep k P.Vertex x) :
    arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
      (P.affineExtFamily hT hQ x X) =
    arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
      (P.affineExtFamily hT hQ x 0) +
        P.affineExtFamily_linearCoordinates hT hQ x (arrowCoords x x k X) := by
  classical
  ext c
  have h := MvPolynomial.eval_affineCoordinates
    (arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
      (P.affineExtFamily hT hQ x 0))
    (P.affineExtFamily_linearCoordinates hT hQ x) (arrowCoords x x k X) c
  change MvPolynomial.eval (arrowCoords x x k X) (P.affineExtFamily_polynomials hT hQ x c) = _ at h
  rwa [P.eval_affineExtFamily_polynomials] at h

/-- Restriction to the actual Ext family is injective on every complete old weight space.
The semisimple base point need not be stable or Schur. -/
theorem affineExtFamily_evaluation_injective [CharZero k] (x : P.Vertex → ℕ) (θ : Q → ℤ) :
    Function.Injective (fun p : semiInvariants k (P.simpleDimensionMap hT hQ x) θ ↦
      fun X : CoordRep k P.Vertex x ↦
        MvPolynomial.eval
          (arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
            (P.affineExtFamily hT hQ x X)) p.val) := by
  intro p q hpq
  apply semiInvariant_affineRestriction_injective (P.affineExtFamily hT hQ x 0)
    (P.affineExtFamily_linearCoordinates hT hQ x) (P.affineExtFamily_transverse hT hQ x) θ
  funext z
  have h := congrFun hpq ((arrowCoords x x k).symm z)
  dsimp only at h
  rwa [P.affineExtFamily_coordinate_formula, LinearEquiv.apply_symm_apply] at h

/-- The literal polynomial substitution is injective on every complete old weight space. -/
theorem affineExtFamily_restriction_injective [CharZero k] (x : P.Vertex → ℕ) (θ : Q → ℤ) :
    Function.Injective (fun p : semiInvariants k (P.simpleDimensionMap hT hQ x) θ ↦
      MvPolynomial.aeval (P.affineExtFamily_polynomials hT hQ x) p.val) := by
  intro p q hpq
  apply P.affineExtFamily_evaluation_injective hT hQ x θ
  funext X
  have h := congrArg (MvPolynomial.eval (arrowCoords x x k X)) hpq
  have heval (a : MvPolynomial (RepVar (P.simpleDimensionMap hT hQ x)) k) :
      MvPolynomial.eval (arrowCoords x x k X)
        (MvPolynomial.aeval (P.affineExtFamily_polynomials hT hQ x) a) =
      MvPolynomial.eval
        (arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
          (P.affineExtFamily hT hQ x X)) a := by
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply,
      MvPolynomial.aeval_eq_eval]
    apply congrArg (fun z : RepVar (P.simpleDimensionMap hT hQ x) → k ↦ MvPolynomial.eval z a)
    funext c
    simpa only [MvPolynomial.aeval_eq_eval] using P.eval_affineExtFamily_polynomials hT hQ x X c
  rwa [heval, heval] at h

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
