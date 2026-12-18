/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomComplexBlocks
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAffineSlice
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import Mathlib.Tactic

/-! # The affine-linear family defined by fixed Ext representatives -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]

/-- Transport arbitrary arrow cochains with both chosen vertex bases. -/
def arrowTransportEquiv {V W V' W' : Q → Type}
    [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
    [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
    [∀ v, AddCommGroup (V' v)] [∀ v, Module k (V' v)]
    [∀ v, AddCommGroup (W' v)] [∀ v, Module k (W' v)]
    (s : ∀ v, V v ≃ₗ[k] V' v) (t : ∀ v, W v ≃ₗ[k] W' v) :
    ArrowMaps k Q V W ≃ₗ[k] ArrowMaps k Q V' W' where
  toFun z v w a := (t w).toLinearMap.comp ((z v w a).comp (s v).symm.toLinearMap)
  invFun z v w a := (t w).symm.toLinearMap.comp ((z v w a).comp (s v).toLinearMap)
  left_inv z := by funext v w a; apply LinearMap.ext; intro x; simp
  right_inv z := by funext v w a; apply LinearMap.ext; intro x; simp
  map_add' z z' := by funext v w a; apply LinearMap.ext; intro x; simp
  map_smul' c z := by funext v w a; apply LinearMap.ext; intro x; simp

namespace FiniteExtFamily

variable {R : Type} [Fintype R] [Quiver.{0} R]
variable (d : R → Q → ℕ) (S : ∀ i, CoordRep k Q (d i))
variable (ξ : ∀ i j : R, ((i ⟶ j) → k) →ₗ[k]
  ArrowMaps k Q (fun v ↦ Fin (d i v) → k) (fun v ↦ Fin (d j v) → k))

/-- Index individual simple copies, keeping their vertex and multiplicity labels. -/
abbrev Copy (x : R → ℕ) := Σ i : R, Fin (x i)

/-- Actual direct-sum vertex spaces of the old representation. -/
abbrev Space (x : R → ℕ) (v : Q) := ∀ p : Copy x, Fin (d p.1 v) → k

/-- The old dimension vector is the positive linear combination of the simple dimensions. -/
def dimension (x : R → ℕ) (v : Q) : ℕ := ∑ i, x i * d i v

/-- The constant point of the affine family is the actual sum of the fixed simple objects. -/
def base (x : R → ℕ) : RepSpace k Q (Space (k := k) d x) :=
  piRep (fun p : Copy x ↦ S p.1)

/-- Insert each new arrow entry in its fixed old Ext-cochain block. -/
def linearPart (x : R → ℕ) :
    CoordRep k R x →ₗ[k] RepSpace k Q (Space (k := k) d x) := by
  classical
  let L : CoordRep k R x →ₗ[k] (∀ p q : Copy x,
      ArrowMaps k Q (fun v ↦ Fin (d p.1 v) → k) (fun v ↦ Fin (d q.1 v) → k)) := {
    toFun X p q :=
      ξ p.1 q.1 (fun a ↦ X p.1 q.1 a (Pi.single p.2 1) q.2)
    map_add' _ _ := funext fun p ↦ funext fun q ↦ (ξ p.1 q.1).map_add _ _
    map_smul' c _ := funext fun p ↦ funext fun q ↦ (ξ p.1 q.1).map_smul c _ }
  exact arrowBlockEquiv.symm.toLinearMap.comp L

/-- Constant coordinates of the old direct sum in its advertised dimension. -/
def coordinates (x : R → ℕ) (v : Q) :
    Space (k := k) d x v ≃ₗ[k] (Fin (dimension d x v) → k) :=
  LinearEquiv.ofFinrankEq _ _ (by
    change Module.finrank k (∀ p : Copy x, Fin (d p.1 v) → k) =
      Module.finrank k (Fin (dimension d x v) → k)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_pi_fintype]
    rw [Fintype.sum_sigma]
    simp [dimension])

/-- The actual affine-linear old representation F(X). -/
def coordinateFamily (x : R → ℕ) (X : CoordRep k R x) : CoordRep k Q (dimension d x) :=
  transport (coordinates d x) (base d S x + linearPart d ξ x X)

/-- Its actual constant point. -/
theorem coordinateFamily_zero (x : R → ℕ) :
    coordinateFamily d S ξ x 0 = transport (coordinates d x) (base d S x) := by
  simp only [coordinateFamily, map_zero, add_zero]

variable [∀ i j : R, Finite (i ⟶ j)]

/-- Linear part in the actual old and new polynomial coordinate indices. -/
def coordinateLinearPart (x : R → ℕ) :
    (RepVar x → k) →ₗ[k] (RepVar (dimension d x) → k) :=
  (arrowCoords (dimension d x) (dimension d x) k).toLinearMap.comp
    ((arrowTransportEquiv (coordinates d x) (coordinates d x)).toLinearMap.comp
      ((linearPart d ξ x).comp (arrowCoords x x k).symm.toLinearMap))

/-- The concrete polynomial substitution of the affine family; no rational denominators. -/
def polynomialCoordinates (x : R → ℕ) :
    RepVar (dimension d x) → MvPolynomial (RepVar x) k := by
  classical
  let _ (i j : R) : Fintype (i ⟶ j) := Fintype.ofFinite _
  exact MvPolynomial.affineCoordinates
    (arrowCoords (dimension d x) (dimension d x) k (coordinateFamily d S ξ x 0))
      (coordinateLinearPart d ξ x)

/-- Evaluating the polynomial substitution gives exactly the constructed old representation. -/
theorem eval_polynomialCoordinates (x : R → ℕ) (X : CoordRep k R x)
    (c : RepVar (dimension d x)) :
    MvPolynomial.eval (arrowCoords x x k X) (polynomialCoordinates d S ξ x c) =
      arrowCoords (dimension d x) (dimension d x) k (coordinateFamily d S ξ x X) c := by
  classical
  let _ (i j : R) : Fintype (i ⟶ j) := Fintype.ofFinite _
  let z := arrowCoords x x k X
  let L := coordinateLinearPart d ξ x
  have hL : L z = ∑ j, z j • L (Pi.single j 1) := by
    calc
      _ = L (∑ j, z j • Pi.single j 1) := by
        congr 1
        simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
          (Finset.univ_sum_single z).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  have heval : MvPolynomial.eval z (polynomialCoordinates d S ξ x c) =
      arrowCoords (dimension d x) (dimension d x) k (coordinateFamily d S ξ x 0) c + L z c := by
    change MvPolynomial.eval z
      (MvPolynomial.affineCoordinates
        (arrowCoords (dimension d x) (dimension d x) k (coordinateFamily d S ξ x 0))
          L c) = _
    simp only [MvPolynomial.affineCoordinates, map_add, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [hL]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [heval, coordinateFamily_zero]
  change arrowCoords (dimension d x) (dimension d x) k
      ((arrowTransportEquiv (coordinates d x) (coordinates d x)) (base d S x)) c +
      arrowCoords (dimension d x) (dimension d x) k
        ((arrowTransportEquiv (coordinates d x) (coordinates d x))
          (linearPart d ξ x ((arrowCoords x x k).symm (arrowCoords x x k X)))) c = _
  rw [LinearEquiv.symm_apply_apply]
  let B0 : ArrowMaps k Q (Space (k := k) d x) (Space (k := k) d x) := base d S x
  let Z : ArrowMaps k Q (Space (k := k) d x) (Space (k := k) d x) := linearPart d ξ x X
  change arrowCoords (dimension d x) (dimension d x) k
      ((arrowTransportEquiv (coordinates d x) (coordinates d x)) B0) c +
      arrowCoords (dimension d x) (dimension d x) k
        ((arrowTransportEquiv (coordinates d x) (coordinates d x)) Z) c =
    arrowCoords (dimension d x) (dimension d x) k
      ((arrowTransportEquiv (coordinates d x) (coordinates d x)) (B0 + Z)) c
  exact (congrFun (((arrowTransportEquiv (coordinates d x) (coordinates d x)).trans
    (arrowCoords (dimension d x) (dimension d x) k)).map_add B0 Z) c).symm

end FiniteExtFamily

end Quiver.RepSpace.Reduction
