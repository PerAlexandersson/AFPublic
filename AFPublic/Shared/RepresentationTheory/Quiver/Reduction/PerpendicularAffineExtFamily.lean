/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularExtRepresentatives
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomComplexTransport
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExtFamilyComplexMaps
import Mathlib.Tactic

/-! # The actual perpendicular affine Ext family and transversality -/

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

/-- The actual old simple dimensions used in F. -/
abbrev extFamilyDimensions (i : P.Vertex) : Q → ℕ := (P.simpleObject hT hQ i).dimension

/-- The actual old simple representations used in F. -/
abbrev extFamilySimples (i : P.Vertex) : CoordRep k Q (P.extFamilyDimensions hT hQ i) :=
  (P.simpleObject hT hQ i).representation

/-- F uses the actual old simples and their fixed actual Ext representatives. -/
def affineExtFamily (x : P.Vertex → ℕ) (X : CoordRep k P.Vertex x) :
    CoordRep k Q (P.simpleDimensionMap hT hQ x) :=
  FiniteExtFamily.coordinateFamily (P.extFamilyDimensions hT hQ) (P.extFamilySimples hT hQ)
    (P.simpleExtLift hT hQ) x X

/-- The actual polynomial arrow coordinates of F, with no rational denominators. -/
def affineExtFamily_polynomials (x : P.Vertex → ℕ) :
    RepVar (P.simpleDimensionMap hT hQ x) → MvPolynomial (RepVar x) k :=
  FiniteExtFamily.polynomialCoordinates (P.extFamilyDimensions hT hQ)
    (P.extFamilySimples hT hQ) (P.simpleExtLift hT hQ) x

/-- The polynomial substitution specializes to the actual F(X) at every point. -/
theorem eval_affineExtFamily_polynomials (x : P.Vertex → ℕ) (X : CoordRep k P.Vertex x)
    (c : RepVar (P.simpleDimensionMap hT hQ x)) :
    MvPolynomial.eval (arrowCoords x x k X) (P.affineExtFamily_polynomials hT hQ x c) =
      arrowCoords (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ x) k
        (P.affineExtFamily hT hQ x X) c :=
  FiniteExtFamily.eval_polynomialCoordinates _ _ _ x X c

/-- Transversality before the fixed old-vertex coordinate change. Every cochain is covered. -/
theorem affineExtFamily_block_transverse (x : P.Vertex → ℕ)
    (z : ArrowMaps k Q (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) x)
      (FiniteExtFamily.Space (k := k) (P.extFamilyDimensions hT hQ) x)) :
    ∃ H X, z = homDifferential
      (FiniteExtFamily.base (P.extFamilyDimensions hT hQ) (P.extFamilySimples hT hQ) x)
      (FiniteExtFamily.base (P.extFamilyDimensions hT hQ) (P.extFamilySimples hT hQ) x) H +
        FiniteExtFamily.cochainLift (P.extFamilyDimensions hT hQ)
          (P.simpleExtLift hT hQ) x x X := by
  classical
  let Z := arrowBlockEquiv z
  choose H hH using fun p q : FiniteExtFamily.Copy x ↦
    P.simpleCochain_decomposition hT hQ p.1 q.1 (Z p q)
  let X : ArrowMaps k P.Vertex (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (x i) → k) :=
    fun i j a ↦ Matrix.toLin'
    (fun r s ↦ P.simpleExtQuotient hT hQ i j (Z ⟨i, s⟩ ⟨j, r⟩) a)
  refine ⟨vertexBlockEquiv.symm H, X, ?_⟩
  apply arrowBlockEquiv.injective
  rw [map_add]
  funext p q
  simp only [Pi.add_apply]
  rw [FiniteExtFamily.base_differential_block, FiniteExtFamily.cochainLift_block]
  have hblock : vertexBlockEquiv (vertexBlockEquiv.symm H) p q = H p q :=
    congrFun (congrFun (vertexBlockEquiv.apply_symm_apply H) p) q
  rw [hblock]
  have hX : (fun a ↦ X p.1 q.1 a (Pi.single p.2 1) q.2) =
      P.simpleExtQuotient hT hQ p.1 q.1 (Z p q) := by
    funext a
    simp [X, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hX]
  exact hH p q

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
