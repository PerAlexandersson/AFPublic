/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.HomogeneousCharacterSpace
public import AFPublic.Shared.RepresentationTheory.GL.TensorCharacterDecomposition
import Mathlib.Tactic

/-! # The finite Cauchy decomposition of the complete quiver character space -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Spanning

open MvPolynomial TauCeti
open scoped TensorProduct

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)

/-- The canonical additive group on the two Weyl factors, available to dependent families. -/
instance weylTensorAddCommGroup (m n : ℕ) (D : YoungDiagram) :
    AddCommGroup ((weylModuleOfShape ℂ m D).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n D).toSubmodule) := TensorProduct.addCommGroup

/-- One Cauchy summand with its actual endpoint gauge actions. -/
abbrev arrowCauchyShapeRep (d : ArrowIndex Q → ℕ) (e : ArrowIndex Q) (lam : (d e).Partition) :
    Representation ℂ (∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
      ((weylModuleOfShape ℂ (a e.2.1) (YoungDiagram.ofPartition lam)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ (a e.1) (YoungDiagram.ofPartition lam)).toSubmodule) :=
  (cauchyShapeRep (a e.2.1) (a e.1) lam).comp
    ((matrixInverseGaugeHom (a e.2.1) (a e.1)).comp (arrowGaugeHom a e))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Restricting the two-GL Cauchy theorem gives the actual arrow decomposition. -/
theorem arrowHomogeneousCauchyDecomposition (d : ArrowIndex Q → ℕ) (e : ArrowIndex Q) :
    Nonempty ((arrowHomogeneousRep a d e).Equiv
      (Representation.directSum fun lam : (d e).Partition ↦ arrowCauchyShapeRep a d e lam)) := by
  obtain ⟨E⟩ := matrixInverseGaugeCauchyDecomposition (a e.2.1) (a e.1) (d e)
  exact ⟨.mk E.toLinearEquiv (fun U ↦ E.isIntertwining' (arrowGaugeHom a e U))⟩

/-- A tuple of finite arrow shapes determines its full Cauchy summand. -/
abbrev arrowCauchyTensorRep (d : ArrowIndex Q → ℕ) (p : ∀ e : ArrowIndex Q, (d e).Partition) :=
  Representation.piTensorProduct fun e ↦ arrowCauchyShapeRep a d e (p e)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The finite tensor of homogeneous arrow blocks decomposes equivariantly over
all finite tuples of arrow shapes, including zero summands at invalid endpoint ranks. -/
theorem arrowTensorCauchyDecomposition [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (d : ArrowIndex Q → ℕ) :
    Nonempty ((arrowTensorRep a d).Equiv
      (Representation.directSum fun p : ∀ e : ArrowIndex Q, (d e).Partition ↦
        arrowCauchyTensorRep a d p)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  let E (e : ArrowIndex Q) := (arrowHomogeneousCauchyDecomposition a d e).some
  exact ⟨(Representation.Equiv.piTensorEquiv E).trans
    (Representation.piTensorDirectSumEquiv fun e lam ↦ arrowCauchyShapeRep a d e lam)⟩

/-- The complete character space, decomposed into its finite Cauchy summands. -/
def homogeneousCauchySemiInvariantEquiv (theta : Q → ℤ) (d : ArrowIndex Q → ℕ)
    (hdeg : semiInvariants ℂ a theta ≤
      weightedHomogeneousSubmodule ℂ sigmaBlockWeight (blockDegree d)) :
    semiInvariants ℂ a theta ≃ₗ[ℂ]
      ∀ p : ∀ e : ArrowIndex Q, (d e).Partition,
        Representation.linearCharacterSpace (arrowCauchyTensorRep a d p)
          (matrixWeightCharacter a theta) := by
  classical
  exact (homogeneousTensorSemiInvariantEquiv a theta d hdeg).trans
    (((arrowTensorCauchyDecomposition a d).some.linearCharacterSpaceEquiv
      (matrixWeightCharacter a theta)).trans
      (Representation.linearCharacterDirectSumEquiv _ _))

end Quiver.RepSpace.Spanning
