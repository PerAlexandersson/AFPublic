/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # The actual target-extension connecting matrix -/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Quiver Q]
variable {U C V : Q → Type*}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
variable [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The extension is in the target, so the off-diagonal block has positive sign. -/
@[expose] def targetExtensionDifferential (ξ : ArrowMaps k Q C U) :
    VertexMaps k Q V C →ₗ[k] ArrowMaps k Q V U where
  toFun h i j a := (ξ i j a).comp (h i)
  map_add' h g := by ext; simp
  map_smul' c h := by ext; simp

/-- No bases or quotient identifications enter the triangular Hom-complex formula. -/
theorem homDifferential_targetExtension (A : RepSpace k Q U) (B : RepSpace k Q C)
    (T : RepSpace k Q V) (ξ : ArrowMaps k Q C U)
    (f : VertexMaps k Q V U) (g : VertexMaps k Q V C) (i j : Q) (a : i ⟶ j) :
    homDifferential T (upperBlockRep A B ξ) (fun i => (f i).prod (g i)) i j a =
      (homDifferential T A f i j a + targetExtensionDifferential ξ g i j a).prod
        (homDifferential T B g i j a) := by
  refine LinearMap.ext fun x ↦ ?_
  simp [homDifferential_apply, upperBlockRep, targetExtensionDifferential]
  abel

/-- The actual connecting block on Hom and Ext, linear in all extension cochains. -/
@[expose] def targetConnectingLinear (A : RepSpace k Q U) (B : RepSpace k Q C) :
    ArrowMaps k Q C U →ₗ[k] (homSpace A B →ₗ[k] extSpace A A) where
  toFun ξ := ((LinearMap.range (homDifferential A A)).mkQ.comp
    (targetExtensionDifferential ξ)).comp (homSpace A B).subtype
  map_add' ξ η := by
    refine LinearMap.ext fun h ↦ ?_
    change (LinearMap.range (homDifferential A A)).mkQ
      (fun i j a => ((ξ + η) i j a).comp (h.val i)) = _
    rw [show (fun i j a => ((ξ + η) i j a).comp (h.val i)) =
      (fun i j a => (ξ i j a).comp (h.val i)) +
        (fun i j a => (η i j a).comp (h.val i)) from rfl, map_add]
    rfl
  map_smul' c ξ := by
    refine LinearMap.ext fun h ↦ ?_
    change (LinearMap.range (homDifferential A A)).mkQ
      (fun i j a => ((c • ξ) i j a).comp (h.val i)) = _
    rw [show (fun i j a => ((c • ξ) i j a).comp (h.val i)) =
      c • (fun i j a => (ξ i j a).comp (h.val i)) from rfl, map_smul]
    rfl

/-- On a morphism, the connecting class is represented by the actual arrow products. -/
theorem targetConnectingLinear_apply (A : RepSpace k Q U) (B : RepSpace k Q C)
    (ξ : ArrowMaps k Q C U) (h : homSpace A B) :
    targetConnectingLinear A B ξ h = (LinearMap.range (homDifferential A A)).mkQ
      (fun i j a => (ξ i j a).comp (h.val i)) := rfl

/-- The source deformation of the inclusion has no quotient component. In
particular its first-order Ext projection is exactly `-[δ]`, with no `ξ` term. -/
theorem homDifferential_sourceVariation_inclusion (A : RepSpace k Q U)
    (B : RepSpace k Q C) (ξ : ArrowMaps k Q C U) (δ : RepSpace k Q U)
    (i j : Q) (a : i ⟶ j) :
    homDifferential (A + δ) (upperBlockRep A B ξ)
      (fun i => (LinearMap.id : U i →ₗ[k] U i).prod 0) i j a =
        (-δ i j a).prod 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp [homDifferential_apply, upperBlockRep]

variable {H E Z : Type*} [Fintype Z]

/-- The actual matrix in fixed Hom and Ext bases, with every extension parameter
retained. In the application `H = Fin (d-1)` and `E = Fin d`. -/
@[expose] def targetConnectingMatrix (A : RepSpace k Q U) (B : RepSpace k Q C)
    (bH : Module.Basis H k (homSpace A B)) (bE : Module.Basis E k (extSpace A A))
    (bZ : Module.Basis Z k (ArrowMaps k Q C U)) : Matrix E H (MvPolynomial Z k) :=
  fun i j => ∑ z, MvPolynomial.X z *
    MvPolynomial.C (bE.repr (targetConnectingLinear A B (bZ z) (bH j)) i)

/-- The matrix is linear, rather than merely vanishing at the origin. -/
theorem targetConnectingMatrix_isHomogeneous (A : RepSpace k Q U) (B : RepSpace k Q C)
    (bH : Module.Basis H k (homSpace A B)) (bE : Module.Basis E k (extSpace A A))
    (bZ : Module.Basis Z k (ArrowMaps k Q C U)) (i : E) (j : H) :
    (targetConnectingMatrix A B bH bE bZ i j).IsHomogeneous 1 := by
  change (∑ z, MvPolynomial.X z * MvPolynomial.C
    (bE.repr (targetConnectingLinear A B (bZ z) (bH j)) i)).IsHomogeneous 1
  apply MvPolynomial.IsHomogeneous.sum
  intro z _
  rw [mul_comm]
  exact (MvPolynomial.isHomogeneous_X k z).C_mul _

/-- Evaluation gives the connecting map of the evaluated extension, in the SAME bases. -/
theorem eval_targetConnectingMatrix (A : RepSpace k Q U) (B : RepSpace k Q C)
    (bH : Module.Basis H k (homSpace A B)) (bE : Module.Basis E k (extSpace A A))
    (bZ : Module.Basis Z k (ArrowMaps k Q C U)) (z : Z → k) :
    (targetConnectingMatrix A B bH bE bZ).map (MvPolynomial.eval z) =
      (fun i j => bE.repr (targetConnectingLinear A B (∑ z', z z' • bZ z') (bH j)) i) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [targetConnectingMatrix, map_sum, map_smul, LinearMap.sum_apply]

/-- The split extension is the zero matrix, with no choice of a generic point. -/
theorem eval_zero_targetConnectingMatrix (A : RepSpace k Q U) (B : RepSpace k Q C)
    (bH : Module.Basis H k (homSpace A B)) (bE : Module.Basis E k (extSpace A A))
    (bZ : Module.Basis Z k (ArrowMaps k Q C U)) :
    (targetConnectingMatrix A B bH bE bZ).map (MvPolynomial.eval (fun _ => 0)) = 0 := by
  rw [eval_targetConnectingMatrix]
  simp
  rfl

end Quiver.RepSpace
