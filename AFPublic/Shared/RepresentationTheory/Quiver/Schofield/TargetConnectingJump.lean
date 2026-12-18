/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.CofactorRankDrop
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnecting
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The Hom-dimension jump on the common cofactor locus

A kernel vector of the target connecting matrix lifts to a morphism to the upper
block extension. Its projection to the quotient distinguishes it from the inclusion.
-/

public section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Quiver Q] [Finite Q]
variable {U C : Q → Type*}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)] [∀ i, FiniteDimensional k (U i)]
variable [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, FiniteDimensional k (C i)]

/-- A nonzero morphism killed by the connecting map lifts independently of the inclusion. -/
theorem two_le_finrank_of_targetConnectingLinear_eq_zero
    (A : RepSpace k Q U) (B : RepSpace k Q C) (ξ : ArrowMaps k Q C U)
    (idA : homSpace A A) (hid : idA ≠ 0) (g : homSpace A B) (hg : g ≠ 0)
    (hg0 : targetConnectingLinear A B ξ g = 0) :
    2 ≤ Module.finrank k (homSpace A (upperBlockRep A B ξ)) := by
  rw [targetConnectingLinear_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg0
  change targetExtensionDifferential ξ g.val ∈ LinearMap.range (homDifferential A A) at hg0
  obtain ⟨a, ha⟩ := hg0
  have hprod (u : VertexMaps k Q U U) (v : VertexMaps k Q U C)
      (hu : homDifferential A A u + targetExtensionDifferential ξ v = 0)
      (hv : homDifferential A B v = 0) :
      (fun i => (u i).prod (v i)) ∈ homSpace A (upperBlockRep A B ξ) := by
    change homDifferential A (upperBlockRep A B ξ) (fun i => (u i).prod (v i)) = 0
    funext i j b
    rw [homDifferential_targetExtension]
    have hu' := congrFun (congrFun (congrFun hu i) j) b
    have hv' := congrFun (congrFun (congrFun hv i) j) b
    change homDifferential A A u i j b + targetExtensionDifferential ξ v i j b = 0 at hu'
    change homDifferential A B v i j b = 0 at hv'
    rw [hu', hv']
    apply LinearMap.ext
    intro x
    rfl
  have hinc : homDifferential A A idA.val + targetExtensionDifferential ξ 0 = 0 := by
    simp only [show homDifferential A A idA.val = 0 from idA.property, map_zero, add_zero]
  have hlift : homDifferential A A (-a) + targetExtensionDifferential ξ g.val = 0 := by
    rw [map_neg, ha, neg_add_cancel]
  let inc : homSpace A (upperBlockRep A B ξ) :=
    ⟨fun i => (idA.val i).prod 0, hprod idA.val 0 hinc (map_zero _)⟩
  let lift : homSpace A (upperBlockRep A B ξ) :=
    ⟨fun i => ((-a) i).prod (g.val i), hprod (-a) g.val hlift g.property⟩
  have hinc_ne : inc ≠ 0 := by
    intro he
    apply hid
    apply Subtype.ext
    exact congrArg (fun h : homSpace A (upperBlockRep A B ξ) =>
      fun i => (LinearMap.fst k (U i) (C i)).comp (h.val i)) he
  have hind : LinearIndependent k ![inc, lift] := by
    apply (LinearIndependent.pair_iff' hinc_ne).2
    intro c he
    apply hg
    apply Subtype.ext
    funext i
    have hi := congrArg (fun h : homSpace A (upperBlockRep A B ξ) =>
      (LinearMap.snd k (U i) (C i)).comp (h.val i)) he
    change (LinearMap.snd k (U i) (C i)).comp (c • (idA.val i).prod 0) = g.val i at hi
    change g.val i = 0
    simpa only [LinearMap.comp_smul, LinearMap.snd_prod, smul_zero] using hi.symm
  simpa only [Fintype.card_fin] using hind.fintype_card_le_finrank

/-- At every zero of a common divisor of the maximal minors, the upper block
extension has at least two independent morphisms from its subrepresentation. -/
theorem two_le_finrank_homSpace_upperBlockRep_of_dvd_signedMaximalMinor
    {Z : Type*} [Fintype Z] {n : ℕ} (A : RepSpace k Q U) (B : RepSpace k Q C)
    (idA : homSpace A A) (hid : idA ≠ 0)
    (bH : Module.Basis (Fin n) k (homSpace A B))
    (bE : Module.Basis (Fin (n + 1)) k (extSpace A A))
    (bZ : Module.Basis Z k (ArrowMaps k Q C U)) (z : Z → k)
    {f : MvPolynomial Z k} (hf : MvPolynomial.eval z f = 0)
    (hdiv : ∀ i, f ∣ Matrix.signedMaximalMinor (targetConnectingMatrix A B bH bE bZ) i) :
    2 ≤ Module.finrank k (homSpace A (upperBlockRep A B (∑ i, z i • bZ i))) := by
  let ξ : ArrowMaps k Q C U := ∑ i, z i • bZ i
  obtain ⟨x, hx, hxker⟩ := Matrix.exists_kernel_of_dvd_signedMaximalMinor (MvPolynomial.eval z)
    (targetConnectingMatrix A B bH bE bZ) hf hdiv
  let g : homSpace A B := bH.equivFun.symm x
  have hrepr : (⇑(bH.repr g) : Fin n → k) = x := by
    rw [← Module.Basis.equivFun_apply]
    exact bH.equivFun.apply_symm_apply x
  have hg : g ≠ 0 := by
    intro hzero
    apply hx
    rw [← hrepr, hzero, map_zero, Finsupp.coe_zero]
  have hcoords : (targetConnectingMatrix A B bH bE bZ).map (MvPolynomial.eval z) =
      LinearMap.toMatrix bH bE (targetConnectingLinear A B ξ) := by
    rw [eval_targetConnectingMatrix]
    ext i j
    simp only [LinearMap.toMatrix_apply, ξ]
  have hg0 : targetConnectingLinear A B ξ g = 0 := by
    apply bE.equivFun.injective
    rw [map_zero, Module.Basis.equivFun_apply,
      ← LinearMap.toMatrix_mulVec_repr bH bE (targetConnectingLinear A B ξ) g,
      hrepr, ← hcoords]
    exact hxker
  exact two_le_finrank_of_targetConnectingLinear_eq_zero A B ξ idA hid g hg hg0

end Quiver.RepSpace
