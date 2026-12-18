/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ConnectingField
import AFPublic.Shared.LinearAlgebra.Matrix.CofactorRankDrop

/-!
# Rank of the target connecting map after scalar extension

A nonzero maximal minor remains nonzero at algebraically independent extension coordinates.
The associated connecting classes are therefore linearly independent over the larger field.
-/

public section

namespace Quiver.RepSpace

open Module MvPolynomial

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a c : Q → ℕ}

/-- A nonzero maximal minor ensures that the connecting classes of the Hom basis are independent
at algebraically independent extension coordinates. -/
theorem linearIndependent_targetConnecting_of_minor (L : Type) [Field L] [Algebra k L]
    (A : CoordRep k Q a) (B : CoordRep k Q c) [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {n : ℕ} (bE : Basis (Fin (n + 1)) k (extSpace A A))
    (bH : Basis (Fin n) k (homSpace A B)) {Z : Type} [Fintype Z]
    (bZ : Module.Basis Z k (ArrowMaps k Q (fun i => Fin (c i) → k) (fun i => Fin (a i) → k)))
    (z : Z → L) (hz : AlgebraicIndependent k z)
    (hm : ∃ i, Matrix.signedMaximalMinor (targetConnectingMatrix A B bH bE bZ) i ≠ 0) :
    LinearIndependent L (fun i => targetConnectingLinear (extendRep L A) (extendRep L B)
      (∑ j, z j • extendArrow (k := k) L (bZ j)) (extendHom (k := k) L (bH i))) := by
  let M := targetConnectingMatrix A B bH bE bZ
  let φ : MvPolynomial Z k →+* L := (aeval z).toRingHom
  have hinj : Function.Injective (M.map φ).mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    apply (Matrix.linearIndependent_cols_iff_exists_signedMaximalMinor_ne_zero _).mpr
    obtain ⟨i, hi⟩ := hm
    refine ⟨i, ?_⟩
    rw [← Matrix.map_signedMaximalMinor]
    intro hzero
    exact hi (hz.eq_zero_of_aeval_eq_zero _
      (by simpa only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using hzero))
  have hM : M.map φ = ∑ j, z j • connectingSlice A B bH bE bZ (algebraMap k L) j := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [M, targetConnectingMatrix, Matrix.map_apply, map_sum, map_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, connectingSlice, φ, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X, aeval_C]
  apply Fintype.linearIndependent_iff.mpr
  intro x hx i
  have hker : (M.map φ).mulVec x = 0 := by
    apply extendSelfExt_injective L A bE
    rw [map_zero, hM]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, map_sum, map_smul, connectingSlice_eq]
    calc
      _ = targetConnectingLinear (extendRep L A) (extendRep L B)
          (∑ j, z j • extendArrow (k := k) L (bZ j))
          (∑ j, x j • extendHom (k := k) L (bH j)) := by
        rw [map_sum (targetConnectingLinear (extendRep L A) (extendRep L B)), LinearMap.sum_apply]
        simp only [map_sum, map_smul, LinearMap.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_congr rfl fun l _ => smul_comm (z j) (x l) _
      _ = 0 := by simpa only [map_sum, map_smul] using hx
  have hzero : x = 0 := hinj (by simpa only [Matrix.mulVec_zero] using hker)
  exact congrFun hzero i

end Quiver.RepSpace
