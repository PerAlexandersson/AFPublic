/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnecting
import AFPublic.Shared.LinearAlgebra.Matrix.PrimeKernel
import AFPublic.Shared.LinearAlgebra.Matrix.PrimeTangent

/-!
# Tangent annihilators of target connecting slices

At the generic point of a common divisor of the maximal minors, a specialized
kernel vector has first-order images lying in a proper subspace of self Ext.
-/

public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q L : Type} [Field k] [Field L] [Quiver.{0} Q] {a c : Q → ℕ}
variable (A : CoordRep k Q a) (B : CoordRep k Q c) {n : ℕ} {Z : Type} [Fintype Z]
variable (h : Module.Basis (Fin n) k (homSpace A B))
  (e : Module.Basis (Fin (n + 1)) k (extSpace A A))
  (b : Module.Basis Z k (ArrowMaps k Q (fun i => Fin (c i) → k) (fun i => Fin (a i) → k)))

/-- The connecting map in one extension coordinate, with coefficients mapped to `L`. -/
@[expose] def connectingSlice (ι : k →+* L) (z : Z) : Matrix (Fin (n + 1)) (Fin n) L :=
  fun i j => ι (e.repr (targetConnectingLinear A B (b z) (h j)) i)

/-- A common irreducible divisor of the maximal minors yields a nonzero kernel
vector at the corresponding generic point and a common annihilator for its slice images. -/
theorem exists_singular_connecting_vector
    (φ : MvPolynomial Z k →+* L) {p : MvPolynomial Z k} (hp : Irreducible p)
    (hφ : ∀ q, φ q = 0 ↔ p ∣ q)
    (hd : ∀ i, p ∣ Matrix.signedMaximalMinor (targetConnectingMatrix A B h e b) i) :
    ∃ (x : Fin n → L) (D : (Fin (n + 1) → L) →ₗ[L] L), x ≠ 0 ∧ D ≠ 0 ∧
      (∑ z, φ (MvPolynomial.X z) •
        (connectingSlice A B h e b (φ.comp MvPolynomial.C) z).mulVec x) = 0 ∧
      ∀ z, D ((connectingSlice A B h e b (φ.comp MvPolynomial.C) z).mulVec x) = 0 := by
  let M := targetConnectingMatrix A B h e b
  let s := connectingSlice A B h e b (φ.comp MvPolynomial.C)
  have hp0 : φ p = 0 := (hφ p).mpr dvd_rfl
  obtain ⟨u, v, ⟨j, hj⟩, huv⟩ := M.exists_polynomial_kernel_mod_prime hp hd
  have hu : (φ ∘ u) ≠ 0 := by
    exact fun hz ↦ hj ((hφ (u j)).mp (congrFun hz j))
  obtain ⟨D, hD, _, hder⟩ := M.exists_tangent_annihilator φ hp0 u v hu huv
  have hM : M.map φ = ∑ z, φ (MvPolynomial.X z) • s z := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [M, targetConnectingMatrix, Matrix.map_apply, map_sum, map_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, s, connectingSlice, RingHom.comp_apply]
  have hslice (z : Z) : M.map (fun q => φ (MvPolynomial.pderiv z q)) = s z := by
    classical
    refine Matrix.ext fun i j ↦ ?_
    simp only [M, Matrix.map_apply, targetConnectingMatrix, map_sum, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, mul_zero, add_zero, s, connectingSlice, RingHom.comp_apply]
    rw [Finset.sum_eq_single z]
    · rw [MvPolynomial.pderiv_X_self, one_mul]
    · intro w _ hw
      rw [MvPolynomial.pderiv_X_of_ne hw, zero_mul, map_zero]
    · simp
  have huv0 : (M.map φ).mulVec (φ ∘ u) = 0 := by
    funext i
    change (M.map φ).mulVec (φ ∘ u) i = 0
    rw [← φ.map_mulVec, huv i, map_mul, hp0, zero_mul]
  refine ⟨φ ∘ u, D, hu, hD, ?_, fun z => ?_⟩
  · simpa only [hM, Matrix.sum_mulVec, Matrix.smul_mulVec] using huv0
  · simpa only [hslice z] using hder z

end Quiver.RepSpace
