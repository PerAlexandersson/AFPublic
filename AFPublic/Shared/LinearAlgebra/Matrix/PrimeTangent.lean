/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tangent annihilators of a specialized polynomial matrix

A vector in the kernel after specialization, whose image before specialization is a
multiple of a vanishing polynomial, gives a common left annihilator of the specialized
matrix and the corresponding first-derivative vectors.
-/

public section

namespace Matrix

open MvPolynomial

variable {k L σ : Type*} [Field k] [Field L] {n : ℕ}

/-- A nonzero specialized kernel vector produces a nonzero common left annihilator
of the specialized image and the images of that vector under all partial derivatives. -/
theorem exists_tangent_annihilator
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k))
    (φ : MvPolynomial σ k →+* L) {p : MvPolynomial σ k} (hp : φ p = 0)
    (x : Fin n → MvPolynomial σ k) (y : Fin (n + 1) → MvPolynomial σ k)
    (hx : (φ ∘ x) ≠ 0) (he : ∀ i, M.mulVec x i = p * y i) :
    ∃ D : (Fin (n + 1) → L) →ₗ[L] L, D ≠ 0 ∧
      (∀ v, D ((M.map φ).mulVec v) = 0) ∧
      ∀ z : σ, D ((M.map (fun q => φ (pderiv z q))).mulVec (φ ∘ x)) = 0 := by
  let A := (M.map φ).mulVecLin
  have hx0 : A (φ ∘ x) = 0 := by
    funext i
    change (M.map φ).mulVec (φ ∘ x) i = 0
    rw [← φ.map_mulVec, he i, map_mul, hp, zero_mul]
  let Y := LinearMap.toSpanSingleton L (Fin (n + 1) → L) (φ ∘ y)
  let B := A.coprod Y
  have hdim : Module.finrank L ((Fin n → L) × L) = Module.finrank L (Fin (n + 1) → L) := by
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]
  have hB : LinearMap.range B < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) hdim).mpr
      (LinearMap.range_eq_top.mp htop)
    have hBzero : B (φ ∘ x, 0) = B 0 := by
      simp [B, hx0]
    exact hx (congrArg Prod.fst (hinj hBzero))
  obtain ⟨D, hD, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hB inferInstance
  have hann (u : (Fin n → L) × L) : D (B u) = 0 := by
    have hm : D (B u) ∈ (LinearMap.range B).map D :=
      Submodule.mem_map_of_mem ⟨u, rfl⟩
    rw [hmap, Submodule.mem_bot] at hm
    exact hm
  have hA (v : Fin n → L) : D ((M.map φ).mulVec v) = 0 := by
    simpa only [B, LinearMap.coprod_apply, map_zero, add_zero, A, mulVecLin_apply]
      using hann (v, 0)
  have hY : D (φ ∘ y) = 0 := by
    simpa only [B, LinearMap.coprod_apply, map_zero, zero_add, Y,
      LinearMap.toSpanSingleton_apply_one] using hann (0, 1)
  refine ⟨D, hD, hA, fun z => ?_⟩
  let v : Fin n → L := fun j => φ (pderiv z (x j))
  have hd :
      (M.map (fun q => φ (pderiv z q))).mulVec (φ ∘ x) + (M.map φ).mulVec v =
        φ (pderiv z p) • (φ ∘ y) := by
    funext i
    have hi := congrArg (fun q => φ (pderiv z q)) (he i)
    simp only [mulVec, dotProduct, map_sum, pderiv_mul, map_add, map_mul, hp,
      zero_mul, add_zero, Finset.sum_add_distrib] at hi
    simpa only [mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, v] using hi
  have h := congrArg (fun w => D w) hd
  simpa only [map_add, map_smul, hA, hY, add_zero, smul_zero] using h

end Matrix
