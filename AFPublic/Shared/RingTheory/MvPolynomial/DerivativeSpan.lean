/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.DominantJacobian
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic

/-! # Directional derivative image of a separated polynomial -/

public section

noncomputable section

namespace MvPolynomial

open Matrix

variable {k F σ τ ρ ι : Type*} [Field k] [Field F] [Algebra k F]

/-- The first block varies along `v + T w`, and the second stays fixed. -/
@[expose] def evalLeftLine (v w : σ → F) (ψ : MvPolynomial τ k →+* MvPolynomial ρ F) :
    MvPolynomial (σ ⊕ τ) k →+* Polynomial (MvPolynomial ρ F) :=
  eval₂Hom (Polynomial.C.comp (C.comp (algebraMap k F)))
    (Sum.elim (fun i => Polynomial.C (C (v i)) + Polynomial.X * Polynomial.C (C (w i)))
      (fun j => Polynomial.C (ψ (X j))))

private theorem evalLeftLine_left (v w : σ → F)
    (ψ : MvPolynomial τ k →+* MvPolynomial ρ F) (p : MvPolynomial σ k) :
    evalLeftLine v w ψ (rename Sum.inl p) =
      Polynomial.map C (aeval (fun i => Polynomial.C (v i) + Polynomial.X * Polynomial.C (w i))
        (MvPolynomial.map (algebraMap k F) p)) := by
  let l := fun i => Polynomial.C (v i) + Polynomial.X * Polynomial.C (w i)
  have he : (evalLeftLine v w ψ).comp (rename Sum.inl).toRingHom =
      (Polynomial.mapRingHom C).comp
        ((aeval l).toRingHom.comp (MvPolynomial.map (algebraMap k F))) := by
    apply ringHom_ext <;> simp [evalLeftLine, l]
  exact DFunLike.congr_fun he p

private theorem evalLeftLine_right (v w : σ → F)
    (ψ : MvPolynomial τ k →+* MvPolynomial ρ F)
    (hψ : ∀ t : k, ψ (C t) = C (algebraMap k F t)) (p : MvPolynomial τ k) :
    evalLeftLine v w ψ (rename Sum.inr p) = Polynomial.C (ψ p) := by
  have he : (evalLeftLine v w ψ).comp (rename Sum.inr).toRingHom = Polynomial.C.comp ψ := by
    apply ringHom_ext
    · simp [evalLeftLine, hψ]
    · simp [evalLeftLine]
  exact DFunLike.congr_fun he p

variable [Fintype σ] [Fintype ι]

/-- A nonzero formal minor survives at any algebraically independent
point, including a subfamily of the diagonal arrow variables. -/
theorem jacobiMatrixAt_surjective_of_injective_aeval [DecidableEq ι]
    (f : ι → MvPolynomial σ k) (v : σ → F)
    (hv : Function.Injective (aeval (R := k) v))
    (hm : ∃ e : ι ↪ σ, (Matrix.of fun i j : ι => pderiv (e j) (f i)).det ≠ 0) :
    Function.Surjective
      (TauCeti.jacobiMatrixAt (fun i => MvPolynomial.map (algebraMap k F) (f i)) v).mulVec := by
  obtain ⟨e, he⟩ := hm
  refine (AlgebraicGeometry.mulVec_surjective_iff_exists_det_submatrix_ne_zero _).mpr ⟨e, ?_⟩
  let M := Matrix.of fun i j : ι => pderiv (e j) (f i)
  have h : (TauCeti.jacobiMatrixAt (fun i => MvPolynomial.map (algebraMap k F) (f i)) v
      ).submatrix id e = (aeval v).toRingHom.mapMatrix M := by
    ext i j
    simp only [TauCeti.jacobiMatrixAt_apply, Matrix.submatrix_apply, id_eq, pderiv_map,
      eval_map, M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rfl
  rw [h, ← RingHom.map_det]
  exact (map_ne_zero_iff (aeval v) hv).mpr he

/-- The first coefficient in each direction contracts the Jacobian with
that direction, then combines the restricted second family. -/
theorem coeff_one_evalLeftLine (P : MvPolynomial (σ ⊕ τ) k)
    (f : ι → MvPolynomial σ k) (g : ι → MvPolynomial τ k)
    (h : P = ∑ i, rename Sum.inl (f i) * rename Sum.inr (g i))
    (v w : σ → F) (ψ : MvPolynomial τ k →+* MvPolynomial ρ F)
    (hψ : ∀ t : k, ψ (C t) = C (algebraMap k F t)) :
    (evalLeftLine v w ψ P).coeff 1 = Fintype.linearCombination F (fun i => ψ (g i))
      ((TauCeti.jacobiMatrixAt (fun i => MvPolynomial.map (algebraMap k F) (f i)) v).mulVec w) := by
  rw [h, map_sum, Polynomial.finsetSum_coeff, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, evalLeftLine_left, evalLeftLine_right v w ψ hψ, Polynomial.coeff_mul_C,
    Polynomial.coeff_map, TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one, smul_eq_C_mul]

omit [Fintype σ] in
/-- The complete restricted span is the image of the directional derivative. -/
theorem range_coeff_one_evalLeftLine [Finite σ] [DecidableEq ι] (P : MvPolynomial (σ ⊕ τ) k)
    (f : ι → MvPolynomial σ k) (g : ι → MvPolynomial τ k)
    (h : P = ∑ i, rename Sum.inl (f i) * rename Sum.inr (g i))
    (v : σ → F) (hv : Function.Injective (aeval (R := k) v))
    (hm : ∃ e : ι ↪ σ, (Matrix.of fun i j : ι => pderiv (e j) (f i)).det ≠ 0)
    (ψ : MvPolynomial τ k →+* MvPolynomial ρ F)
    (hψ : ∀ t : k, ψ (C t) = C (algebraMap k F t)) :
    Set.range (fun w => (evalLeftLine v w ψ P).coeff 1) =
      (LinearMap.range (Fintype.linearCombination F (fun i => ψ (g i))) :
        Set (MvPolynomial ρ F)) := by
  let _ := Fintype.ofFinite σ
  have hs := jacobiMatrixAt_surjective_of_injective_aeval f v hv hm
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (coeff_one_evalLeftLine P f g h v w ψ hψ).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ := hs u
    exact ⟨w, coeff_one_evalLeftLine P f g h v w ψ hψ⟩

end MvPolynomial
