/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeSimplicity
import all AFPublic.StretchedLRFiniteness.Skeleton.MixedPrimeSimplicity
import all AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import AFPublic.Shared.LinearAlgebra.Matrix.DetDerivative
import AFPublic.Shared.LinearAlgebra.Matrix.KernelRankTransfer
import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
import Mathlib.Tactic

/-! # Vertex ranks at the generic point of the determinant divisor -/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial AlgebraicGeometry Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}
variable {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]

theorem generic_adjugate {I σ : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I (MvPolynomial σ ℂ)) (h : Irreducible M.det)
    (x : σ → K) (hx : ∀ g, aeval x g = 0 ↔ M.det ∣ g) :
    ∃ i j, aeval x (M.adjugate i j) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_irreducible h
  by_contra! hz
  apply not_dvd_pderiv_of_ne_zero i hi
  apply (hx _).mp
  simp [Matrix.pderiv_det, hz]

variable (τ : AIdx s t ≃ VIdx s t) in
private theorem indexed_kernel (x : RepVar s ⊕ RepVar t → K) (v : VIdx s t → K)
    (hv : (evalMatrix (homDifferentialPoly s t K) x).mulVec v = 0) :
    (((homDifferentialPoly s t ℂ).submatrix id τ).map (aeval x)).mulVec (v ∘ τ) = 0 := by
  classical
  have he : (homDifferentialPoly s t ℂ).map (aeval x) =
      evalMatrix (homDifferentialPoly s t K) x := by
    ext i j
    let P := diffMatrixPoly s t i j
    change aeval x (MvPolynomial.map (Int.castRingHom ℂ) P) =
      eval x (MvPolynomial.map (Int.castRingHom K) P)
    rw [eval_map]
    change eval₂Hom (algebraMap ℂ K) x (MvPolynomial.map (Int.castRingHom ℂ) P) = _
    rw [eval₂Hom_map_hom, show (algebraMap ℂ K).comp (Int.castRingHom ℂ) =
      Int.castRingHom K from Subsingleton.elim _ _]
    rfl
  rw [← Matrix.submatrix_map, he]
  ext i
  exact (Equiv.sum_comp τ (fun j ↦ evalMatrix (homDifferentialPoly s t K) x i j * v j)).trans
    (congrFun hv i)

/-- Any two nonzero Hom vectors at generic points of the same irreducible
determinant divisor have identical ranks at every vertex. -/
theorem transfer_hom_rank (τ : AIdx s t ≃ VIdx s t) (hf : Irreducible (determinantPolynomial τ))
    {x : RepVar s ⊕ RepVar t → K} {y : RepVar s ⊕ RepVar t → L}
    (hx : ∀ g, aeval x g = 0 ↔ determinantPolynomial τ ∣ g)
    (hy : ∀ g, aeval y g = 0 ↔ determinantPolynomial τ ∣ g)
    {v : VIdx s t → K} {w : VIdx s t → L} (hv : v ≠ 0) (hw : w ≠ 0)
    (hk : (evalMatrix (homDifferentialPoly s t K) x).mulVec v = 0)
    (hl : (evalMatrix (homDifferentialPoly s t L) y).mulVec w = 0) (i : Q.Vertex) :
    (Matrix.of fun r c ↦ v ⟨i, r, c⟩).rank = (Matrix.of fun r c ↦ w ⟨i, r, c⟩).rank := by
  classical
  let M := (homDifferentialPoly s t ℂ).submatrix id τ
  have he : determinantPolynomial τ = M.det := determinantPolynomial_eq_det_homDifferentialPoly τ
  rw [he] at hf hx hy
  have hv' : v ∘ τ ≠ 0 := fun h ↦ hv (funext fun j ↦ by
    simpa using congrFun h (τ.symm j))
  have hw' : w ∘ τ ≠ 0 := fun h ↦ hw (funext fun j ↦ by
    simpa using congrFun h (τ.symm j))
  have h := Matrix.kernel_rank_transfer M (aeval x).toRingHom (aeval y).toRingHom
    (fun g ↦ (hx g).trans (hy g).symm) ((hx _).mpr dvd_rfl) (generic_adjugate M hf x hx)
    hv' hw' (indexed_kernel τ x v hk) (indexed_kernel τ y w hl)
    (fun r c ↦ τ.symm ⟨i, r, c⟩)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

end StretchedLRFiniteness.Skeleton
