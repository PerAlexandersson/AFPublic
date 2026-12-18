/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.Generically

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Constructible
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianModPrime
import TauCeti.Topology.NoetherianSpace.Decomposition
import Mathlib.Algebra.CharZero.Infinite
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.DominantJacobian
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.Tactic

/-! # Critical values of polynomial maps -/

public section

namespace AlgebraicGeometry

open Set MvPolynomial

/-- Algebraic Sard in characteristic zero: the image of the whole critical locus of a
polynomial map is not dense in the affine Zariski topology. -/
theorem not_dense_image_criticalLocus_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) :
    ¬ @Dense (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
        {x | ¬ (TauCeti.jacobiMatrixAt P x).mulVec.Surjective}) := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let F : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
  let C : Set (σ → K) := {x | ¬ (TauCeti.jacobiMatrixAt P x).mulVec.Surjective}
  have hCclosed : IsClosed C :=
    (isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt P).isClosed_compl
  obtain ⟨S, hSf, _, hSi, hCS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hCclosed
  let _ : Finite S := hSf.to_subtype
  have hcomponent : ∀ T ∈ S, ¬ Dense (F '' T) := by
    intro T hTS hdense
    let I : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K T
    have : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (hSi T hTS)
    have hvan : MvPolynomial.vanishingIdeal K (F '' T) = ⊥ :=
      dense_affineZariski_iff_vanishingIdeal_eq_bot.1 hdense
    have hAlg : AlgebraicIndependent K (fun i ↦ Ideal.Quotient.mk I (P i)) := by
      rw [algebraicIndependent_iff]
      intro q hq
      have hqI : MvPolynomial.aeval P q ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.1
        change (Ideal.Quotient.mkₐ K I) (MvPolynomial.aeval P q) = 0
        rw [MvPolynomial.comp_aeval_apply P (Ideal.Quotient.mkₐ K I)]
        exact hq
      rw [← Ideal.mem_bot, ← hvan, MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [← MvPolynomial.comp_aeval_apply P (MvPolynomial.aeval x)]
      exact hqI x hx
    obtain ⟨cIdx, hcIdx⟩ :=
      MvPolynomial.exists_det_submatrix_jacobiMatrix_notMem_of_algebraicIndependent_mk I P hAlg
    apply hcIdx
    intro x hx
    have hxC : x ∈ C := by
      rw [hCS]
      exact Set.mem_sUnion.2 ⟨T, hTS, hx⟩
    have hdet : ((TauCeti.jacobiMatrixAt P x).submatrix id cIdx).det = 0 := by
      by_contra hne
      exact hxC ((mulVec_surjective_iff_exists_det_submatrix_ne_zero _).2 ⟨cIdx, hne⟩)
    have hmat : (TauCeti.jacobiMatrixAt P x).submatrix id cIdx =
        (MvPolynomial.aeval x).toRingHom.mapMatrix
          (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)) := by
      ext i j
      simp [TauCeti.jacobiMatrixAt_apply]
    rw [hmat, ← RingHom.map_det] at hdet
    exact hdet
  intro hdense
  have hcover : (Set.univ : Set (τ → K)) ⊆ ⋃ T : S, closure (F '' T.1) := by
    rw [← hdense.closure_eq]
    apply closure_minimal ?_ (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ C at hx
    obtain ⟨T, hTS, hxT⟩ := Set.mem_sUnion.1 (hCS ▸ hx)
    exact Set.mem_iUnion.2 ⟨⟨T, hTS⟩, subset_closure ⟨x, hxT, rfl⟩⟩
  obtain ⟨T, hT⟩ := isIrreducible_affineZariski_univ.exists_subset_of_subset_iUnion
    (fun _ ↦ isClosed_closure) hcover
  exact hcomponent T.1 T.2 (dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset hT))

/-- Algebraic Sard on a basic open: its critical values are not Zariski dense.
No nonvanishing hypothesis on `h` is needed. -/
theorem not_dense_image_setOf_not_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (h : MvPolynomial σ K) :
    ¬ @Dense (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x | MvPolynomial.aeval x h ≠ 0 ∧
        ¬ (TauCeti.jacobiMatrixAt P x).mulVec.Surjective}) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  intro hdense
  exact not_dense_image_criticalLocus_jacobiMatrixAt P
    (hdense.mono (Set.image_mono (s := {x | MvPolynomial.aeval x h ≠ 0 ∧
      ¬ (TauCeti.jacobiMatrixAt P x).mulVec.Surjective}) fun _ hx ↦ hx.2))

/-- A general target point has only regular preimages in the specified basic open. -/
theorem generically_forall_preimage_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (h : MvPolynomial σ K) :
    MvPolynomial.Generically K fun y : τ → K ↦ ∀ x, MvPolynomial.aeval x h ≠ 0 →
      (fun j ↦ MvPolynomial.aeval x (P j)) = y →
      (TauCeti.jacobiMatrixAt P x).mulVec.Surjective := by
  classical
  have hvan : MvPolynomial.vanishingIdeal K
      ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x | MvPolynomial.aeval x h ≠ 0 ∧
        ¬ (TauCeti.jacobiMatrixAt P x).mulVec.Surjective}) ≠ ⊥ := by
    intro hbot
    exact not_dense_image_setOf_not_surjective_jacobiMatrixAt P h
      (dense_affineZariski_of_vanishingIdeal_eq_bot hbot)
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hvan
  refine ⟨q, hq0, fun y hy x hx hxy ↦ ?_⟩
  by_contra hcrit
  have heq := hq y ⟨x, ⟨hx, hcrit⟩, hxy⟩
  exact hy (by simpa only [MvPolynomial.aeval_eq_eval] using heq)

end AlgebraicGeometry
