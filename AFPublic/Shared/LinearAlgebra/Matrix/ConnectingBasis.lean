/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.ConstantBasisDeterminant
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! # The first coefficient in fixed coordinates on a split complex -/

public section

noncomputable section

namespace LinearMap

open Module Polynomial

variable {k V W ι κ : Type} [Field k]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem det_basis_equiv (b : Basis ι k V) (c : Basis ι k W)
    (f : V →ₗ[k] W) :
    (toMatrix b c f).det = ((b.equiv c (Equiv.refl ι)).symm.toLinearMap.comp f).det := by
  rw [← det_toMatrix b, toMatrix_comp b c b]
  have h : toMatrix c b (b.equiv c (Equiv.refl ι)).symm.toLinearMap = 1 := by
    ext i j
    simp [toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [h, Matrix.one_mul]

/-- A single field unit compares determinants for every map, allowing the two
coordinate systems to use different finite index types. -/
theorem exists_unit_det_toMatrix (b : Basis ι k V) (c : Basis ι k W)
    (b' : Basis κ k V) (c' : Basis κ k W) :
    ∃ u : kˣ, ∀ f : V →ₗ[k] W, (toMatrix b c f).det = u.val * (toMatrix b' c' f).det := by
  let e := b.equiv c (Equiv.refl ι)
  let e' := b'.equiv c' (Equiv.refl κ)
  refine ⟨LinearEquiv.det (e'.trans e.symm), fun f => ?_⟩
  rw [det_basis_equiv, det_basis_equiv, LinearEquiv.coe_det, ← det_comp]
  congr 1
  ext x
  change e.symm (f x) = e.symm (e' (e'.symm (f x)))
  rw [LinearEquiv.apply_symm_apply]

/-- Interpolation reduces a polynomial determinant line to its two field matrices. -/
theorem coeff_one_of_eval_det [Infinite k] (b : Basis ι k V) (c : Basis ι k W)
    (f g : V →ₗ[k] W) (p : k[X]) (u : k)
    (hp : ∀ t : k, p.eval t = u * (toMatrix b c (f + t • g)).det) :
    p.coeff 1 = u *
      ((toMatrix b c f).map C + (X : k[X]) • (toMatrix b c g).map C).det.coeff 1 := by
  let M := (toMatrix b c f).map C + (X : k[X]) • (toMatrix b c g).map C
  have he : p = C u * M.det := by
    refine Polynomial.funext fun t ↦ ?_
    rw [hp, eval_mul, eval_C]
    congr 1
    change _ = (evalRingHom t) M.det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, coe_evalRingHom, Matrix.map_apply, X_mul_C,
      eval_C, eval_mul, eval_X, add_right_inj, M]
    exact mul_comm _ _
  rw [he, coeff_C_mul]

variable {H E R S : Type} [AddCommGroup H] [Module k H] [AddCommGroup E] [Module k E]
variable [AddCommGroup R] [Module k R] [AddCommGroup S] [Module k S]
variable {n : ℕ}

private def kernelBasis (h : Basis (Fin n) k H) : Basis (Fin (n + 1)) k (H × k) :=
  (h.prod (Basis.singleton PUnit.{1} k)).reindex
    (((finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)).symm)

private theorem kernelBasis_zero (h : Basis (Fin n) k H) :
    kernelBasis h 0 = (0, 1) := by
  simp [kernelBasis, Basis.prod_apply]

private theorem kernelBasis_succ (h : Basis (Fin n) k H) (i : Fin n) :
    kernelBasis h i.succ = (h i, 0) := by
  simp [kernelBasis, Basis.prod_apply]

/-- In the split complex the distinguished column is the scalar summand.
The first regular summand maps identically, and the second projects identically.
Only the distinguished column of the deformation matters. -/
theorem exists_unit_coeff_one_split [Infinite k] [FiniteDimensional k R] [FiniteDimensional k S]
    (b : Basis ι k (((H × k) × R) × S)) (c : Basis ι k ((E × R) × S))
    (h : Basis (Fin n) k H) (e : Basis (Fin (n + 1)) k E) :
    ∃ u : kˣ, ∀ (f g : (((H × k) × R) × S) →ₗ[k] ((E × R) × S))
      (p : k[X]) (M : H →ₗ[k] E) (v : E),
      (∀ t : k, p.eval t = (toMatrix b c (f + t • g)).det) →
      f (((0, 1), 0), 0) = 0 →
      (∀ x, (f (((x, 0), 0), 0)).1.1 = M x) →
      (∀ x, (f (((x, 0), 0), 0)).2 = 0) →
      (∀ r, f ((0, r), 0) = ((0, r), 0)) →
      (∀ s, (f (0, s)).2 = s) →
      (g (((0, 1), 0), 0)).1.1 = v →
      (g (((0, 1), 0), 0)).2 = 0 →
      p.coeff 1 = u.val * ∑ i, e.repr v i * Matrix.signedMaximalMinor (toMatrix h e M) i := by
  classical
  let r := finBasis k R
  let s := finBasis k S
  let b' := ((kernelBasis h).prod r).prod s
  let c' := (e.prod r).prod s
  obtain ⟨u, hu⟩ := exists_unit_det_toMatrix b c b' c'
  refine ⟨u, fun f g p M v hp h0 hM hz hr hs hv hg ↦ ?_⟩
  rw [coeff_one_of_eval_det b' c' f g p u.val (fun t => (hp t).trans (hu _))]
  congr 1
  let A := (toMatrix b' c' f).map C + (X : k[X]) • (toMatrix b' c' g).map C
  let B : Matrix _ (Fin (n + 1)) k := fun i j =>
    r.repr (f ((kernelBasis h j, 0), 0)).1.2 i
  let L : Matrix (Fin (n + 1) ⊕ Fin (finrank k R)) (Fin (finrank k S)) k :=
    fun i j => (e.prod r).repr (f (0, s j)).1 i
  have ha : A.map constantCoeff = Matrix.connectingPivotMatrix (toMatrix h e M) 0 B L := by
    have he : A.map constantCoeff = toMatrix b' c' f := by ext; simp [A]
    rw [he]
    ext ((i | i) | i) ((j | j) | j)
    all_goals try cases j using Fin.cases
    all_goals simp only [Matrix.connectingPivotMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    all_goals simp [b', c', Matrix.borderColumn,
      toMatrix_apply, Basis.prod_apply, kernelBasis_zero, kernelBasis_succ, B, L,
      h0, hM, hz, hr, hs, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hb : ∀ i, B i 0 = 0 := by simp [B, kernelBasis_zero, h0]
  have hc : ∀ j, (A (.inr j) (.inl (.inl 0))).coeff 1 = 0 := by
    simp [A, b', c', toMatrix_apply, Basis.prod_apply, kernelBasis_zero, hg]
  rw [Matrix.coeff_one_det_connecting_pivots A _ _ _ ha hb hc]
  simp [A, b', c', toMatrix_apply, Basis.prod_apply, kernelBasis_zero, hv]

/-- Transport the two cochain spaces by independent fixed equivalences. -/
theorem toMatrix_conjugate_line (b : Basis ι k V) (c : Basis ι k W)
    (a : H ≃ₗ[k] V) (d : E ≃ₗ[k] W) (f g : V →ₗ[k] W) (t : k) :
    toMatrix (b.map a.symm) (c.map d.symm)
      (d.symm.toLinearMap.comp (f.comp a.toLinearMap) +
        t • d.symm.toLinearMap.comp (g.comp a.toLinearMap)) =
      toMatrix b c (f + t • g) := by
  ext i j
  simp [toMatrix_apply]

end LinearMap
