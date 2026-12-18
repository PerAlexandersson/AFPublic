/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # Irreducibility of the generic determinant

Ported from PaperLib `RingTheory/MvPolynomial/GenericDeterminant/Basic.lean`,
commit `73c76b4ba5589d4214cc55baeacc7d3984d29c86` (Apache-2.0).
We retain the induction by expansion along the first row.
-/

public section

namespace MvPolynomial

theorem irreducible_C_of_isDomain {A α : Type*} [CommRing A] [IsDomain A] {g : A}
    (hg : Irreducible g) : Irreducible (MvPolynomial.C g : MvPolynomial α A) := by
  refine ⟨fun hu ↦ hg.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · simpa using hu.map MvPolynomial.constantCoeff
  · obtain ⟨a', _, rfl⟩ := (MvPolynomial.dvd_C_iff_exists hg.ne_zero).mp ⟨b, hab⟩
    obtain ⟨b', _, rfl⟩ := (MvPolynomial.dvd_C_iff_exists hg.ne_zero).mp
      ⟨MvPolynomial.C a', hab.trans (mul_comm _ _)⟩
    have hgab : g = a' * b' := MvPolynomial.C_injective α A (by simpa only [map_mul] using hab)
    exact (hg.isUnit_or_isUnit hgab).imp (fun h ↦ h.map MvPolynomial.C)
      (fun h ↦ h.map MvPolynomial.C)

/-- Over any integral domain `R`, an injective renaming `f : τ → κ` preserves irreducibility
of multivariate polynomials in `MvPolynomial τ R`. -/
theorem irreducible_rename_of_injective {R τ κ : Type*} [CommRing R]
    [IsDomain R] (f : τ → κ) (hf : Function.Injective f) {P : MvPolynomial τ R}
    (hP : Irreducible P) : Irreducible (MvPolynomial.rename f P) := by
  classical
  let eκ : κ ≃ {x : κ // x ∉ Set.range f} ⊕ τ :=
    { toFun := fun x ↦
        if hx : x ∈ Set.range f then Sum.inr ((Equiv.ofInjective f hf).symm ⟨x, hx⟩)
        else Sum.inl ⟨x, hx⟩
      invFun := Sum.elim Subtype.val f
      left_inv := fun x ↦ by
        by_cases hx : x ∈ Set.range f
        · simp [hx, Equiv.apply_ofInjective_symm]
        · simp [hx]
      right_inv := by
        rintro (⟨x, hx⟩ | y)
        · simp [hx]
        · simp }
  let Φ : MvPolynomial κ R ≃ₐ[R] MvPolynomial {x : κ // x ∉ Set.range f} (MvPolynomial τ R) :=
    (MvPolynomial.renameEquiv R eκ).trans (MvPolynomial.sumAlgEquiv R _ τ)
  have hcomp : Φ.toAlgHom.comp (MvPolynomial.rename f) =
      IsScalarTower.toAlgHom R (MvPolynomial τ R)
        (MvPolynomial {x : κ // x ∉ Set.range f} (MvPolynomial τ R)) :=
    MvPolynomial.algHom_ext fun y ↦ by simp [Φ, eκ]
  have hmap : Φ (MvPolynomial.rename f P) = MvPolynomial.C P := AlgHom.congr_fun hcomp P
  have hirr : Irreducible (MvPolynomial.C P :
      MvPolynomial {x : κ // x ∉ Set.range f} (MvPolynomial τ R)) :=
    irreducible_C_of_isDomain hP
  rw [← hmap] at hirr
  exact (MulEquiv.irreducible_iff Φ.toMulEquiv).mp hirr

end MvPolynomial

namespace Matrix

open _root_.Matrix

private lemma submatrix_succ_mvPolynomialX {m : ℕ} (R : Type*) [CommRing R]
    (col : Fin (m + 1) → Fin (m + 2)) :
    ((mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) R).submatrix Fin.succ col).det =
      MvPolynomial.rename (Prod.map Fin.succ col)
        (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).det := by
  have hmat : (mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) R).submatrix Fin.succ col =
      (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).map
        (MvPolynomial.rename (Prod.map Fin.succ col)) := by
    ext i j
    simp [mvPolynomialX_apply]
  rw [hmat]
  exact ((MvPolynomial.rename (Prod.map Fin.succ col)).map_det _).symm

/-- Over any integral domain `R`, the generic `n × n` determinant
`(mvPolynomialX (Fin n) (Fin n) R).det` is irreducible for every positive `n`. -/
theorem irreducible_det_mvPolynomialX_fin {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (hn : 0 < n) : Irreducible (mvPolynomialX (Fin n) (Fin n) R).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero =>
    rw [_root_.Matrix.det_unique]
    simpa [mvPolynomialX_apply] using
      (MvPolynomial.prime_X (R := R) (i := ((0 : Fin 1), (0 : Fin 1)))).irreducible
  | succ m ih =>
    let A := mvPolynomialX (Fin (m + 2)) (Fin (m + 2)) R
    let ι : Fin (m + 1) × Fin (m + 1) → Fin (m + 2) × Fin (m + 2) :=
      Prod.map Fin.succ Fin.succ
    let m₀ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R :=
      MvPolynomial.rename ι (mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) R).det
    let r₀ : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R :=
      ∑ j : Fin (m + 1), (-1) ^ (j.succ : ℕ) * MvPolynomial.X (0, j.succ) *
        (A.submatrix Fin.succ j.succ.succAbove).det
    have hdet : A.det = m₀ * MvPolynomial.X (0, 0) + r₀ := by
      rw [_root_.Matrix.det_succ_row_zero A, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, A, mvPolynomialX_apply]
      rw [submatrix_succ_mvPolynomialX R Fin.succ, mul_comm (MvPolynomial.X (0, 0))]
    have hι : Function.Injective ι :=
      Function.Injective.prodMap (Fin.succ_injective (m + 1)) (Fin.succ_injective (m + 1))
    have hm₀ : Irreducible m₀ := MvPolynomial.irreducible_rename_of_injective ι hι ih
    have h00_m₀ : ((0 : Fin (m + 2)), (0 : Fin (m + 2))) ∉ m₀.vars := by
      intro hmem
      obtain ⟨p, _, hp⟩ := MvPolynomial.mem_vars_rename ι _ hmem
      exact Fin.succ_ne_zero p.1 (congr_arg Prod.fst hp)
    have h00_r₀ : ((0 : Fin (m + 2)), (0 : Fin (m + 2))) ∉ r₀.vars := by
      classical
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hmem)
      have hterm : ((0 : Fin (m + 2)), (0 : Fin (m + 2))) ∈
          ((-1 : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R) ^ (j.succ : ℕ) *
            MvPolynomial.X (0, j.succ)).vars ∪
            (A.submatrix Fin.succ j.succ.succAbove).det.vars :=
        MvPolynomial.vars_mul _ _ hj
      rcases Finset.mem_union.mp hterm with hleft | hright
      · have hleft' := MvPolynomial.vars_mul _ _ hleft
        rcases Finset.mem_union.mp hleft' with hsgn | hX
        · have hC : ((-1 : MvPolynomial (Fin (m + 2) × Fin (m + 2)) R) ^ (j.succ : ℕ)) =
              MvPolynomial.C ((-1 : R) ^ (j.succ : ℕ)) := by
            rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, ← map_pow MvPolynomial.C]
          rw [hC, MvPolynomial.vars_C] at hsgn
          exact Finset.notMem_empty _ hsgn
        · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX
          exact Fin.succ_ne_zero j (congr_arg Prod.snd hX).symm
      · rw [submatrix_succ_mvPolynomialX R j.succ.succAbove] at hright
        obtain ⟨p, _, hp⟩ := MvPolynomial.mem_vars_rename _ _ hright
        exact Fin.succ_ne_zero p.1 (congr_arg Prod.fst hp)
    have hnot_dvd : ¬ m₀ ∣ r₀ := by
      rintro ⟨q, hq⟩
      have hfac : A.det = m₀ * (MvPolynomial.X (0, 0) + q) := by
        rw [hdet, hq, mul_add]
      let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
      let P : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) R := σ.permMatrix R
      let s : Fin (m + 2) × Fin (m + 2) → R := fun p ↦ P p.1 p.2
      have h0ne1 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
      have heval_det : MvPolynomial.eval s A.det = -1 := by
        rw [eval_det_mvPolynomialX]
        change P.det = -1
        rw [_root_.Matrix.det_permutation, Equiv.Perm.sign_swap h0ne1]
        simp
      have heval_m₀ : MvPolynomial.eval s m₀ = 0 := by
        dsimp only [m₀]
        rw [← submatrix_succ_mvPolynomialX R Fin.succ, (MvPolynomial.eval s).map_det]
        have hmapP : (A.submatrix Fin.succ Fin.succ).map (MvPolynomial.eval s) =
            P.submatrix Fin.succ Fin.succ := by
          ext i j
          simp [A, s]
        change ((A.submatrix Fin.succ Fin.succ).map (MvPolynomial.eval s)).det = 0
        rw [hmapP]
        refine _root_.Matrix.det_eq_zero_of_row_eq_zero 0 fun k ↦ ?_
        change P (0 : Fin (m + 1)).succ k.succ = 0
        rw [Fin.succ_zero_eq_one]
        simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        have hswap : σ 1 = 0 := Equiv.swap_apply_right 0 1
        rw [hswap]
        exact ite_eq_right (Fin.succ_ne_zero k).symm
      have heq := congr_arg (MvPolynomial.eval s) hfac
      rw [heval_det, map_mul, heval_m₀, zero_mul] at heq
      exact neg_ne_zero.mpr (one_ne_zero' R) heq
    rw [hdet]
    exact MvPolynomial.irreducible_mul_X_add m₀ r₀ (0, 0) hm₀.ne_zero h00_m₀ h00_r₀
      (hm₀.isRelPrime_iff_not_dvd.mpr hnot_dvd)

/-- Over any integral domain `R` and nonempty finite index type `m`, the generic determinant
`(mvPolynomialX m m R).det` is irreducible. -/
theorem irreducible_det_mvPolynomialX {m R : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [CommRing R] [IsDomain R] : Irreducible (mvPolynomialX m m R).det := by
  let n := Fintype.card m
  have hn : 0 < n := Fintype.card_pos
  let e : m ≃ Fin n := Fintype.equivFin m
  let Φ := MvPolynomial.renameEquiv R (Equiv.prodCongr e e)
  have hmap : Φ (mvPolynomialX m m R).det = (mvPolynomialX (Fin n) (Fin n) R).det := by
    rw [AlgEquiv.map_det]
    have hmat : (mvPolynomialX m m R).map Φ = (mvPolynomialX (Fin n) (Fin n) R).submatrix e e := by
      ext i j
      simp [Φ, mvPolynomialX_apply]
    change (Φ.toAlgHom.toRingHom.mapMatrix (mvPolynomialX m m R)).det = _
    rw [show Φ.toAlgHom.toRingHom.mapMatrix (mvPolynomialX m m R) = _ from hmat,
      _root_.Matrix.det_submatrix_equiv_self e]
  rw [← (MulEquiv.irreducible_iff Φ.toMulEquiv)]
  change Irreducible (Φ (mvPolynomialX m m R).det)
  rw [hmap]
  exact irreducible_det_mvPolynomialX_fin hn

end Matrix

namespace MvPolynomial

/-- The generic determinant in coordinate form, for a positive matrix size. -/
theorem irreducible_det_X {k : Type*} [Field k] (n : ℕ) [NeZero n] :
    Irreducible (Matrix.det (Matrix.of fun i j : Fin n ↦
      (X (i, j) : MvPolynomial (Fin n × Fin n) k))) :=
  Matrix.irreducible_det_mvPolynomialX_fin (NeZero.pos n)

end MvPolynomial
