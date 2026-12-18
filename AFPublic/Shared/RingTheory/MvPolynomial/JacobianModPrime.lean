/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Choose
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! # The Jacobian criterion modulo a prime ideal -/

public section

open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

private theorem exists_derivation_extension_of_formallyEtale
    {K A L : Type*} [CommRing K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [Algebra.FormallyEtale A L] (d : Derivation K A L) :
    ∃ D : Derivation K L L, ∀ a, D (algebraMap A L a) = d a := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A L
  let f : KaehlerDifferential K L →ₗ[L] L :=
    (d.liftKaehlerDifferential.liftBaseChange L).comp e.symm.toLinearMap
  refine ⟨f.compDer (KaehlerDifferential.D K L), fun a ↦ ?_⟩
  change f (KaehlerDifferential.D K L (algebraMap A L a)) = d a
  dsimp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

open Classical in
/-- An independent family in characteristic zero admits coordinate derivations.
The finite generation and finite indexing hypotheses are unnecessary. -/
theorem exists_derivation_apply_eq_single {K L ι : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] {y : ι → L} (hy : AlgebraicIndependent K y) (j : ι) :
    ∃ D : Derivation K L L, ∀ i, D (y i) = if i = j then 1 else 0 := by
  classical
  obtain ⟨s, hys, hs⟩ := exists_isTranscendenceBasis_superset hy.coe_range
  let b : s → L := Subtype.val
  let A := Algebra.adjoin K (Set.range b)
  let F := IntermediateField.adjoin K (Set.range b)
  let e : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let a : ι → s := fun i ↦ ⟨y i, hys (Set.mem_range_self i)⟩
  let dA : Derivation K A A :=
    Derivation.liftOfRightInverse (f := e.toAlgHom) e.apply_symm_apply
      (d := MvPolynomial.pderiv (a j)) (fun p hp ↦ by
        have hp0 : p = 0 := e.injective (by simpa using hp)
        simp [hp0])
  let d : Derivation K A L := (Algebra.linearMap A L).compDer dA
  have : Algebra.IsAlgebraic F L := hs.isAlgebraic_field
  have : Algebra.FormallyEtale A F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  have : Algebra.FormallyEtale A L := Algebra.FormallyEtale.comp A F L
  obtain ⟨D, hD⟩ := exists_derivation_extension_of_formallyEtale d
  refine ⟨D, fun i ↦ ?_⟩
  have he (i : ι) : algebraMap A L (e (MvPolynomial.X (a i))) = y i := by
    change algebraMap (Algebra.adjoin K (Set.range b)) L
      (hs.1.aevalEquiv (MvPolynomial.X (a i))) = y i
    rw [hs.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  rw [← he i, hD]
  change algebraMap A L (dA (e (MvPolynomial.X (a i)))) = _
  change algebraMap A L (e (MvPolynomial.pderiv (a j)
    (e.symm (e (MvPolynomial.X (a i)))))) = _
  rw [e.symm_apply_apply, MvPolynomial.pderiv_X]
  have ha : a i = a j ↔ i = j :=
    ⟨fun h ↦ hy.injective (congrArg Subtype.val h), fun h ↦ h ▸ rfl⟩
  simp [Pi.single_apply, ha, e]

private theorem derivation_aeval_eq_sum
    {K L σ : Type*} [Field K] [Field L] [Algebra K L] [Fintype σ]
    (D : Derivation K L L) (x : σ → L) (p : MvPolynomial σ K) :
    D (MvPolynomial.aeval x p) =
      ∑ s, MvPolynomial.aeval x (MvPolynomial.pderiv s p) * D (x s) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm, mul_left_comm, Pi.single_apply, apply_ite, add_comm]

private theorem exists_det_submatrix_ne_zero_of_rank_eq
    {L σ τ : Type*} [Field L] [Fintype σ] [Fintype τ] [DecidableEq τ]
    (J : Matrix τ σ L) (hJ : J.rank = Fintype.card τ) :
    ∃ c : τ ↪ σ, (J.submatrix id c).det ≠ 0 := by
  apply Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.rank_eq_finrank_span_row, hJ]

/-- In characteristic zero, algebraic independence modulo a prime ideal implies
that some maximal minor of the formal Jacobian lies outside that ideal. -/
theorem MvPolynomial.exists_det_submatrix_jacobiMatrix_notMem_of_algebraicIndependent_mk
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Fintype τ] [DecidableEq τ]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (P : τ → MvPolynomial σ K)
    (hP : AlgebraicIndependent K fun i ↦ Ideal.Quotient.mk I (P i)) :
    ∃ cIdx : τ ↪ σ,
      (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det ∉ I := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let R := MvPolynomial σ K ⧸ I
  let L := FractionRing R
  let φ : MvPolynomial σ K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K R L).comp (Ideal.Quotient.mkₐ K I)
  let x : σ → L := fun s ↦ φ (MvPolynomial.X s)
  have hφ : MvPolynomial.aeval x = φ := by
    ext s
    simp [x]
  have hP' : AlgebraicIndependent K (fun i ↦ φ (P i)) :=
    hP.map' (f := IsScalarTower.toAlgHom K R L) (IsFractionRing.injective R L)
  choose D hD using fun j : τ ↦ exists_derivation_apply_eq_single hP' j
  let J : Matrix τ σ L := fun i s ↦ φ (MvPolynomial.pderiv s (P i))
  let B : Matrix σ τ L := fun s j ↦ D j (x s)
  have hJB : J * B = 1 := by
    ext i j
    have hd := derivation_aeval_eq_sum (D j) x (P i)
    rw [hφ] at hd
    change (∑ s, φ (MvPolynomial.pderiv s (P i)) * D j (x s)) = _
    rw [← hd, hD]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hJ : J.rank = Fintype.card τ := by
    apply le_antisymm (Matrix.rank_le_card_height J)
    have hrank := Matrix.rank_mul_le_left J B
    rwa [hJB, Matrix.rank_one] at hrank
  obtain ⟨c, hc⟩ := exists_det_submatrix_ne_zero_of_rank_eq J hJ
  refine ⟨c, fun hmem ↦ hc ?_⟩
  have hzero : φ (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (c j) (P i)).det = 0 := by
    change algebraMap R L (Ideal.Quotient.mk I _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
  rw [← hzero]
  change (J.submatrix id c).det = φ.toRingHom _
  rw [φ.toRingHom.map_det]
  rfl
