/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FlatRestriction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Two independent sections on an extension family -/

public section

noncomputable section

namespace Quiver.RepSpace

open Matrix MvPolynomial

variable {Q : Type*} [Quiver Q] {a b : Q → ℕ} {k : Type*} [Field k]

private def rightInclusion (m n : ℕ) : (Fin n → k) →ₗ[k] (Fin (m + n) → k) :=
  Matrix.toLin' ((Matrix.fromRows (0 : Matrix (Fin m) (Fin n) k) 1).submatrix
    finSumFinEquiv.symm id)

private theorem rightInclusion_injective (m n : ℕ) :
    Function.Injective (rightInclusion (k := k) m n) := by
  have he (x : Fin n → k) (i : Fin n) :
      rightInclusion m n x (finSumFinEquiv (Sum.inr i)) = x i := by
    simpa only [rightInclusion, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromRows_apply_inr, id_eq]
      using congrFun (Matrix.one_mulVec x) i
  intro x y h
  funext i
  rw [← he x i, ← he y i, h]

private def splitPoint {S : Type*} [Zero S] (x : ChartDiagonalVar a b → S) : ChartVar a b → S :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i => x (.inl i))
    (Sum.elim (fun j => x (.inr j)) (fun _ => 0)))

private theorem splitPoint_has_right_subrep (x : ChartDiagonalVar a b → k) :
    HasSubrepOfDim ((arrowCoords _ _ k).symm (chartMap (splitPoint x))) b := by
  refine ⟨⟨fun i => LinearMap.range (rightInclusion (k := k) (a i) (b i)), ?_⟩, ?_⟩
  · intro i j h y hy
    rcases hy with ⟨_, ⟨z, rfl⟩, rfl⟩
    let p := chartPtEquiv (splitPoint x)
    refine ⟨Matrix.toLin' (p.B i j h) z, ?_⟩
    have hc : chartBlock p i j h = fromBlocks (p.A i j h) 0 0 (p.B i j h) := by
      have hC : p.C = 0 := rfl
      have hX : p.X = 0 := rfl
      simp [chartBlock, hC, hX]
    have he : (rightInclusion (a j) (b j)).comp (Matrix.toLin' (p.B i j h)) =
        (Matrix.toLin' ((chartBlock p i j h).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm)).comp (rightInclusion (a i) (b i)) := by
      rw [hc]
      simp only [rightInclusion, ← Matrix.toLin'_mul]
      congr 1
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_mul_fromRows]
      simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
      simpa only [Matrix.submatrix_id_id, Matrix.fromRows_mul, Matrix.zero_mul,
        Matrix.one_mul] using
        (Matrix.submatrix_mul (Matrix.fromRows (0 : Matrix (Fin (a j)) (Fin (b j)) k)
          (1 : Matrix (Fin (b j)) (Fin (b j)) k))
          (p.B i j h) finSumFinEquiv.symm id id Function.bijective_id).symm
    exact DFunLike.congr_fun he z
  · intro i
    change Module.finrank k (LinearMap.range (rightInclusion (k := k) (a i) (b i))) = b i
    rw [LinearMap.finrank_range_of_inj (rightInclusion_injective _ _)]
    simp

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] {θ : Q → ℤ}

/-- The quotient summand destabilizes the split representation. -/
theorem eval_zero_chartExtensionRestriction_of_weight_pos (hw : 0 < weight θ b)
    {f : MvPolynomial (RepVar (fun i => a i + b i)) k}
    (hf : f ∈ semiInvariants k (fun i => a i + b i) θ) :
    eval (fun _ => 0) (chartExtensionRestriction k a b f) = 0 := by
  let D := MvPolynomial (ChartDiagonalVar a b) k
  let F := ChartDiagonalField k a b
  let φ : MvPolynomial (ChartVar a b) k →+* D :=
    eval₂Hom C (splitPoint X)
  have he : (eval (fun _ => 0)).comp
      ((eval₂Hom C (Sum.elim (fun _ => 0) X)).comp (chartGenericMap (a := a) (b := b) k)) =
        (algebraMap D F).comp φ := by
    apply ringHom_ext
    · intro c
      simp [φ, chartGenericMap, chartCoefficientEquiv, D, F, ChartDiagonalField]
    · rintro (g | (l | (r | z))) <;>
        simp [φ, splitPoint, chartGenericMap, chartCoefficientEquiv, chartVariableEquiv,
          D, F, ChartDiagonalField]
  have hφ : φ (eval₂Hom C (chartPoly a b k) f) = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    have hx : (eval x).comp φ = eval (splitPoint x) := by
      apply ringHom_ext
      · simp [φ]
      · rintro (g | (l | (r | z))) <;> simp [φ, splitPoint]
    have hx' : (eval (splitPoint x)).comp (eval₂Hom C (chartPoly a b k)) =
        eval (chartMap (splitPoint x)) := by
      apply ringHom_ext
      · simp
      · simp [eval_chartPoly]
    rw [map_zero, ← RingHom.comp_apply, hx, ← RingHom.comp_apply, hx']
    let A := (arrowCoords _ _ k).symm (chartMap (splitPoint x))
    obtain ⟨J, hJ⟩ := splitPoint_has_right_subrep x
    have hdim : (fun i => Module.finrank k (J.carrier i)) = b := funext hJ
    have hz := eval_eq_zero_of_mem_semiInvariants_of_weight_pos hf A J (hdim.symm ▸ hw)
    simpa only [A, LinearEquiv.apply_symm_apply] using hz
  have hh := DFunLike.congr_fun he (eval₂Hom C (chartPoly a b k) f)
  rwa [RingHom.comp_apply (algebraMap D F), hφ, map_zero] at hh

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A full-rank specialization gives full row rank over the diagonal function field. -/
theorem chartDiagonal_surjective_of_genericExt_eq_zero [∀ i j : Q, Finite (i ⟶ j)]
    (hext : genericExt a b k = 0) :
    Function.Surjective (matrixDifferential a b (ChartDiagonalField k a b)
      ((chartDiagonalPoint k).map (algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _)).A
      ((chartDiagonalPoint k).map (algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _)).B) := by
  classical
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  obtain ⟨A, B, _, hE⟩ := exists_pair_finrank_homSpace_extSpace_eq a b k
  let p := chartDiagonalPoint (a := a) (b := b) k
  let D := MvPolynomial (ChartDiagonalVar a b) k
  let M := LinearMap.toMatrix' (matrixDifferential a b D p.A p.B)
  have hs : Function.Surjective (M.map (eval (coords A B))).mulVec := by
    dsimp only [M]
    rw [← matrixDifferential_matrix_map]
    have hA : (p.map (eval (coords A B))).A =
        fun i j h => LinearMap.toMatrix' (A i j h) := by
      funext i j h
      ext r s
      exact eval_X (f := coords A B) (Sum.inl ⟨⟨i, j, h⟩, r, s⟩)
    have hB : (p.map (eval (coords A B))).B =
        fun i j h => LinearMap.toMatrix' (B i j h) := by
      funext i j h
      ext r s
      exact eval_X (f := coords A B) (Sum.inr ⟨⟨i, j, h⟩, r, s⟩)
    rw [hA, hB]
    intro y
    obtain ⟨x, hx⟩ :=
      (matrixDifferential_surjective_iff_finrank_extSpace_eq_zero A B).mpr (hE.trans hext) y
    exact ⟨x, by rw [LinearMap.toMatrix'_mulVec, hx]⟩
  have hr := M.rank_map_eval_le_genericRank (coords A B)
  rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hs] at hr
  have hf : Function.Surjective (M.map (algebraMap D (ChartDiagonalField k a b))).mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (le_antisymm (Matrix.rank_le_card_height _) hr)
  dsimp only [M] at hf
  rw [← matrixDifferential_matrix_map] at hf
  intro y
  obtain ⟨x, hx⟩ := hf y
  rw [LinearMap.toMatrix'_mulVec] at hx
  exact ⟨x, hx⟩

/-- Two original sections restrict to an independent pair over the diagonal field.
The quotient weight is positive in the inverse-pullback convention. -/
theorem exists_independent_chartExtensionRestriction (hw : 0 < weight θ b)
    (hext : genericExt a b k = 0)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f) :
    ∃ f ∈ semiInvariants k (fun i => a i + b i) θ,
      ∃ g ∈ semiInvariants k (fun i => a i + b i) θ,
        LinearIndependent (ChartDiagonalField k a b)
          ![chartExtensionRestriction k a b f, chartExtensionRestriction k a b g] := by
  have hD := chartDiagonal_surjective_of_genericExt_eq_zero hext
  have pick (d : MvPolynomial (AIdx b a) (ChartDiagonalField k a b)) (hd : ¬ IsUnit d) :
      ∃ f ∈ semiInvariants k (fun i => a i + b i) θ,
        ¬ d ∣ chartExtensionRestriction k a b f := by
    by_contra! h
    exact hd (chartExtensionRestriction_common_divisor_isUnit θ hD hV hgcd d h)
  obtain ⟨f, hf, hf0⟩ := pick 0 not_isUnit_zero
  rw [zero_dvd_iff] at hf0
  have hnu : ¬ IsUnit (chartExtensionRestriction k a b f) := by
    intro hu
    have he := hu.map (eval (fun _ => 0))
    rw [eval_zero_chartExtensionRestriction_of_weight_pos hw hf] at he
    exact not_isUnit_zero he
  obtain ⟨g, hg, hng⟩ := pick _ hnu
  refine ⟨f, hf, g, hg, (LinearIndependent.pair_iff' hf0).mpr ?_⟩
  intro c hc
  apply hng
  rw [← hc, smul_eq_C_mul]
  exact dvd_mul_left _ _

omit [Infinite k] in
/-- For an interior extension type in a stable dimension, the strict weight
inequality follows from the generic subrepresentation criterion. -/
theorem exists_independent_chartExtensionRestriction_of_stable [IsAlgClosed k] [CharZero k]
    (ha : a ≠ 0) (hb : b ≠ 0) (hext : genericExt a b k = 0)
    {A : CoordRep k Q (fun i => a i + b i)} (hA : Reduction.IsDimensionStable θ A)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f) :
    ∃ f ∈ semiInvariants k (fun i => a i + b i) θ,
      ∃ g ∈ semiInvariants k (fun i => a i + b i) θ,
        LinearIndependent (ChartDiagonalField k a b)
          ![chartExtensionRestriction k a b f, chartExtensionRestriction k a b g] := by
  have hp : a ≠ (fun i => a i + b i) := by
    intro he
    apply hb
    funext i
    have hi := congrFun he i
    change b i = 0
    exact (Nat.left_eq_add.mp hi)
  have hs := (forall_hasSubrepOfDim_iff_genericExt_eq_zero (α := a) (β := b)).mpr hext A
  have hneg := hA.2.2 a ha hp hs
  have hz : weight θ a + weight θ b = 0 := by
    simpa only [weight, Nat.cast_add, mul_add, Finset.sum_add_distrib] using hA.2.1
  exact exists_independent_chartExtensionRestriction (by lia) hext hV hgcd

end Quiver.RepSpace
