/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FlatChart
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GenericDiagonalChart
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
public import AFPublic.Shared.RingTheory.MvPolynomial.FlatCoprimeSections
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Gcd one on the generic triangular extension family -/

public section

noncomputable section

namespace Quiver.RepSpace

open Matrix MvPolynomial

variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ} {k : Type*} [Field k]

private def graphShear (p : ChartPt a b k) (i : Q) :
    Matrix (Fin (a i) ⊕ Fin (b i)) (Fin (a i) ⊕ Fin (b i)) k :=
  fromBlocks 1 0 (p.C i) 1

private def inverseGraphGauge (p : ChartPt a b k) (i : Q) :
    Matrix.GeneralLinearGroup (Fin (a i + b i)) k where
  val := (graphShear {p with C := -p.C} i).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  inv := (graphShear p i).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  val_inv := by
    rw [Matrix.submatrix_mul_equiv]
    simp [graphShear, Matrix.fromBlocks_multiply, Matrix.submatrix_one_equiv]
  inv_val := by
    rw [Matrix.submatrix_mul_equiv]
    simp [graphShear, Matrix.fromBlocks_multiply, Matrix.submatrix_one_equiv]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem inverseGraphGauge_character (p : ChartPt a b k) (θ : Q → ℤ) :
    weightCharacter θ (linearGaugeOfMatrices (inverseGraphGauge p)) = 1 := by
  unfold weightCharacter
  apply Finset.prod_eq_one
  intro i _
  have h : LinearEquiv.det (linearGaugeOfMatrices (inverseGraphGauge p) i) = 1 := by
    rw [← Units.val_inj, LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
    calc
      _ = (inverseGraphGauge p i).val.det :=
        congrArg Matrix.det (toMatrix_linearGaugeOfMatrices (inverseGraphGauge p) i)
      _ = _ := by
        change ((graphShear {p with C := -p.C} i).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm).det = 1
        rw [Matrix.det_submatrix_equiv_self]
        simp [graphShear]
  rw [h, one_zpow]

private def zeroGraph {S : Type*} [Zero S] (x : ChartVar a b → S) : ChartVar a b → S :=
  Sum.elim (fun _ => 0) (x ∘ Sum.inr)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem inverseGaugeCoords_zeroGraph (x : ChartVar a b → k) :
    inverseGaugeCoords (fun i => a i + b i)
      (linearGaugeOfMatrices (inverseGraphGauge (chartPtEquiv x)))
      (chartMap (zeroGraph x)) = chartMap x := by
  funext t
  rw [inverseGaugeCoords_linearGaugeOfMatrices]
  let p := chartPtEquiv x
  have h (i j : Q) (hij : i ⟶ j) :
      chartBlock (chartPtEquiv (zeroGraph x)) i j hij =
        fromBlocks (p.A i j hij) (p.X i j hij) 0 (p.B i j hij) := by
    have hp : chartPtEquiv (zeroGraph x) = {p with C := 0} := by
      ext <;> rfl
    simp [hp, chartBlock]
  change ((graphShear p t.1.2.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      ((chartBlock (chartPtEquiv (zeroGraph x)) t.1.1 t.1.2.1 t.1.2.2).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) *
      (graphShear {p with C := -p.C} t.1.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      t.2.1 t.2.2 = chartMap x t
  rw [h, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  exact congrFun (congrFun (chartBlock_eq_mul p t.1.1 t.1.2.1 t.1.2.2).symm _) _

private theorem chartPullback_zeroGraph [Infinite k] {θ : Q → ℤ}
    {f : MvPolynomial (RepVar (fun i => a i + b i)) k}
    (hf : f ∈ semiInvariants k (fun i => a i + b i) θ) :
    eval₂Hom C (zeroGraph X) (eval₂Hom C (chartPoly a b k) f) =
      eval₂Hom C (chartPoly a b k) f := by
  refine MvPolynomial.funext fun x ↦ ?_
  have h := (mem_semiInvariants _ _).mp hf
    (linearGaugeOfMatrices (inverseGraphGauge (chartPtEquiv x)))
  rw [inverseGraphGauge_character, Units.val_one, one_smul] at h
  have he := congrArg (eval (chartMap (zeroGraph x))) h
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_zeroGraph] at he
  have heval (v : ChartVar a b → k) :
      (eval v).comp (eval₂Hom C (chartPoly a b k)) = eval (chartMap v) := by
    apply ringHom_ext
    · simp
    · simp [eval_chartPoly]
  have hzero : (eval x).comp (eval₂Hom C (zeroGraph X)) = eval (zeroGraph x) := by
    apply ringHom_ext
    · simp
    · rintro (g | t) <;> simp [zeroGraph]
  change ((eval x).comp ((eval₂Hom C (zeroGraph X)).comp (eval₂Hom C (chartPoly a b k)))) f =
    ((eval x).comp (eval₂Hom C (chartPoly a b k))) f
  rw [← RingHom.comp_assoc, hzero, heval, heval]
  exact he.symm

/-- The diagonal function field of the extension chart. -/
abbrev ChartDiagonalField (k : Type*) [Field k] (a b : Q → ℕ) :=
  FractionRing (MvPolynomial (ChartDiagonalVar a b) k)

/-- Restrict to the triangular family over the generic diagonal representations,
keeping the extension entries as independent polynomial variables. -/
@[expose] def chartExtensionRestriction (k : Type*) [Field k] (a b : Q → ℕ) :
    MvPolynomial (RepVar (fun i => a i + b i)) k →+*
      MvPolynomial (AIdx b a) (ChartDiagonalField k a b) :=
  (eval₂Hom C (Sum.elim (fun _ => 0) X)).comp
    ((chartGenericMap k).comp (eval₂Hom C (chartPoly a b k)))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem chartGenericMap_comp_zeroGraph :
    (chartGenericMap k).comp (eval₂Hom C (zeroGraph (X : ChartVar a b → _))) =
      ((rename Sum.inr).toRingHom.comp
        (eval₂Hom C (Sum.elim (fun _ => 0) X))).comp (chartGenericMap k) := by
  apply ringHom_ext
  · intro c
    simp [chartGenericMap, chartCoefficientEquiv]
  · rintro (g | (l | (r | x))) <;>
      simp [zeroGraph, chartGenericMap, chartCoefficientEquiv, chartVariableEquiv]

/-- Passing to the diagonal function field commutes with removing the graph
variables from a semi-invariant. -/
theorem chartGenericMap_semiInvariant [Infinite k] {θ : Q → ℤ}
    {f : MvPolynomial (RepVar (fun i => a i + b i)) k}
    (hf : f ∈ semiInvariants k (fun i => a i + b i) θ) :
    chartGenericMap k (eval₂Hom C (chartPoly a b k) f) =
      rename Sum.inr (chartExtensionRestriction k a b f) := by
  rw [← chartPullback_zeroGraph hf]
  have h := DFunLike.congr_fun (chartGenericMap_comp_zeroGraph (a := a) (b := b) (k := k))
    (eval₂Hom C (chartPoly a b k) f)
  exact h

/-- A nonzero complete semi-invariant space with gcd one restricts to a gcd-one
system over the generic diagonal field if the diagonal Hom differential is
surjective. The flat map used in the proof is the full graph chart. -/
theorem chartExtensionRestriction_common_divisor_isUnit [Infinite k] (θ : Q → ℤ)
    (hD : Function.Surjective (matrixDifferential a b (ChartDiagonalField k a b)
      ((chartDiagonalPoint k).map (algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _)).A
      ((chartDiagonalPoint k).map (algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _)).B))
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f)
    (d : MvPolynomial (AIdx b a) (ChartDiagonalField k a b))
    (hd : ∀ f ∈ semiInvariants k (fun i => a i + b i) θ,
      d ∣ chartExtensionRestriction k a b f) : IsUnit d := by
  let V := semiInvariants k (fun i => a i + b i) θ
  let φ := (chartGenericMap k).comp (eval₂Hom C (chartPoly a b k))
  let _ := φ.toAlgebra
  have hflat : φ.Flat := chartGenericMap_flat_of_surjective_diagonal k hD
  let _ : Module.Flat (MvPolynomial (RepVar (fun i => a i + b i)) k)
      (MvPolynomial (ChartMovingVar a b) (ChartDiagonalField k a b)) := hflat
  let up := (rename (R := ChartDiagonalField k a b)
    (Sum.inr : AIdx b a → ChartMovingVar a b)).toRingHom
  have hu : IsUnit (up d) :=
    common_divisor_isUnit_of_flat V hV hgcd (up d) fun f hf => by
      change up d ∣ chartGenericMap k (eval₂Hom C (chartPoly a b k) f)
      rw [chartGenericMap_semiInvariant hf]
      exact map_dvd up (hd f hf)
  let down : MvPolynomial (ChartMovingVar a b) (ChartDiagonalField k a b) →+*
      MvPolynomial (AIdx b a) (ChartDiagonalField k a b) :=
    eval₂Hom C (Sum.elim (fun _ => 0) X)
  have he : down (up d) = d := by
    change eval₂Hom C (Sum.elim (fun _ : VIdx a b => 0) X) (rename Sum.inr d) = d
    rw [eval₂Hom_rename, Sum.elim_comp_inr]
    exact eval₂_eta d
  simpa only [he] using hu.map down

end Quiver.RepSpace
