/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.PairResidueSupport
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace
public import Mathlib.Basic.Complex.Basic
import TauCeti.RingTheory.MvPolynomial.Rescale
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Weights of Schofield residues on a transverse slice -/

public section

namespace MvPolynomial

variable {β : Type} {w : β → ℤ}

private theorem two_pow_weight (w : β → ℤ) (d : β →₀ ℕ) :
    (d.prod fun i n => ((2 : ℂ) ^ w i) ^ n) = 2 ^ Finsupp.weight w d := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
  induction d.support using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),
      ih, nsmul_eq_mul, mul_comm (d i : ℤ), zpow_mul, zpow_natCast]

/-- Recognize a signed homogeneous polynomial from one scaling equation. -/
theorem isWeightedHomogeneous_of_double {f : MvPolynomial β ℂ} {p : ℤ}
    (h : ∀ x : β → ℂ, eval (fun i => (2 : ℂ) ^ w i * x i) f = 2 ^ p * eval x f) :
    f.IsWeightedHomogeneous w p := by
  have he : rescale (fun i => (2 : ℂ) ^ w i) f = (2 : ℂ) ^ p • f := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [← aeval_eq_eval, aeval_rescale, MvPolynomial.smul_eq_C_mul, map_mul, aeval_C]
    exact h x
  intro d hd
  have hc := congrArg (fun p => p.coeff d) he
  rw [coeff_rescale, coeff_smul, smul_eq_mul, two_pow_weight] at hc
  have hz := congrArg Complex.re (mul_right_cancel₀ hd hc)
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  simpa only [← Complex.ofReal_ofNat, ← Complex.ofReal_zpow, Complex.ofReal_re] using hz

end MvPolynomial

namespace Quiver.RepSpace

open MvPolynomial Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem left_weights (P : Matrix I I ℂ)
    (h : P * P = (3 : ℂ) • P - (2 : ℂ) • (1 : Matrix I I ℂ)) :
    ∃ B : Bool → Matrix I I ℂ, B false + B true = 1 ∧
      ∀ i, B i * P = (2 : ℂ) ^ (if i then (1 : ℤ) else 0) • B i := by
  refine ⟨fun i => if i then P - 1 else (2 : ℂ) • (1 : Matrix I I ℂ) - P, ?_, ?_⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    module
  intro i
  cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true, zpow_zero, zpow_one,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h] <;> module

private theorem right_weights (L : Matrix I I ℂ)
    (h : L * L = (3 / 2 : ℂ) • L - (1 / 2 : ℂ) • (1 : Matrix I I ℂ)) :
    ∃ B : Bool → Matrix I I ℂ, B false + B true = 1 ∧
      ∀ i, L * B i = (2 : ℂ) ^ (if i then (-1 : ℤ) else 0) • B i := by
  refine ⟨fun i => if i then (2 : ℂ) • ((1 : Matrix I I ℂ) - L) else (2 : ℂ) • L - 1,
    ?_, ?_⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    module
  intro i
  cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true, zpow_zero, zpow_neg, zpow_one,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, h, ← one_div] <;> module

omit [DecidableEq I] in
private theorem component_scale {p l d : ℤ} (P L B D H K : Matrix I I ℂ)
    (hp : B * P = (2 : ℂ) ^ p • B) (hl : L * D = (2 : ℂ) ^ l • D)
    (he : P * K * L = (2 : ℂ) ^ d • H) :
    B * K * D = (2 : ℂ) ^ (d - (p + l)) • (B * H * D) := by
  have h := congrArg (fun M => B * M * D) he
  rw [← Matrix.mul_assoc B, ← Matrix.mul_assoc B, hp, Matrix.mul_assoc _ L D, hl,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)] at h
  rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), div_eq_inv_mul, mul_smul, ← h]
  exact (inv_smul_smul₀ (zpow_ne_zero _ (by norm_num) : (2 : ℂ) ^ (p + l) ≠ 0) _).symm

variable {α β : Type}

omit [DecidableEq I] in
private theorem projected_mem (B D : Matrix I I ℂ) (H : Matrix I I (MvPolynomial α ℂ))
    (i j : I) : (B.map (C (σ := α)) * H * D.map (C (σ := α))) i j ∈
      Ideal.span (Set.range fun ij : I × I => H ij.1 ij.2) := by
  rw [Matrix.mul_apply]
  apply Ideal.sum_mem
  intro r _
  apply Ideal.mul_mem_right
  rw [Matrix.mul_apply]
  apply Ideal.sum_mem
  intro s _
  apply Ideal.mul_mem_left
  exact Ideal.subset_span ⟨(s, r), rfl⟩

/-- Decompose the matrix into components with weights at least `d - 1`.
The entries of these four matrices generate the original ideal before
restriction to the slice. -/
theorem exists_weighted_entries (H : Matrix I I (MvPolynomial α ℂ))
    (G : α → MvPolynomial β ℂ) (w : β → ℤ) (d : ℤ)
    (P L : Matrix I I ℂ)
    (hp : P * P = (3 : ℂ) • P - (2 : ℂ) • (1 : Matrix I I ℂ))
    (hl : L * L = (3 / 2 : ℂ) • L - (1 / 2 : ℂ) • (1 : Matrix I I ℂ))
    (he : ∀ x : β → ℂ,
      P * H.map (eval (fun i => eval (fun j => (2 : ℂ) ^ w j * x j) (G i))) * L =
        (2 : ℂ) ^ d • H.map (eval (fun i => eval x (G i)))) :
    ∃ Z : Bool × Bool × I × I → MvPolynomial α ℂ,
      Ideal.span (Set.range Z) = Ideal.span (Set.range fun ij : I × I => H ij.1 ij.2) ∧
      ∀ i, ∃ r, d - 2 < r ∧ (aeval G (Z i)).IsWeightedHomogeneous w r := by
  obtain ⟨B, hb, hB⟩ := left_weights _ hp
  obtain ⟨D, hd, hD⟩ := right_weights _ hl
  let Z := fun i : Bool × Bool × I × I =>
    ((B i.1).map (C (σ := α)) * H * (D i.2.1).map (C (σ := α))) i.2.2.1 i.2.2.2
  refine ⟨Z, le_antisymm ?_ ?_, ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨a, b, i, j⟩, rfl⟩
    exact projected_mem _ _ _ _ _
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hm (a b) : Z (a, b, i, j) ∈ Ideal.span (Set.range Z) :=
      Ideal.subset_span (Set.mem_range_self _)
    have hsum : H = ((B false).map (C (σ := α)) + (B true).map (C (σ := α))) * H *
        ((D false).map (C (σ := α)) + (D true).map (C (σ := α))) := by
      rw [← Matrix.map_add, ← Matrix.map_add, hb, hd, Matrix.map_one,
        Matrix.one_mul, Matrix.mul_one] <;> simp
    change H i j ∈ _
    rw [hsum, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    exact Ideal.add_mem _ (Ideal.add_mem _ (hm _ _) (hm _ _))
      (Ideal.add_mem _ (hm _ _) (hm _ _))
  · rintro ⟨a, b, i, j⟩
    refine ⟨d - ((if a then 1 else 0) + (if b then -1 else 0)), ?_, ?_⟩
    · split_ifs <;> lia
    apply isWeightedHomogeneous_of_double
    intro x
    have hev (y : β → ℂ) : eval y (aeval G (Z (a, b, i, j))) =
        (B a * H.map (eval fun s => eval y (G s)) * D b) i j := by
      rw [← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
      let ε := eval (fun s => eval y (G s))
      have hc (M : Matrix I I ℂ) : (M.map (C (σ := α))).map ε = M := by
        ext u v
        exact eval_C _
      change (((B a).map (C (σ := α)) * H * (D b).map (C (σ := α))).map ε) i j = _
      rw [Matrix.map_mul, Matrix.map_mul, hc, hc]
      rfl
    rw [hev, hev]
    exact congrArg (fun M : Matrix I I ℂ => M i j)
      (component_scale _ _ _ _ _ _ (hB a) (hD b) (he x))

private theorem double_adjugate_scale (M N T L P : Matrix I I ℂ)
    (ht : T = L * T * P) :
    P * ((L * M * P).adjugate * T * (L * N * P).adjugate) * L =
      (L.det * P.det) ^ 2 • (M.adjugate * T * N.adjugate) := by
  conv_lhs => rw [ht]
  rw [double_adjugate_change, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc P, ← Matrix.mul_assoc P, Matrix.mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc _ L.adjugate L, Matrix.adjugate_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
  congr 1
  ring

open Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

open Classical in
/-- The determinant and numerator weights on any slice on which doubling
is induced by a vertex gauge with eigenvalues one and one half. -/
theorem schofield_residue_weights (τ : AIdx a b ≃ VIdx a b)
    (U V ξ : CoordRep ℂ Q a) (G : RepVar b → MvPolynomial β ℂ) (w : β → ℤ)
    (g : GaugeGroup ℂ Q (fun i => Fin (b i) → ℂ)) (p : ℤ)
    (hg : ∀ i x, g i (g i x) = (3 / 2 : ℂ) • g i x - (1 / 2 : ℂ) • x)
    (hi : ∀ i x, g⁻¹ i (g⁻¹ i x) = (3 : ℂ) • g⁻¹ i x - (2 : ℂ) • x)
    (hc : χ_right a g = (2 : ℂ) ^ p)
    (hG : let W : (β → ℂ) → CoordRep ℂ Q b :=
        fun x => (arrowCoords b b ℂ).symm fun i => eval x (G i)
      ∀ x, W (fun j => (2 : ℂ) ^ w j * x j) = g • W x) :
    let M := rightSchofieldMatrix τ U
    let N := rightSchofieldMatrix τ V
    let H := pairNumerators M N (sourceExtensionBlock τ ξ)
    (aeval G M.det).IsWeightedHomogeneous w p ∧ (aeval G N.det).IsWeightedHomogeneous w p ∧
      ∃ Z : Bool × Bool × AIdx a b × AIdx a b → MvPolynomial (RepVar b) ℂ,
        Ideal.span (Set.range Z) = Ideal.span (Set.range H) ∧
        ∀ i, ∃ r, p + p - 2 < r ∧ (aeval G (Z i)).IsWeightedHomogeneous w r := by
  intro M N H
  obtain ⟨L, P, hd, he, hL, hP⟩ := square_gauge_quadratic τ g
  let W (x : β → ℂ) : CoordRep ℂ Q b :=
    (arrowCoords b b ℂ).symm fun i => eval x (G i)
  let ε (x : β → ℂ) := eval (fun i => eval x (G i))
  have hm (Y : CoordRep ℂ Q a) (x : β → ℂ) :
      (rightSchofieldMatrix τ Y).map (ε x) = (diffMatrix Y (W x)).submatrix id τ := by
    have hw : arrowCoords b b ℂ (W x) = fun i => eval x (G i) :=
      LinearEquiv.apply_symm_apply _ _
    rw [← eval_rightSchofieldMatrix, hw]
  have hw (Y : CoordRep ℂ Q a) : (aeval G (rightSchofieldMatrix τ Y).det).IsWeightedHomogeneous
      w p := by
    apply isWeightedHomogeneous_of_double
    intro x
    have hv (z : β → ℂ) : eval z (aeval G (rightSchofieldMatrix τ Y).det) =
        ((diffMatrix Y (W z)).submatrix id τ).det := by
      rw [← aeval_eq_eval, comp_aeval_apply, ← hm]
      exact (ε z).map_det _
    rw [hv, hv, show W (fun j => 2 ^ w j * x j) = g • W x from hG x,
      he, det_mul, det_mul, ← hc, ← hd]
    ring
  refine ⟨hw U, hw V, exists_weighted_entries
    (M.adjugate * sourceExtensionBlock τ ξ * N.adjugate)
    G w (p + p) P L (hP _ _ hi) (hL _ _ hg) ?_⟩
  intro x
  have ht (z : β → ℂ) :
      (M.adjugate * sourceExtensionBlock τ ξ * N.adjugate).map (ε z) =
        ((diffMatrix U (W z)).submatrix id τ).adjugate *
          (diffMatrix ξ (0 : CoordRep ℂ Q b)).submatrix id τ *
          ((diffMatrix V (W z)).submatrix id τ).adjugate := by
    have hx : (sourceExtensionBlock τ ξ).map (ε z) =
        (diffMatrix ξ (0 : CoordRep ℂ Q b)).submatrix id τ := by
      ext i j
      exact eval_C _
    unfold M N
    have ha (Y : CoordRep ℂ Q a) : (rightSchofieldMatrix τ Y).adjugate.map (ε z) =
        ((rightSchofieldMatrix τ Y).map (ε z)).adjugate := (ε z).map_adjugate _
    rw [Matrix.map_mul, Matrix.map_mul, ha, ha, hm, hm, hx]
  have hz : (diffMatrix ξ (0 : CoordRep ℂ Q b)).submatrix id τ =
      L * (diffMatrix ξ (0 : CoordRep ℂ Q b)).submatrix id τ * P := by
    simpa only [smul_zero] using he ξ 0
  change P * (_ : Matrix _ _ _).map (ε (fun j => 2 ^ w j * x j)) * L =
    _ • (_ : Matrix _ _ _).map (ε x)
  rw [ht, ht, show W (fun j => 2 ^ w j * x j) = g • W x from hG x, he, he,
    double_adjugate_scale _ _ _ _ _ hz, hd, hc, pow_two,
    zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]

end Quiver.RepSpace
