/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Partial derivatives of separated polynomials

At any point over a characteristic-zero field extension, the iterated partial derivatives of
an independent family of polynomials detect every nonzero vector of weights. For a sum of
products in disjoint sets of variables, the partial derivatives in the first set act only on
the corresponding factors.
-/

public section

namespace MvPolynomial

variable {k L σ τ ι : Type*} [Field k] [Field L] [Algebra k L] [Fintype ι]

private theorem exists_eval_iterated_pderiv_ne_zero [CharZero L] (x : σ → L)
    (p : MvPolynomial σ L) (hp : p ≠ 0) :
    ∃ l : List σ, eval x (l.foldr (fun j q ↦ pderiv j q) p) ≠ 0 := by
  by_cases h : ∀ j, pderiv j p = 0
  · have hC := eq_C_of_forall_pderiv_eq_zero p h
    refine ⟨[], ?_⟩
    change eval x p ≠ 0
    rw [hC, eval_C]
    exact fun hc ↦ hp (by rw [hC, hc, map_zero])
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hpos : 0 < p.totalDegree := by
      by_contra! hle
      have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
      exact hj (by rw [hC, pderiv_C])
    have hdrop := (totalDegree_pderiv_le j p).trans_lt (Nat.sub_lt hpos Nat.one_pos)
    obtain ⟨l, hl⟩ := exists_eval_iterated_pderiv_ne_zero x (pderiv j p) hj
    refine ⟨l ++ [j], ?_⟩
    simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil] using hl
  termination_by p.totalDegree
  decreasing_by exact hdrop

omit [Fintype ι] in
/-- A finite family of polynomials stays linearly independent after extending coefficients. -/
theorem linearIndependent_map_algebraMap [Finite ι]
    (f : ι → MvPolynomial σ k) (hf : LinearIndependent k f) :
    LinearIndependent L (fun i ↦ map (algebraMap k L) (f i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let s := Finset.univ.biUnion fun i ↦ (f i).support
  let v (i : ι) (d : s) : k := (f i).coeff d
  have hv : LinearIndependent k v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦
      (Fintype.linearIndependent_iff.mp hf) c ?_
    ext d
    simp only [coeff_sum, coeff_smul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hd : d ∈ s
    · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, v] using
        congrFun hc (⟨d, hd⟩ : s)
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : d ∉ (f i).support := fun hi ↦ hd (Finset.mem_biUnion.mpr ⟨i, by simp, hi⟩)
      rw [notMem_support_iff.mp hi, smul_zero]
  have hvL : LinearIndependent L (fun i ↦ algebraMap k L ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.mpr hv
  refine Fintype.linearIndependent_iff.mpr fun w h ↦ (Fintype.linearIndependent_iff.mp hvL) w ?_
  funext d
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply, v,
    coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    congrArg (fun p : MvPolynomial σ L ↦ p.coeff d) h

/-- At any point over a field extension of characteristic zero, some iterated partial
derivative of an independent family pairs nontrivially with the given nonzero weights. -/
theorem exists_nonzero_partial_pairing [CharZero k]
    (f : ι → MvPolynomial σ k) (hf : LinearIndependent k f) (x : σ → L)
    (w : ι → L) (hw : w ≠ 0) :
    ∃ l : List σ, ∑ i, aeval x (l.foldr (fun j q ↦ pderiv j q) (f i)) * w i ≠ 0 := by
  let q : MvPolynomial σ L := ∑ i, w i • map (algebraMap k L) (f i)
  have hq : q ≠ 0 := fun h ↦
    hw (funext ((Fintype.linearIndependent_iff.mp (linearIndependent_map_algebraMap f hf)) w h))
  have hfold (l : List σ) :
      l.foldr (fun j p ↦ pderiv j p) q =
        ∑ i, w i • map (algebraMap k L) (l.foldr (fun j p ↦ pderiv j p) (f i)) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.foldr_cons, ih, map_sum, Derivation.map_smul, pderiv_map]
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨l, hl⟩ := exists_eval_iterated_pderiv_ne_zero x q hq
  refine ⟨l, ?_⟩
  simpa only [hfold, map_sum, Algebra.smul_def, algebraMap_eq, map_mul, eval_C, eval_map,
    aeval_def, mul_comm] using hl

/-- Partial derivatives in the left variables of a separated sum differentiate the left
factor of each product. -/
theorem aeval_partial_separated (f : ι → MvPolynomial σ k) (g : ι → MvPolynomial τ k)
    (x : σ → L) (y : τ → L) (l : List σ) :
    aeval (Sum.elim x y) ((l.map Sum.inl).foldr (fun j q ↦ pderiv j q)
      (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i))) =
        ∑ i, aeval x (l.foldr (fun j q ↦ pderiv j q) (f i)) * aeval y (g i) := by
  have hzero (j : σ) (i : ι) : pderiv (Sum.inl j) (rename Sum.inr (g i)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨a, _, ha⟩ := mem_vars_rename Sum.inr (g i) h
    cases ha
  have hfold : (l.map Sum.inl).foldr (fun j q ↦ pderiv j q)
      (∑ i, rename Sum.inl (f i) * rename Sum.inr (g i)) =
        ∑ i, rename Sum.inl (l.foldr (fun j q ↦ pderiv j q) (f i)) * rename Sum.inr (g i) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.map_cons, List.foldr_cons, ih, map_sum, pderiv_mul, hzero, mul_zero,
        add_zero, pderiv_rename Sum.inl_injective]
  simp only [hfold, map_sum, map_mul, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]

end MvPolynomial
