/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModuleGraphs
public import AFPublic.Shared.RingTheory.TraceModule
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic

/-!
# Separating the first derivatives in Lemma 9.2 (`lem:symbol`)

We put a scalar component of the derivative in the first column of a determinant.
The remaining columns may be translated independently by fixed covectors, since
expansion along such a column gives a trace of smaller degree.
-/

public section

noncomputable section

namespace DifferentialModule

variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] {m n a : ℕ}

private def rowForms {q : ℕ} (l : Module.Dual K E) (b : E →ₗ[K] V)
    (f : Fin q → Module.Dual K V) (w : Fin q → Module.Dual K E) :
    Fin (q + 1) → Module.Dual K E :=
  Fin.cons l fun j ↦ (f j).comp b - w j

private def minorTrace {q : ℕ} (l : Fin n → Module.Dual K E)
    (b : Fin n → E →ₗ[K] V) (f : Fin q → Module.Dual K V)
    (w : Fin q → Module.Dual K E) (x : Fin (q + 1) → E) : K :=
  ∑ i, Matrix.det (fun j k ↦ rowForms (l i) (b i) f w k (x j))

private theorem translate_columns (l : Fin n → Module.Dual K E)
    (b : Fin n → E →ₗ[K] V)
    (ht : ∀ q < a, ∀ (f : Fin q → Module.Dual K V) (x : Fin (q + 1) → E),
      minorTrace l b f 0 x = 0)
    (q : ℕ) (hq : q < a) (f : Fin q → Module.Dual K V)
    (w : Fin q → Module.Dual K E) (x : Fin (q + 1) → E) :
    minorTrace l b f w x = 0 := by
  classical
  induction q with
  | zero =>
    rw [Subsingleton.elim w 0]
    exact ht _ hq f x
  | succ q ih =>
    have step (u v : Fin (q + 1) → Module.Dual K E) (k : Fin (q + 1))
        (he : ∀ j, j ≠ k → u j = v j) :
        minorTrace l b f u x = minorTrace l b f v x := by
      let A (t : Fin (q + 1) → Module.Dual K E) (i : Fin n) :
          Matrix (Fin (q + 2)) (Fin (q + 2)) K :=
        fun j r ↦ rowForms (l i) (b i) f t r (x j)
      let B (i : Fin n) (j : Fin (q + 2)) : Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
        fun r s ↦ rowForms (l i) (b i) (f ∘ k.succAbove) (u ∘ k.succAbove) s
          (x (j.succAbove r))
      have minor (t : Fin (q + 1) → Module.Dual K E) (h : ∀ j, j ≠ k → u j = t j)
          (i : Fin n) (j : Fin (q + 2)) :
          (A t i).submatrix j.succAbove k.succ.succAbove = B i j := by
        ext r s
        rw [Matrix.submatrix_apply]
        cases s using Fin.cases with
        | zero => simp [A, B, rowForms]
        | succ s => simp [A, B, rowForms, h _ (Fin.succAbove_ne k s)]
      apply sub_eq_zero.mp
      change ∑ i, (A u i).det - ∑ i, (A v i).det = 0
      simp_rw [Matrix.det_succ_column _ k.succ, minor u (fun _ _ ↦ rfl), minor v he]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have diff (i : Fin n) : A u i j k.succ - A v i j k.succ = v k (x j) - u k (x j) := by
        simp [A, rowForms]
      simp_rw [diff, ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (ih (by lia) _ _ (x ∘ j.succAbove))
    suffices ∀ s : Finset (Fin (q + 1)), minorTrace l b f (s.piecewise w 0) x = 0 by
      simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ht _ hq f x
    | @insert k s _ hs =>
      rw [step _ (s.piecewise w 0) k (fun j hj ↦ by simp [Finset.piecewise, hj])]
      exact hs

private theorem separate_column [FiniteDimensional K E]
    (l : Fin n → Module.Dual K E) (b : Fin n → E →ₗ[K] V)
    (ht : ∀ q < a, ∀ (f : Fin q → Module.Dual K V) (x : Fin (q + 1) → E),
      minorTrace l b f 0 x = 0)
    (hr : ∀ i j, i ≠ j → a ≤ Module.finrank K (LinearMap.range (b i - b j)))
    (S : Finset (Fin n)) (hs : S.card ≤ a) (hl : ∀ j ∉ S, l j = 0) (i : Fin n) :
    l i = 0 := by
  classical
  by_contra hi
  have his : i ∈ S := by_contra fun h ↦ hi (hl i h)
  let T := S.erase i
  let q := Fintype.card T
  have hq : q < a := by
    rw [show q = S.card - 1 by simp [q, T, Finset.card_erase_of_mem his]]
    have := Finset.card_pos.mpr ⟨i, his⟩
    lia
  let e := (Fintype.equivFin T).symm
  let H := LinearMap.ker (l i)
  let d (k : Fin q) := (b i - b (e k)).comp H.subtype
  have dim := (l i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ((l i).surjective hi)] at dim
  simp only [finrank_top, Module.finrank_self] at dim
  have hU (k : Fin q) : q ≤ Module.finrank K (LinearMap.range (d k).dualMap) := by
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range]
    have hne := (Finset.mem_erase.mp (e k).property).1
    have hh := finrank_restrict_hyperplane (b i - b (e k)) H (by unfold H; lia)
    have := hr i (e k) (Ne.symm hne)
    unfold d
    lia
  obtain ⟨v, hv, hlin⟩ := exists_independent_subspace_choice_fin q _ hU
  choose f hf using hv
  obtain ⟨y, hy⟩ := exists_dual_vectors v hlin
  obtain ⟨z, hz⟩ := (l i).surjective hi 1
  let w (k : Fin q) := (f k).comp (b (e k))
  let x : Fin (q + 1) → E := Fin.cons z (fun k ↦ (y k).val)
  let A (j : Fin n) : Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
    fun r s ↦ rowForms (l j) (b j) f w s (x r)
  have ht' : ∑ j, (A j).det = 0 := translate_columns l b ht q hq f w x
  have other (j : Fin n) (_ : j ∈ Finset.univ) (hne : j ≠ i) : (A j).det = 0 := by
    by_cases hj : j ∈ S
    · obtain ⟨k, hk⟩ := e.surjective (⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩ : T)
      apply Matrix.det_eq_zero_of_column_eq_zero k.succ
      intro r
      simp [A, rowForms, w, hk]
    · apply Matrix.det_eq_zero_of_column_eq_zero 0
      intro r
      simp [A, rowForms, hl j hj]
  have sub : (A i).submatrix Fin.succ Fin.succ = 1 := by
    ext r s
    rw [Matrix.submatrix_apply]
    simp only [A, x, rowForms, Fin.cons_succ, w,
      LinearMap.sub_apply, LinearMap.comp_apply, Matrix.one_apply]
    have h : f s ((b i - b (e s)) (y r)) = v s (y r) :=
      congrArg (fun t : Module.Dual K H ↦ t (y r)) (hf s)
    simpa [eq_comm] using h.trans (hy s r)
  rw [Finset.sum_eq_single i other (by simp), Matrix.det_succ_column_zero,
    Finset.sum_eq_single 0] at ht'
  · rw [Fin.succAbove_zero, sub, Matrix.det_one] at ht'
    simp [A, rowForms, x, hz] at ht'
  · intro j _ hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have hzero : l i (y k) = 0 := (y k).property
    simp [A, rowForms, x, hzero]
  · simp

/-- If at most `a` generators remain, the trace equations kill all their first derivatives.
The first column records the derivative after applying any scalar functional. -/
theorem firstDerivative_mem_of_small_support
    (b : Fin n → (Fin m → K) →ₗ[K] V)
    (hr : ∀ i j, i ≠ j → a ≤ Module.finrank K (LinearMap.range (b i - b j)))
    (N : Submodule K (Free K (Fin m) (Fin n))) (hN : traceRelations b a ⊆ N)
    (S : Finset (Fin n)) (hs : S.card ≤ a)
    (hl : ∀ j ∉ S, ∀ k, firstDerivative j k ∈ N) (i : Fin n) (k : Fin m) :
    firstDerivative i k ∈ N := by
  classical
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  let p := φ.comp N.mkQ
  let l (j : Fin n) : Module.Dual K (Fin m → K) :=
    ∑ r, p (firstDerivative j r) • LinearMap.proj r
  have he (j : Fin n) (r : Fin m) : l j (Pi.single r 1) = p (firstDerivative j r) := by
    simp [l, Pi.single_apply]
  have hpz {g : Free K (Fin m) (Fin n)} (hg : g ∈ N) : p g = 0 := by
    change φ (Submodule.Quotient.mk g) = 0
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hg, map_zero]
  have ho (j : Fin n) (hj : j ∉ S) : l j = 0 := by
    simp [l, fun r ↦ hpz (hl j hj r)]
  suffices l i = 0 by
    change p (firstDerivative i k) = 0
    rw [← he, this, LinearMap.zero_apply]
  refine separate_column l b ?_ hr S hs ho i
  intro q hq f x
  let B := Matrix.detRowAlternating.compLinearMap (LinearMap.pi f)
  let D (j : Fin n) := (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi (rowForms (l j) (b j) f 0))).toMultilinearMap
  have hsum : ∑ j, D j = 0 := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun K (Fin m))
    intro dirs
    have hw' : p (wedgeRelation b B dirs) = 0 := hpz (hN (Or.inr ⟨q, hq, B, dirs, rfl⟩))
    simp only [wedgeRelation, map_sum, map_smul, smul_eq_mul] at hw'
    rw [sum_apply, zero_apply]
    refine Eq.trans ?_ hw'
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.basisFun_apply]
    change Matrix.det (Matrix.of fun r s ↦
      rowForms (l j) (b j) f 0 s (Pi.single (dirs r) 1)) = _
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.of_apply, rowForms, Fin.cons_zero, he]
    rw [mul_right_comm]
    congr 2
    change Matrix.det (_ : Matrix (Fin q) (Fin q) K) = Matrix.det (Matrix.of fun s t ↦ f t
      (b j (Pi.single (dirs (r.succAbove s)) 1)))
    congr 1
    ext s t
    rw [Matrix.submatrix_apply]
    simp
  have h := congrArg (fun T ↦ T x) hsum
  rw [sum_apply, zero_apply] at h
  exact h

end DifferentialModule
