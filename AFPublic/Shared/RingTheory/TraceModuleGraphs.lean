/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.TraceModule
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic

/-! # Exterior separation of graph pullbacks -/

@[expose] public section

noncomputable section

namespace DifferentialModule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- One can choose independent representatives from `r` subspaces of dimension at least `r`.
The hypothesis is stronger than the general linear Hall condition and permits a greedy proof. -/
theorem exists_independent_subspace_choice_fin [FiniteDimensional K E] (r : ℕ)
    (U : Fin r → Submodule K E) (hU : ∀ i, r ≤ Module.finrank K (U i)) :
    ∃ v : Fin r → E, (∀ i, v i ∈ U i) ∧ LinearIndependent K v := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type⟩
  | succ r ih =>
    obtain ⟨v, hv, hlin⟩ := ih (fun i ↦ U i.castSucc) (fun i ↦ (Nat.le_succ r).trans (hU _))
    have hnotle : ¬ U (Fin.last r) ≤ Submodule.span K (Set.range v) := by
      intro hle
      have hdim := Submodule.finrank_mono hle
      have hcard := finrank_range_le_card (R := K) v
      change Module.finrank K (Submodule.span K (Set.range v)) ≤ _ at hcard
      simp only [Fintype.card_fin] at hcard
      have := hU (Fin.last r)
      lia
    obtain ⟨w, hw, hnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    refine ⟨Fin.snoc v w, ?_, hlin.finSnoc hnot⟩
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using hw
    · simpa only [Fin.snoc_castSucc] using hv j

/-- Reindexing the greedy choice by an arbitrary finite label type. -/
theorem exists_independent_subspace_choice [FiniteDimensional K E]
    {ι : Type*} [Fintype ι] (U : ι → Submodule K E)
    (hU : ∀ i, Fintype.card ι ≤ Module.finrank K (U i)) :
    ∃ v : ι → E, (∀ i, v i ∈ U i) ∧ LinearIndependent K v := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨v, hv, hlin⟩ := exists_independent_subspace_choice_fin (Fintype.card ι)
    (fun j ↦ U (e.symm j)) (fun j ↦ hU (e.symm j))
  refine ⟨fun i ↦ v (e i), fun i ↦ ?_, hlin.comp e e.injective⟩
  simpa only [Equiv.symm_apply_apply] using hv (e i)

/-- Independent covectors have dual vectors in a finite-dimensional vector space. -/
theorem exists_dual_vectors [FiniteDimensional K E] {ι : Type*} [DecidableEq ι]
    (f : ι → Module.Dual K E) (hf : LinearIndependent K f) :
    ∃ x : ι → E, ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  let S := Submodule.span K (Set.range f)
  let b := Module.Basis.span hf
  let x : ι → E := fun j ↦ (Module.evalEquiv K E).symm (Subspace.dualLift S (b.coord j))
  refine ⟨x, fun i j ↦ ?_⟩
  simp only [x, Module.apply_evalEquiv_symm_apply]
  rw [Subspace.dualLift_of_mem (W := S) (φ := b.coord j)
    (Submodule.subset_span (Set.mem_range_self i))]
  simpa only [Module.Basis.coord_apply, b, Module.Basis.span_apply] using
    b.repr_self_apply i j

/-- The rank of a paired map is bounded by the sum of its component ranks. -/
theorem finrank_range_prod_le [FiniteDimensional K E]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : E →ₗ[K] V) (g : E →ₗ[K] W) :
    Module.finrank K (LinearMap.range (f.prod g)) ≤
      Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) := by
  let h := f.rangeRestrict.prod g.rangeRestrict
  have hk : LinearMap.ker h = LinearMap.ker (f.prod g) := by
    ext x
    simp [h, LinearMap.mem_ker]
  have hbound := Submodule.finrank_le (LinearMap.range h)
  rw [Module.finrank_prod] at hbound
  have h₁ := h.finrank_range_add_finrank_ker
  have h₂ := (f.prod g).finrank_range_add_finrank_ker
  rw [hk] at h₁
  lia

/-- The joint-rank increment is a lower bound for the rank of the difference. -/
theorem increment_le_finrank_difference [FiniteDimensional K E]
    {V : Type*} [AddCommGroup V] [Module K V] (f g : E →ₗ[K] V) {u a : ℕ}
    (hf : Module.finrank K (LinearMap.range f) = u)
    (hfg : Module.finrank K (LinearMap.range (f.prod g)) = u + a) :
    a ≤ Module.finrank K (LinearMap.range (f - g)) := by
  have hk : LinearMap.ker (f.prod (f - g)) = LinearMap.ker (f.prod g) := by
    rw [LinearMap.ker_prod, LinearMap.ker_prod]
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply]
    grind
  have h₁ := (f.prod (f - g)).finrank_range_add_finrank_ker
  have h₂ := (f.prod g).finrank_range_add_finrank_ker
  have hbound := finrank_range_prod_le f (f - g)
  rw [hk] at h₁
  rw [hf] at hbound
  rw [hfg] at h₂
  lia

/-- Restricting to a hyperplane lowers rank by at most one. -/
theorem finrank_restrict_hyperplane [FiniteDimensional K E]
    {V : Type*} [AddCommGroup V] [Module K V] (f : E →ₗ[K] V)
    (H : Submodule K E) (hH : Module.finrank K H + 1 = Module.finrank K E) :
    Module.finrank K (LinearMap.range f) ≤
      Module.finrank K (LinearMap.range (f.comp H.subtype)) + 1 := by
  let h : LinearMap.ker (f.comp H.subtype) →ₗ[K] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective h := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f ↦ z.val) hxy))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (f.comp H.subtype).finrank_range_add_finrank_ker
  lia

/-- The linear graph inclusion. -/
def graphMap {V : Type*} [AddCommGroup V] [Module K V] (c : E →ₗ[K] V) : E →ₗ[K] E × V :=
  LinearMap.id.prod c

/-- A covector vanishing on the graph of `c`. -/
def graphCovector {V : Type*} [AddCommGroup V] [Module K V]
    (c : E →ₗ[K] V) (f : Module.Dual K V) : Module.Dual K (E × V) :=
  f.comp (LinearMap.snd K E V - c.comp (LinearMap.fst K E V))

@[simp] theorem graphCovector_graphMap {V : Type*} [AddCommGroup V] [Module K V]
    (c d : E →ₗ[K] V) (f : Module.Dual K V) (x : E) :
    graphCovector c f (graphMap d x) = f ((d - c) x) := rfl

/-- If all pairwise difference ranks at a distinguished label are at least the number of
other labels, an exterior form vanishes on all other graphs and has value one on this graph. -/
theorem exists_graph_separator [FiniteDimensional K E]
    {V ι : Type*} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (c : ι → E →ₗ[K] V) (i : ι)
    (hrank : ∀ j, j ≠ i → Fintype.card {j : ι // j ≠ i} ≤
      Module.finrank K (LinearMap.range (c i - c j))) :
    ∃ (ω : (E × V) [⋀^Fin (Fintype.card {j : ι // j ≠ i})]→ₗ[K] K)
      (x : Fin (Fintype.card {j : ι // j ≠ i}) → E),
      ω (fun k ↦ graphMap (c i) (x k)) = 1 ∧
      ∀ j, j ≠ i → ∀ y : Fin (Fintype.card {j : ι // j ≠ i}) → E,
        ω (fun k ↦ graphMap (c j) (y k)) = 0 := by
  classical
  let J := {j : ι // j ≠ i}
  let U : J → Submodule K (Module.Dual K E) :=
    fun j ↦ LinearMap.range (c i - c j.val).dualMap
  have hU (j : J) : Fintype.card J ≤ Module.finrank K (U j) := by
    simpa only [U, LinearMap.finrank_range_dualMap_eq_finrank_range] using hrank j.val j.property
  obtain ⟨v, hv, hlin⟩ := exists_independent_subspace_choice U hU
  choose f hf using hv
  obtain ⟨x, hx⟩ := exists_dual_vectors v hlin
  let φ : J → Module.Dual K (E × V) := fun j ↦ graphCovector (c j.val) (f j)
  have hφ (j : J) (z : E) : φ j (graphMap (c i) z) = v j z := by
    change f j ((c i - c j.val) z) = v j z
    exact congrArg (fun l : Module.Dual K E ↦ l z) (hf j)
  let ω : (E × V) [⋀^J]→ₗ[K] K :=
    Matrix.detRowAlternating.compLinearMap (LinearMap.pi φ)
  have hω : ω (fun j ↦ graphMap (c i) (x j)) = 1 := by
    change Matrix.det (fun j k ↦ φ k (graphMap (c i) (x j))) = 1
    have heq : (fun j k ↦ φ k (graphMap (c i) (x j))) = (1 : Matrix J J K) := by
      ext j k
      rw [hφ, hx]
      simp only [Matrix.one_apply, eq_comm]
    rw [heq, Matrix.det_one]
  have hzero (j : ι) (hji : j ≠ i) (y : J → E) :
      ω (fun k ↦ graphMap (c j) (y k)) = 0 := by
    change Matrix.det (fun k l ↦ φ l (graphMap (c j) (y k))) = 0
    apply Matrix.det_eq_zero_of_column_eq_zero ⟨j, hji⟩
    intro k
    simp [φ, graphCovector_graphMap]
  let e := Fintype.equivFin J
  refine ⟨ω.domDomCongr e, fun k ↦ x (e.symm k), ?_, fun j hji y ↦ hzero j hji _⟩
  change ω (fun j ↦ graphMap (c i) (x (e.symm (e j)))) = 1
  simpa only [Equiv.symm_apply_apply] using hω

/-- All trace identities through degree `a-1` force zero coefficients when at most `a`
graphs are present and the pairwise difference ranks are at least `a-1`. -/
theorem graph_trace_coefficients_eq_zero [FiniteDimensional K E]
    {V M ι : Type*} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
    [Fintype ι] (c : ι → E →ₗ[K] V) (z : ι → M) (a : ℕ)
    (hcard : Fintype.card ι ≤ a)
    (hrank : ∀ i j, i ≠ j → a - 1 ≤ Module.finrank K (LinearMap.range (c i - c j)))
    (htrace : ∀ q : ℕ, q < a → ∀ (ω : (E × V) [⋀^Fin q]→ₗ[K] K) (x : Fin q → E),
      ∑ i, ω (fun k ↦ graphMap (c i) (x k)) • z i = 0) : ∀ i, z i = 0 := by
  classical
  intro i
  have hsize : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j : ι ↦ j = i)
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨ω, x, hω, hzero⟩ := exists_graph_separator c i (fun j hji ↦ by
    rw [hsize]
    exact (Nat.sub_le_sub_right hcard 1).trans (hrank i j hji.symm))
  have ht := htrace (Fintype.card {j : ι // j ≠ i}) (by rw [hsize]; lia) ω x
  have hsum : (∑ j, ω (fun k ↦ graphMap (c j) (x k)) • z j) = z i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hji ↦ by rw [hzero j hji, zero_smul]), hω, one_smul]
  rwa [hsum] at ht

/-- A nonempty support of nonzero trace coefficients needs at least `a+1` labels.
This is the graph-pullback separation assertion in the trace-module blueprint. -/
theorem graph_trace_support_card_lower_bound [FiniteDimensional K E]
    {V M ι : Type*} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
    [Fintype ι] [Nonempty ι]
    (c : ι → E →ₗ[K] V) (z : ι → M) (a : ℕ)
    (hz : ∀ i, z i ≠ 0)
    (hrank : ∀ i j, i ≠ j → a - 1 ≤ Module.finrank K (LinearMap.range (c i - c j)))
    (htrace : ∀ q : ℕ, q < a → ∀ (ω : (E × V) [⋀^Fin q]→ₗ[K] K) (x : Fin q → E),
      ∑ i, ω (fun k ↦ graphMap (c i) (x k)) • z i = 0) :
    a + 1 ≤ Fintype.card ι := by
  by_contra! hcard
  have heq := graph_trace_coefficients_eq_zero c z a (by lia) hrank htrace
  exact hz (Classical.arbitrary ι) (heq _)

end DifferentialModule
