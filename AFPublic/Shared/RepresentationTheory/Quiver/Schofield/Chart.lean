/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

/-! # Graph charts for subrepresentations -/

@[expose] public section

namespace Quiver.RepSpace

open Matrix

universe u v w

variable {Q : Type v} [Quiver.{w} Q]

/-- The subrepresentation has the specified dimension at each vertex. -/
def HasSubrepOfDim {k : Type u} [Field k] {V : Q → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (M : RepSpace k Q V) (α : Q → ℕ) : Prop :=
  ∃ K : Subrep M, ∀ i, Module.finrank k (K.carrier i) = α i

/-- Independent entries of the graph maps and the three upper-triangular blocks. -/
abbrev ChartVar (α β : Q → ℕ) := VIdx α β ⊕ (RepVar α ⊕ (RepVar β ⊕ AIdx β α))

/-- A graph map and an upper-triangular representation, over any coefficient type. -/
@[ext] structure ChartPt (α β : Q → ℕ) (R : Type*) where
  C : ∀ i, Matrix (Fin (β i)) (Fin (α i)) R
  A : ∀ i j, (i ⟶ j) → Matrix (Fin (α j)) (Fin (α i)) R
  B : ∀ i j, (i ⟶ j) → Matrix (Fin (β j)) (Fin (β i)) R
  X : ∀ i j, (i ⟶ j) → Matrix (Fin (α j)) (Fin (β i)) R

variable {α β : Q → ℕ} {R S : Type*}

namespace ChartPt

/-- Apply a coefficient map entrywise. -/
def map (f : R → S) (p : ChartPt α β R) : ChartPt α β S where
  C i := (p.C i).map f
  A i j a := (p.A i j a).map f
  B i j a := (p.B i j a).map f
  X i j a := (p.X i j a).map f

instance [Add R] : Add (ChartPt α β R) where
  add p q := ⟨fun i ↦ p.C i + q.C i, fun i j a ↦ p.A i j a + q.A i j a,
    fun i j a ↦ p.B i j a + q.B i j a, fun i j a ↦ p.X i j a + q.X i j a⟩

instance [SMul S R] : SMul S (ChartPt α β R) where
  smul e p := ⟨fun i ↦ e • p.C i, fun i j a ↦ e • p.A i j a,
    fun i j a ↦ e • p.B i j a, fun i j a ↦ e • p.X i j a⟩

end ChartPt

/-- The entry coordinates of the chart parameter space. -/
def chartPtEquiv : (ChartVar α β → R) ≃ ChartPt α β R where
  toFun x :=
    ⟨fun i r s ↦ x (.inl ⟨i, r, s⟩),
      fun i j a r s ↦ x (.inr (.inl ⟨⟨i, j, a⟩, r, s⟩)),
      fun i j a r s ↦ x (.inr (.inr (.inl ⟨⟨i, j, a⟩, r, s⟩))),
      fun i j a r s ↦ x (.inr (.inr (.inr ⟨⟨i, j, a⟩, r, s⟩)))⟩
  invFun p := Sum.elim (fun t ↦ p.C t.1 t.2.1 t.2.2)
    (Sum.elim (fun t ↦ p.A t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
      (Sum.elim (fun t ↦ p.B t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
        (fun t ↦ p.X t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)))
  left_inv x := by
    funext t
    rcases t with t | (t | (t | t)) <;> rfl
  right_inv p := rfl

section Ring

variable [CommRing R] [CommRing S]

/-- The graph-chart block, indexed by sums before the single coordinate reindexing. -/
def chartBlock (p : ChartPt α β R) (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (α j) ⊕ Fin (β j)) (Fin (α i) ⊕ Fin (β i)) R :=
  .fromBlocks (p.A i j a - p.X i j a * p.C i) (p.X i j a)
    (p.C j * p.A i j a - p.B i j a * p.C i - p.C j * p.X i j a * p.C i)
    (p.B i j a + p.C j * p.X i j a)

/-- Conjugation of the upper-triangular representation by the graph shears. -/
theorem chartBlock_eq_mul (p : ChartPt α β R) (i j : Q) (a : i ⟶ j) :
    chartBlock p i j a =
      Matrix.fromBlocks 1 0 (p.C j) 1 *
        Matrix.fromBlocks (p.A i j a) (p.X i j a) 0 (p.B i j a) *
          Matrix.fromBlocks 1 0 (-p.C i) 1 := by
  simp [chartBlock, Matrix.fromBlocks_multiply, Matrix.add_mul, sub_eq_add_neg,
    add_comm, add_assoc]

/-- Naturality under every homomorphism of coefficient rings. -/
theorem chartBlock_map (f : R →+* S) (p : ChartPt α β R) (i j : Q) (a : i ⟶ j) :
    (chartBlock p i j a).map f = chartBlock (p.map f) i j a := by
  simp [chartBlock, ChartPt.map, Matrix.fromBlocks_map, Matrix.map_sub,
    Matrix.map_add, Matrix.map_mul]

/-- The graph of `C` is preserved, and the induced map is `A`. -/
theorem chartBlock_mul_graph (p : ChartPt α β R) (i j : Q) (a : i ⟶ j) :
    chartBlock p i j a * Matrix.fromRows 1 (p.C i) =
      Matrix.fromRows 1 (p.C j) * p.A i j a := by
  simp only [chartBlock, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc]
  congr 1 <;> abel

/-- Flatten a sum-indexed family of arrow matrices into the usual representation coordinates. -/
def flattenBlocks
    (M : ∀ i j : Q, (i ⟶ j) →
      Matrix (Fin (α j) ⊕ Fin (β j)) (Fin (α i) ⊕ Fin (β i)) R) :
    RepVar (fun i ↦ α i + β i) → R :=
  fun t ↦ M t.1.1 t.1.2.1 t.1.2.2
    (finSumFinEquiv.symm t.2.1) (finSumFinEquiv.symm t.2.2)

/-- The graph chart as a map between affine coordinate spaces. -/
def chartMap (x : ChartVar α β → R) : RepVar (fun i ↦ α i + β i) → R :=
  flattenBlocks (chartBlock (chartPtEquiv x))

/-- A universal polynomial for each coordinate of the graph chart. -/
noncomputable def chartPoly (α β : Q → ℕ) (k : Type u) [CommRing k] :
    RepVar (fun i ↦ α i + β i) → MvPolynomial (ChartVar α β) k :=
  chartMap MvPolynomial.X

/-- Polynomial evaluation recovers the ring-valued chart. -/
theorem eval_chartPoly (x : ChartVar α β → R) (t) :
    MvPolynomial.eval x (chartPoly α β R t) = chartMap x t := by
  have h := chartBlock_map (MvPolynomial.eval x) (chartPtEquiv MvPolynomial.X)
    t.1.1 t.1.2.1 t.1.2.2
  have hp : (chartPtEquiv (MvPolynomial.X : ChartVar α β → _)).map
      (MvPolynomial.eval x) = chartPtEquiv x := by
    ext <;> exact MvPolynomial.eval_X _
  rw [hp] at h
  exact congrFun (congrFun h (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)

/-- Algebra evaluation recovers the chart after extension of coefficients. -/
theorem aeval_chartPoly {k : Type u} [CommRing k] [Algebra k R]
    (x : ChartVar α β → R) (t) :
    MvPolynomial.aeval x (chartPoly α β k t) = chartMap x t := by
  have h := chartBlock_map
    (MvPolynomial.aeval x : MvPolynomial (ChartVar α β) k →ₐ[k] R).toRingHom
    (chartPtEquiv MvPolynomial.X) t.1.1 t.1.2.1 t.1.2.2
  have hp : (chartPtEquiv
      (MvPolynomial.X : ChartVar α β → MvPolynomial (ChartVar α β) k)).map
      (MvPolynomial.aeval x : MvPolynomial (ChartVar α β) k →ₐ[k] R).toRingHom =
        chartPtEquiv x := by
    ext <;> exact MvPolynomial.aeval_X _ _
  rw [hp] at h
  exact congrFun (congrFun h (finSumFinEquiv.symm t.2.1)) (finSumFinEquiv.symm t.2.2)

/-- Recover the three upper blocks from a matrix and a chosen graph. -/
def chartPtOfBlocks
    (C : ∀ i, Matrix (Fin (β i)) (Fin (α i)) R)
    (M : ∀ i j : Q, (i ⟶ j) →
      Matrix (Fin (α j) ⊕ Fin (β j)) (Fin (α i) ⊕ Fin (β i)) R) : ChartPt α β R where
  C := C
  A i j a := (M i j a).toBlocks₁₁ + (M i j a).toBlocks₁₂ * C i
  B i j a := (M i j a).toBlocks₂₂ - C j * (M i j a).toBlocks₁₂
  X i j a := (M i j a).toBlocks₁₂

/-- Reconstruction from the equation expressing invariance of the graph. -/
theorem chartBlock_reconstruct
    (C : ∀ i, Matrix (Fin (β i)) (Fin (α i)) R)
    (M : ∀ i j : Q, (i ⟶ j) →
      Matrix (Fin (α j) ⊕ Fin (β j)) (Fin (α i) ⊕ Fin (β i)) R)
    (i j : Q) (a : i ⟶ j)
    (h : (M i j a).toBlocks₂₁ + (M i j a).toBlocks₂₂ * C i =
      C j * ((M i j a).toBlocks₁₁ + (M i j a).toBlocks₁₂ * C i)) :
    chartBlock (chartPtOfBlocks C M) i j a = M i j a := by
  apply Matrix.ext_iff_blocks.mpr
  refine ⟨?_, rfl, ?_, ?_⟩
  · change (M i j a).toBlocks₁₁ + (M i j a).toBlocks₁₂ * C i -
      (M i j a).toBlocks₁₂ * C i = (M i j a).toBlocks₁₁
    abel
  · change C j * ((M i j a).toBlocks₁₁ + (M i j a).toBlocks₁₂ * C i) -
      ((M i j a).toBlocks₂₂ - C j * (M i j a).toBlocks₁₂) * C i -
        C j * (M i j a).toBlocks₁₂ * C i = (M i j a).toBlocks₂₁
    rw [Matrix.sub_mul, ← h]
    abel
  · change (M i j a).toBlocks₂₂ - C j * (M i j a).toBlocks₁₂ +
      C j * (M i j a).toBlocks₁₂ = (M i j a).toBlocks₂₂
    abel

end Ring

section Field

variable {k : Type u} [Field k]

/-- The graph embedding into the coordinate space indexed by `Fin (a + b)`. -/
noncomputable def graphLinear {a b : ℕ} (C : Matrix (Fin b) (Fin a) k) :
    (Fin a → k) →ₗ[k] (Fin (a + b) → k) :=
  Matrix.toLin' ((Matrix.fromRows 1 C).submatrix finSumFinEquiv.symm id)

/-- The graph subspace, with the same coordinate convention as `chartMap`. -/
noncomputable def graphSubmodule {a b : ℕ} (C : Matrix (Fin b) (Fin a) k) :
    Submodule k (Fin (a + b) → k) := LinearMap.range (graphLinear C)

@[simp] theorem graphLinear_apply_inl {a b : ℕ} (C : Matrix (Fin b) (Fin a) k)
    (x : Fin a → k) (r : Fin a) : graphLinear C x (finSumFinEquiv (.inl r)) = x r := by
  simpa only [graphLinear, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromRows_apply_inl, id_eq]
    using congrFun (Matrix.one_mulVec x) r

@[simp] theorem graphLinear_apply_inr {a b : ℕ} (C : Matrix (Fin b) (Fin a) k)
    (x : Fin a → k) (r : Fin b) :
    graphLinear C x (finSumFinEquiv (.inr r)) = (C *ᵥ x) r := by
  simp [graphLinear, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]

/-- A graph has the dimension of its source, including zero-dimensional cases. -/
theorem finrank_graphSubmodule {a b : ℕ} (C : Matrix (Fin b) (Fin a) k) :
    Module.finrank k (graphSubmodule C) = a := by
  rw [graphSubmodule, LinearMap.finrank_range_of_inj]
  · simp
  · intro x y h
    funext r
    exact (graphLinear_apply_inl C x r).symm.trans
      ((congrFun h (finSumFinEquiv (.inl r))).trans (graphLinear_apply_inl C y r))

/-- Coordinate criterion for membership in a graph. -/
theorem mem_graphSubmodule_iff {a b : ℕ} (C : Matrix (Fin b) (Fin a) k)
    (x : Fin (a + b) → k) :
    x ∈ graphSubmodule C ↔
      ∀ r, x (finSumFinEquiv (.inr r)) =
        (C *ᵥ (fun s ↦ x (finSumFinEquiv (.inl s)))) r := by
  constructor
  · rintro ⟨y, rfl⟩ r
    simp only [graphLinear_apply_inr, graphLinear_apply_inl]
  · intro hx
    refine ⟨fun s ↦ x (finSumFinEquiv (.inl s)), ?_⟩
    funext r
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    cases r with
    | inl r => exact graphLinear_apply_inl _ _ _
    | inr r => simpa only [graphLinear_apply_inr] using (hx r).symm

/-- Action on a graph vector before and after the coordinate reindexing. -/
theorem reindexed_mulVec_graph {a b c d : ℕ}
    (M : Matrix (Fin c ⊕ Fin d) (Fin a ⊕ Fin b) k)
    (C : Matrix (Fin b) (Fin a) k) (x : Fin a → k) (r : Fin c ⊕ Fin d) :
    Matrix.toLin' (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        (graphLinear C x) (finSumFinEquiv r) =
      (M *ᵥ Sum.elim x (C *ᵥ x)) r := by
  rw [Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
  apply congrArg (fun z ↦ (M *ᵥ z) r)
  funext s
  cases s <;> simp only [Function.comp_apply, graphLinear_apply_inl,
    graphLinear_apply_inr, Sum.elim_inl, Sum.elim_inr]

/-- Invariance of a graph is the lower-left block equation. -/
theorem graph_invariance_blocks {a b c d : ℕ}
    (M : Matrix (Fin c ⊕ Fin d) (Fin a ⊕ Fin b) k)
    (C : Matrix (Fin b) (Fin a) k) (D : Matrix (Fin d) (Fin c) k)
    (h : ∀ x, Matrix.toLin' (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      (graphLinear C x) ∈ graphSubmodule D) :
    M.toBlocks₂₁ + M.toBlocks₂₂ * C = D * (M.toBlocks₁₁ + M.toBlocks₁₂ * C) := by
  ext r s
  have hx := (mem_graphSubmodule_iff D _).mp (h (Pi.single s 1)) r
  simp only [reindexed_mulVec_graph] at hx
  conv at hx => lhs; rw [← M.fromBlocks_toBlocks]
  conv at hx => rhs; arg 2; intro t; rw [← M.fromBlocks_toBlocks]
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec_single_one] at hx
  simpa only [Matrix.col, Matrix.transpose_apply, Matrix.add_apply, Matrix.mul_apply, Pi.add_apply,
    Matrix.mulVec, dotProduct] using hx

/-- The graph embeddings commute with the arrow maps of the chart. -/
theorem chartMap_comp_graphLinear (x : ChartVar α β → k) (i j : Q) (a : i ⟶ j) :
    (((arrowCoords _ _ k).symm (chartMap x)) i j a).comp
        (graphLinear ((chartPtEquiv x).C i)) =
      (graphLinear ((chartPtEquiv x).C j)).comp
        (Matrix.toLin' ((chartPtEquiv x).A i j a)) := by
  change (Matrix.toLin' ((chartBlock (chartPtEquiv x) i j a).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)).comp (graphLinear _) = _
  simp only [graphLinear, ← Matrix.toLin'_mul]
  congr 1
  rw [Matrix.submatrix_mul_equiv, chartBlock_mul_graph]
  simpa only [Matrix.submatrix_id_id] using
    (Matrix.submatrix_mul (Matrix.fromRows 1 ((chartPtEquiv x).C j))
      ((chartPtEquiv x).A i j a) finSumFinEquiv.symm id id Function.bijective_id)

/-- Every representation in the graph chart has a subrepresentation of dimension `α`. -/
theorem hasSubrepOfDim_chartMap (x : ChartVar α β → k) :
    HasSubrepOfDim ((arrowCoords _ _ k).symm (chartMap x)) α := by
  refine ⟨⟨fun i ↦ graphSubmodule ((chartPtEquiv x).C i), ?_⟩,
    fun i ↦ finrank_graphSubmodule _⟩
  intro i j a y hy
  rcases hy with ⟨z, ⟨u, rfl⟩, rfl⟩
  refine ⟨Matrix.toLin' ((chartPtEquiv x).A i j a) u, ?_⟩
  exact (DFunLike.congr_fun (chartMap_comp_graphLinear x i j a) u).symm

/-- A representation with a subrepresentation in graph position belongs to the chart image. -/
theorem mem_range_chartMap_of_graph (M : CoordRep k Q (fun i ↦ α i + β i))
    (K : Subrep M) (C : ∀ i, Matrix (Fin (β i)) (Fin (α i)) k)
    (hK : ∀ i, K.carrier i = graphSubmodule (C i)) :
    arrowCoords _ _ k M ∈ Set.range (chartMap (α := α) (β := β) (R := k)) := by
  let N := fun i j (a : i ⟶ j) ↦
    (LinearMap.toMatrix' (M i j a)).submatrix finSumFinEquiv finSumFinEquiv
  have hN (i j : Q) (a : i ⟶ j) :
      (N i j a).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        LinearMap.toMatrix' (M i j a) := by
    ext r s
    simp [N]
  have he (i j : Q) (a : i ⟶ j) :
      chartBlock (chartPtOfBlocks C N) i j a = N i j a := by
    apply chartBlock_reconstruct
    apply graph_invariance_blocks
    intro x
    rw [hN, Matrix.toLin'_toMatrix', ← hK j]
    exact K.map_le i j a ⟨graphLinear (C i) x, by rw [hK i]; exact ⟨x, rfl⟩, rfl⟩
  refine ⟨chartPtEquiv.symm (chartPtOfBlocks C N), ?_⟩
  funext t
  change chartBlock (chartPtEquiv (chartPtEquiv.symm (chartPtOfBlocks C N)))
    t.1.1 t.1.2.1 t.1.2.2 (finSumFinEquiv.symm t.2.1) (finSumFinEquiv.symm t.2.2) = _
  rw [Equiv.apply_symm_apply, he]
  exact congrFun (congrFun (hN t.1.1 t.1.2.1 t.1.2.2) t.2.1) t.2.2

end Field

end Quiver.RepSpace
