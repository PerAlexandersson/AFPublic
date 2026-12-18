/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.InjectiveCokernelComparison
public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Exact polynomial Hom rows for a free source

## Main declarations

* `scalarHomDifferential`
* `scalarHomPost0_exact`
* `scalarHomPost1_exact`
* `scalarHomKernelCokernelComparison`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {R : Type*} [CommRing R] [Algebra k R]
variable (a : Q → ℕ) (V : Q → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- Vertex Hom cochains with a free source and scalar-extended target. -/
abbrev ScalarHomC0 := ∀ i, Fin (a i) → R ⊗[k] V i

/-- Arrow Hom cochains with the same free source. -/
abbrev ScalarHomC1 := ∀ i j, (i ⟶ j) → Fin (a i) → R ⊗[k] V j

variable {a V}

/-- The actual Hom differential for an R-valued source and a scalar-extended target. -/
def scalarHomDifferential
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    (B : RepSpace k Q V) : ScalarHomC0 (k := k) (R := R) a V →ₗ[R]
      ScalarHomC1 (k := k) (R := R) a V where
  toFun f i j e c := (B i j e).baseChange R (f i c) - ∑ r, A i j e r c • f j r
  map_add' f g := by
    funext i j e c
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' t f := by
    funext i j e c
    simp only [Pi.smul_apply, map_smul, smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ smul_comm _ _ _

variable {W : Q → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Scalar-extended postcomposition on vertex cochains. -/
def scalarHomPost0 (f : ∀ i, V i →ₗ[k] W i) :
    ScalarHomC0 (k := k) (R := R) a V →ₗ[R] ScalarHomC0 (k := k) (R := R) a W where
  toFun x i c := (f i).baseChange R (x i c)
  map_add' x y := by funext i c; exact map_add _ _ _
  map_smul' t x := by funext i c; exact ((f i).baseChange R).map_smul t (x i c)

/-- Scalar-extended postcomposition on arrow cochains. -/
def scalarHomPost1 (f : ∀ i, V i →ₗ[k] W i) :
    ScalarHomC1 (k := k) (R := R) a V →ₗ[R] ScalarHomC1 (k := k) (R := R) a W where
  toFun x i j e c := (f j).baseChange R (x i j e c)
  map_add' x y := by funext i j e c; exact map_add _ _ _
  map_smul' t x := by funext i j e c; exact ((f j).baseChange R).map_smul t (x i j e c)

/-- Naturality of the actual polynomial Hom differential. -/
theorem scalarHomDifferential_natural
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    {B : RepSpace k Q V} {C : RepSpace k Q W} (f : homSpace B C) :
    (scalarHomPost1 f.val).comp (scalarHomDifferential A B) =
      (scalarHomDifferential A C).comp (scalarHomPost0 f.val) := by
  have hn (i j : Q) (e : i ⟶ j) :
      ((C i j e).baseChange R).comp ((f.val i).baseChange R) =
        ((f.val j).baseChange R).comp ((B i j e).baseChange R) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      (mem_homSpace B C f.val).mp f.property i j e]
  ext x i j e c
  change (f.val j).baseChange R (_ - _) = _ - _
  rw [map_sub, map_sum]
  simp_rw [map_smul]
  exact congrArg (· - ∑ r, A i j e r c • (f.val j).baseChange R (x j r))
    (LinearMap.congr_fun (hn i j e) (x i c)).symm

/-- Exactness survives scalar extension of a row of vector spaces. -/
theorem scalar_extension_exact {X Y Z : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] (f : X →ₗ[k] Y) (g : Y →ₗ[k] Z)
    (h : Function.Exact f g) : Function.Exact (f.baseChange R) (g.baseChange R) := by
  simpa only [LinearMap.baseChange_eq_lTensor] using Module.Flat.lTensor_exact R h

/-- Products preserve exact rows, including dependent products and empty index sets. -/
theorem function_pi_exact {ι : Type*} {X Y Z : ι → Type*} [∀ i, Zero (Z i)]
    (f : ∀ i, X i → Y i) (g : ∀ i, Y i → Z i) (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (fun (x : ∀ i, X i) i ↦ f i (x i))
      (fun (y : ∀ i, Y i) i ↦ g i (y i)) := by
  intro y
  constructor
  · intro hy
    have hx (i : ι) : ∃ x, f i x = y i := (h i (y i)).mp (congrFun hy i)
    choose x hx using hx
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun i ↦ (h i).apply_apply_eq_zero (x i)

variable {U : Q → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

omit [Quiver Q] in
/-- The polynomial vertex Hom row is exact for every actual exact target row. -/
theorem scalarHomPost0_exact (f : ∀ i, U i →ₗ[k] V i) (g : ∀ i, V i →ₗ[k] W i)
    (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (scalarHomPost0 (R := R) (a := a) f) (scalarHomPost0 g) :=
  function_pi_exact _ _ fun i ↦ function_pi_exact _ _ fun _ ↦
    scalar_extension_exact _ _ (h i)

/-- The polynomial arrow Hom row is exact for the same actual target row. -/
theorem scalarHomPost1_exact (f : ∀ i, U i →ₗ[k] V i) (g : ∀ i, V i →ₗ[k] W i)
    (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (scalarHomPost1 (R := R) (a := a) f) (scalarHomPost1 g) :=
  function_pi_exact _ _ fun _ ↦ function_pi_exact _ _ fun j ↦
    function_pi_exact _ _ fun _ ↦ function_pi_exact _ _ fun _ ↦
      scalar_extension_exact _ _ (h j)

omit [Quiver Q] in
/-- The right vertex Hom map remains surjective, because the universal source is free. -/
theorem scalarHomPost0_surjective (g : ∀ i, V i →ₗ[k] W i)
    (h : ∀ i, Function.Surjective (g i)) :
    Function.Surjective (scalarHomPost0 (R := R) (a := a) g) := by
  intro y
  have hx (i : Q) (c : Fin (a i)) : ∃ x, (g i).baseChange R x = y i c :=
    (g i).baseChange_surjective R (h i) (y i c)
  choose x hx using hx
  exact ⟨x, funext fun i ↦ funext (hx i)⟩

/-- The left arrow Hom map remains injective by flatness over the coefficient field. -/
theorem scalarHomPost1_injective (f : ∀ i, U i →ₗ[k] V i)
    (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (scalarHomPost1 (R := R) (a := a) f) := by
  have hi (i : Q) : Function.Injective ((f i).baseChange R) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using
      Module.Flat.lTensor_preserves_injective_linearMap (M := R) (f i) (h i)
  intro x y he
  funext i j e c
  exact hi j (congrFun (congrFun (congrFun (congrFun he i) j) e) c)

/-- The missing homological fact: the polynomial Hom complex of a target short exact row
has the snake-lemma cokernel comparison, with the actual quiver differential and source.
Only surjectivity of the middle universal differential is required in addition to the row. -/
def scalarHomKernelCokernelComparison
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) R)
    {B : RepSpace k Q U} {I : RepSpace k Q V} {J : RepSpace k Q W}
    (i : homSpace B I) (g : homSpace I J)
    (he : ∀ x, Function.Exact (i.val x) (g.val x))
    (hi : ∀ x, Function.Injective (i.val x)) (hg : ∀ x, Function.Surjective (g.val x))
    (hd : Function.Surjective (scalarHomDifferential A I)) :
    (LinearMap.ker (scalarHomDifferential A J) ⧸ LinearMap.range
      (differentialKernelMap (scalarHomDifferential A I) (scalarHomDifferential A J)
        (scalarHomPost0 g.val) (scalarHomPost1 g.val) (scalarHomDifferential_natural A g))) ≃ₗ[R]
      (ScalarHomC1 (k := k) (R := R) a U ⧸ LinearMap.range (scalarHomDifferential A B)) :=
  injectiveCokernelComparison _ _ _ _ _ (scalarHomPost0_exact i.val g.val he)
    _ _ (scalarHomPost1_exact i.val g.val he) (scalarHomDifferential_natural A i)
    (scalarHomDifferential_natural A g) (scalarHomPost0_surjective g.val hg)
    (scalarHomPost1_injective i.val hi) hd

end Quiver.RepSpace.Spanning
