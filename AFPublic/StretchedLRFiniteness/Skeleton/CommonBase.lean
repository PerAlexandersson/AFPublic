/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CorankOne
public import AFPublic.StretchedLRFiniteness.Skeleton.TestProductSpan
public import AFPublic.Shared.RingTheory.MvPolynomial.IndependentProduct
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Tactic

/-!
# Two based systems have independent first derivatives

The test products in `local-extension-blocks-and-residues` give a
singular determinant at a common base. The split quadratic then
detects independent linear terms from the two systems.
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

theorem lineAt_schofieldPolyRight [Infinite k] (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B Y : CoordRep k Q b) :
    lineAt (arrowCoords b b k B) (arrowCoords b b k Y) (schofieldPolyRight τ A) =
      targetDetLine τ A B Y := by
  apply Polynomial.funext
  intro t
  rw [eval_targetDetLine, ← eval_schofieldPolyRight]
  suffices (Polynomial.evalRingHom t).comp
      (lineAt (arrowCoords b b k B) (arrowCoords b b k Y)).toRingHom =
      eval (arrowCoords b b k (B + t • Y)) by exact DFunLike.congr_fun this _
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [lineAt]
  intro i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Polynomial.coe_evalRingHom,
    RingHom.coe_coe, Function.comp_apply, eval_X]
  erw [map_add, map_smul]
  simp [lineAt, -Polynomial.X_mul_C]

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p) [Algebra ℂ k]

/-- Target polynomials of one test, with complex sources and coefficients
extended to the field of the common base point. -/
@[expose] def testSections (k : Type) [Field k] [Algebra ℂ k] (i : Fin D.count) :
    Set (MvPolynomial (RepVar p.target) k) :=
  Set.range fun U : CoordRep ℂ p.quiver.Vertex (D.dimension i) ↦
    MvPolynomial.map (algebraMap ℂ k) (targetDeterminant (D.test i).indexing U)

private theorem extract_pair {i j : Fin D.count} (hij : i ≠ j)
    (T : ∀ l, CoordRep ℂ p.quiver.Vertex (D.dimension l)) :
    ∃ f ∈ D.testSections k i, ∃ g ∈ D.testSections k j, ∃ r,
      (∏ l, MvPolynomial.map (algebraMap ℂ k)
        (targetDeterminant (D.test l).indexing (T l))) = f * g * r := by
  let R (l : Fin D.count) := MvPolynomial.map (algebraMap ℂ k)
    (targetDeterminant (D.test l).indexing (T l))
  let J := Finset.univ.erase i
  have hj : j ∈ J := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  refine ⟨R i, ⟨T i, rfl⟩, R j, ⟨T j, rfl⟩, ∏ l ∈ J.erase j, R l, ?_⟩
  rw [mul_assoc, Finset.mul_prod_erase J R hj]
  exact (Finset.mul_prod_erase Finset.univ R (Finset.mem_univ i)).symm

variable {i j : Fin D.count} {B : CoordRep k p.quiver.Vertex p.target}
  (hij : i ≠ j)
  (hi : ∀ f ∈ D.testSections k i, eval (arrowCoords p.target p.target k B) f = 0)
  (hj : ∀ g ∈ D.testSections k j, eval (arrowCoords p.target p.target k B) g = 0)

include hij hi hj

/-- Products of two based systems give singularity for every source. -/
theorem singular_of_common_base [Infinite k] (A : CoordRep k p.quiver.Vertex p.source) :
    schofieldDet D.indexing A B = 0 ∧
      ∀ Y, (targetDetLine D.indexing A B Y).coeff 1 = 0 := by
  obtain ⟨hz, hl⟩ := lineAt_span_singular (arrowCoords p.target p.target k B)
    (D.right_mem_product_span A) (by
      rintro _ ⟨T, rfl⟩
      obtain ⟨f, hf, g, hg, r, hr⟩ := D.extract_pair (k := k) hij T
      exact ⟨f, g, r, hi f hf, hj g hg, hr⟩)
  rw [eval_schofieldPolyRight] at hz
  refine ⟨hz, fun Y ↦ ?_⟩
  rw [← lineAt_schofieldPolyRight]
  exact hl _

variable {L : Type} [Field L] [CharZero L] [Algebra ℂ L] [Algebra L k]
  [IsScalarTower ℂ L k] {A : CoordRep k p.quiver.Vertex p.source}
  {ι : Type} [Fintype ι] {d : ι → RepVar p.target}
  (ha : AlgebraicIndependent L (arrowCoords p.source p.source k A))
  (hb : Set.range (arrowCoords p.target p.target k B) ⊆ Set.range (algebraMap L k))
  (hd : AlgebraicIndependent ℂ (arrowCoords p.target p.target k B ∘ d))
  (hc : Fintype.card (RepVar p.target) ≤ Fintype.card ι + 2)
  (h : SubquotientNonneg A B)

include ha hb hd hc h

/-- Even at an arbitrary extension source, the full adjugate vanishes. -/
theorem adjugate_zero_of_common_base [Infinite k] [DecidableEq (AIdx p.source p.target)]
    (U : CoordRep k p.quiver.Vertex p.source) :
    ((diffMatrix U B).submatrix id D.indexing).adjugate = 0 := by
  obtain ⟨hz, hl⟩ := D.singular_of_common_base hij hi hj A
  exact adjugate_zero_forall_source_of_singular D.indexing ha hb hd hc h hz hl U

/-- Two distinct based tests give independent linear forms on a plane of
target directions. The sections are actual test determinants. -/
theorem independent_tests_of_common_base [IsAlgClosed k] :
    let x := arrowCoords p.target p.target k B
    ∃ (y z : RepVar p.target → k), ∃ f ∈ D.testSections k i, ∃ g ∈ D.testSections k j,
      (lineAt x y f).coeff 1 * (lineAt x z g).coeff 1 ≠
        (lineAt x z f).coeff 1 * (lineAt x y g).coeff 1 := by
  obtain ⟨hz, hl⟩ := D.singular_of_common_base hij hi hj A
  obtain ⟨Y, Z, u, hu⟩ :=
    targetDetLine_quadratic_of_singular D.indexing ha hb hd hc h hz hl
  let c := arrowCoords p.target p.target k
  refine ⟨c Y, c Z, exists_independent_product (c B) (c Y) (c Z) hi hj
    (D.right_mem_product_span A) ?_ ?_ ?_ ?_⟩
  · rintro _ ⟨T, rfl⟩
    exact D.extract_pair hij T
  · rw [lineAt_schofieldPolyRight]
    simpa using (hu 1 0).2.2
  · rw [lineAt_schofieldPolyRight]
    simpa using (hu 0 1).2.2
  · erw [← c.map_add Y Z, lineAt_schofieldPolyRight]
    simpa using! (hu 1 1).2.2.trans_ne (by simp)

/-- There is no third based test. Otherwise every spanning product
would have zero quadratic term on the plane detected in corank two. -/
theorem exists_nonvanishing_test_of_common_base [IsAlgClosed k]
    (l : Fin D.count) (hli : l ≠ i) (hlj : l ≠ j) :
    ∃ r ∈ D.testSections k l, eval (arrowCoords p.target p.target k B) r ≠ 0 := by
  by_contra! hzero
  obtain ⟨hz, hl⟩ := D.singular_of_common_base hij hi hj A
  obtain ⟨Y, Z, u, hu⟩ :=
    targetDetLine_quadratic_of_singular D.indexing ha hb hd hc h hz hl
  let c := arrowCoords p.target p.target k
  have hn : (targetDetLine D.indexing A B (Y + Z)).coeff 2 ≠ 0 := by
    simpa using (hu 1 1).2.2.trans_ne (by simp)
  apply hn
  rw [← lineAt_schofieldPolyRight]
  have hp := D.right_mem_product_span A
  clear hn
  generalize schofieldPolyRight D.indexing A = P at hp ⊢
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨T, rfl⟩ := hq
    let R (t : Fin D.count) := MvPolynomial.map (algebraMap ℂ k)
      (targetDeterminant (D.test t).indexing (T t))
    let J := Finset.univ.erase i
    have hj' : j ∈ J := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    have hl' : l ∈ J.erase j :=
      Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩⟩
    have hr : eval (c B) (∏ t ∈ J.erase j, R t) = 0 := by
      rw [← Finset.mul_prod_erase _ R hl', map_mul, hzero _ ⟨T l, rfl⟩, zero_mul]
    have he : ∏ t, R t = R i * R j * ∏ t ∈ J.erase j, R t := by
      rw [mul_assoc, Finset.mul_prod_erase J R hj']
      exact (Finset.mul_prod_erase Finset.univ R (Finset.mem_univ i)).symm
    change (lineAt (c B) (c (Y + Z)) (∏ t, R t)).coeff 2 = 0
    rw [he, (lineAt_product_jet _ _ (R i) (R j) _
      (hi _ ⟨T i, rfl⟩) (hj _ ⟨T j, rfl⟩)).2.2, hr, mul_zero]
  | zero => simp
  | add q r _ _ hq hr => rw [map_add, Polynomial.coeff_add, hq, hr, add_zero]
  | smul a q _ hq =>
    rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hq, mul_zero]

end TestDecomposition

end StretchedLRFiniteness.Skeleton
