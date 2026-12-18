/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.StretchedLRFiniteness.Skeleton.TestFixedDivisor
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.ByContra

/-!
# A complement with relatively prime determinant

Every other test can be chosen to avoid the irreducible divisors of a fixed
nonzero target polynomial. Their direct sum gives the required complement.
-/

namespace Quiver.RepSpace.Reduction

open MvPolynomial

/-- Source direct sums multiply the target Schofield polynomials up to a unit. -/
public theorem schofieldPolyRight_coordProd_associated {k Q : Type} [Field k] [Infinite k]
    [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {a c b : Q → ℕ}
    (τ : AIdx (a + c) b ≃ VIdx (a + c) b) (τ₁ : AIdx a b ≃ VIdx a b)
    (τ₂ : AIdx c b ≃ VIdx c b) (U : CoordRep k Q a) (V : CoordRep k Q c) :
    Associated (schofieldPolyRight τ (coordProd U V))
      (schofieldPolyRight τ₁ U * schofieldPolyRight τ₂ V) := by
  obtain ⟨ε, hε⟩ := schofieldDet_prod_left (k := k) τ τ₁ τ₂
  have he : schofieldPolyRight τ (coordProd U V) =
      ε • (schofieldPolyRight τ₁ U * schofieldPolyRight τ₂ V) := by
    apply MvPolynomial.funext
    intro x
    let B : CoordRep k Q b := (arrowCoords b b k).symm x
    have hx : arrowCoords b b k B = x := LinearEquiv.apply_symm_apply _ _
    rw [← hx]
    simpa only [Units.smul_def, map_zsmul, map_mul, eval_schofieldPolyRight] using hε U V B
  rw [he, Units.smul_def, zsmul_eq_mul]
  exact (associated_unit_mul_right _ _ (ε.isUnit.map (Int.castRingHom _))).symm

end Quiver.RepSpace.Reduction

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p)

private theorem generically_relPrime_test (hp : p.IsReduced) (i : Fin D.count)
    (f : MvPolynomial (RepVar p.target) ℂ) (hf : f ≠ 0) :
    Generically ℂ fun x : RepVar (D.dimension i) → ℂ ↦
      IsRelPrime (targetDeterminant (D.test i).indexing ((arrowCoords _ _ ℂ).symm x)) f := by
  let τ := (D.test i).indexing
  have hprime (q : MvPolynomial (RepVar p.target) ℂ) (hq : Irreducible q) :
      Generically ℂ fun x : RepVar (D.dimension i) → ℂ ↦
        IsRelPrime (targetDeterminant τ ((arrowCoords _ _ ℂ).symm x)) q := by
    obtain ⟨A, hA⟩ := D.exists_test_not_dvd hp i hq
    have hb : ∃ y : RepVar p.target → ℂ, eval y q = 0 ∧
        eval y (targetDeterminant τ A) ≠ 0 := by
      by_contra! h
      exact hA (dvd_of_forall_eval_eq_zero hq h)
    obtain ⟨y, hy, hv⟩ := hb
    let B : CoordRep ℂ p.quiver.Vertex p.target := (arrowCoords _ _ ℂ).symm y
    have hy' : arrowCoords p.target p.target ℂ B = y := LinearEquiv.apply_symm_apply _ _
    have he (U : CoordRep ℂ p.quiver.Vertex (D.dimension i)) :
        eval (arrowCoords _ _ ℂ U) (schofieldPolyLeft τ B) =
          eval y (targetDeterminant τ U) := by
      rw [eval_schofieldPolyLeft, ← hy']
      exact (eval_schofieldPolyRight τ U B).symm
    refine ⟨schofieldPolyLeft τ B, ?_, ?_⟩
    · intro hz
      exact hv ((he A).symm.trans (by rw [hz, map_zero]))
    · intro x hx
      let U : CoordRep ℂ p.quiver.Vertex (D.dimension i) := (arrowCoords _ _ ℂ).symm x
      apply IsRelPrime.symm
      apply hq.isRelPrime_iff_not_dvd.mpr
      intro hd
      have h := map_dvd (eval y) hd
      rw [hy, zero_dvd_iff, ← he U, show arrowCoords _ _ ℂ U = x from
        LinearEquiv.apply_symm_apply _ _] at h
      exact hx h
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit f hu => exact Generically.of_forall fun _ ↦ hu.isRelPrime_right
  | mul f q hf' hq ih =>
    exact ((hprime q hq).and (ih hf')).mono fun _ h ↦ IsRelPrime.mul_right h.1 h.2

private theorem coprime_sum (f : MvPolynomial (RepVar p.target) ℂ) (s : Finset (Fin D.count))
    (hs : ∀ l ∈ s, ∃ U : CoordRep ℂ p.quiver.Vertex (D.dimension l),
      schofieldPolyRight (D.test l).indexing U ≠ 0 ∧
      IsRelPrime (schofieldPolyRight (D.test l).indexing U) f) :
    let c := ∑ l ∈ s, D.dimension l
    ∃ (τ : AIdx c p.target ≃ VIdx c p.target) (W : CoordRep ℂ p.quiver.Vertex c),
      schofieldPolyRight τ W ≠ 0 ∧ IsRelPrime (schofieldPolyRight τ W) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : IsEmpty (AIdx 0 p.target) := ⟨fun a ↦ Fin.elim0 a.2.2⟩
    have : IsEmpty (VIdx 0 p.target) := ⟨fun a ↦ Fin.elim0 a.2.2⟩
    let τ := Equiv.equivOfIsEmpty (AIdx 0 p.target) (VIdx 0 p.target)
    have hτ : schofieldPolyRight τ (0 : CoordRep ℂ p.quiver.Vertex 0) = 1 := by
      apply MvPolynomial.funext
      intro x
      let B : CoordRep ℂ p.quiver.Vertex p.target := (arrowCoords _ _ ℂ).symm x
      have hx : arrowCoords _ _ ℂ B = x := LinearEquiv.apply_symm_apply _ _
      rw [← hx, eval_schofieldPolyRight, schofieldDet, Matrix.det_isEmpty, map_one]
    refine ⟨τ, 0, hτ.trans_ne one_ne_zero, ?_⟩
    rw [hτ]
    exact isRelPrime_one_left
  | @insert l s hl ih =>
    obtain ⟨U, hU, hUf⟩ := hs l (Finset.mem_insert_self _ _)
    obtain ⟨τ, V, hV, hVf⟩ := ih (fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
    let c := ∑ m ∈ s, D.dimension m
    let e := (arrowSumLeftEquiv (D.dimension l) c p.target).trans
      ((Equiv.sumCongr (D.test l).indexing τ).trans
        (vertexSumLeftEquiv (D.dimension l) c p.target).symm)
    rw [Finset.sum_insert hl]
    have ha := schofieldPolyRight_coordProd_associated e (D.test l).indexing τ U V
    exact ⟨e, coordProd U V, ha.ne_zero_iff.mpr (mul_ne_zero hU hV),
      ha.isRelPrime_iff_left.mpr (IsRelPrime.mul_left hUf hVf)⟩

/-- The other test dimensions have a direct-sum complement whose target determinant
is nonzero and relatively prime to the given polynomial. -/
public theorem exists_coprime_complement (hp : p.IsReduced) (i : Fin D.count)
    (f : MvPolynomial (RepVar p.target) ℂ) (hf : f ≠ 0) :
    ∃ (c : p.quiver.Vertex → ℕ) (τ : AIdx c p.target ≃ VIdx c p.target)
      (W : CoordRep ℂ p.quiver.Vertex c), D.dimension i + c = p.source ∧
        schofieldPolyRight τ W ≠ 0 ∧ IsRelPrime (schofieldPolyRight τ W) f := by
  let s := Finset.univ.erase i
  have hs (l : Fin D.count) (_ : l ∈ s) : ∃ U : CoordRep ℂ p.quiver.Vertex (D.dimension l),
      schofieldPolyRight (D.test l).indexing U ≠ 0 ∧
      IsRelPrime (schofieldPolyRight (D.test l).indexing U) f := by
    obtain ⟨x, hx, hr⟩ := ((D.target_integral l).and
      (D.generically_relPrime_test hp l f hf)).exists_point
    exact ⟨(arrowCoords _ _ ℂ).symm x, hx.ne_zero, hr⟩
  obtain ⟨τ, W, hW, hrel⟩ := D.coprime_sum f s hs
  refine ⟨_, τ, W, ?_, hW, hrel⟩
  change D.dimension i + ∑ l ∈ Finset.univ.erase i, D.dimension l = p.source
  rw [Finset.add_sum_erase Finset.univ D.dimension (Finset.mem_univ _)]
  funext v
  rw [Finset.sum_apply]
  exact D.dimension_sum v

end StretchedLRFiniteness.Skeleton.TestDecomposition
