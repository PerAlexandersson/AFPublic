/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.FiniteType

import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Choose
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianModPrime

/-! # A derivation detecting a transcendental coordinate -/

public section

namespace Derivation

/-- A transcendental element of a finite-type domain admits a derivation on the domain
whose value on that element is nonzero. -/
theorem nonzero_coordinate {K A : Type} [Field K] [CharZero K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (t : A) (ht : Transcendental K t) :
    ∃ D : Derivation K A A, D t ≠ 0 := by
  let F := FractionRing A
  let f := algebraMap A F
  have hinj : Function.Injective f := IsFractionRing.injective A F
  have htF : Transcendental K (f t) := (transcendental_algebraMap_iff (R := K) hinj).mpr ht
  have hi : AlgebraicIndependent K (fun _ : Unit ↦ f t) :=
    (algebraicIndependent_singleton_iff ()).mpr htF
  obtain ⟨Y, hY⟩ := exists_derivation_apply_eq_single hi ()
  have hYt : Y (f t) = 1 := by simpa using hY ()
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K A›.out
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun i : s ↦ Y (f (i : A)))
  let d : Derivation K F F := f (b : A) • Y
  have hmem (x : A) (hx : x ∈ Algebra.adjoin K (s : Set A)) :
      IsLocalization.IsInteger A (d (f x)) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      change IsLocalization.IsInteger A (f (b : A) * Y (f x))
      simpa only [Algebra.smul_def] using hb ⟨x, hx⟩
    | algebraMap a =>
      change IsLocalization.IsInteger A (d (algebraMap A F (algebraMap K A a)))
      rw [← IsScalarTower.algebraMap_apply K A F, d.map_algebraMap]
      exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact IsLocalization.isInteger_add hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul]
      exact IsLocalization.isInteger_add (IsLocalization.isInteger_mul ⟨x, rfl⟩ hy)
        (IsLocalization.isInteger_mul ⟨y, rfl⟩ hx)
  have hlift (x : A) : ∃ a : A, f a = d (f x) := hmem x (by rw [hs]; exact Algebra.mem_top)
  choose a ha using hlift
  have hsmul (c : K) (x : A) : f (c • x) = c • f x :=
    LinearMap.map_smul (IsScalarTower.toAlgHom K A F).toLinearMap c x
  let D : Derivation K A A :=
    { toFun := a
      map_add' := fun x y ↦ hinj (by simp only [map_add, ha])
      map_smul' := fun c x ↦ hinj (by simp only [RingHom.id_apply, ha, hsmul, d.map_smul])
      map_one_eq_zero' := hinj (by
        change f (a 1) = f 0
        rw [ha, map_one, d.map_one_eq_zero, map_zero])
      leibniz' := fun x y ↦ hinj (by
        change f (a (x * y)) = f (x * a y + y * a x)
        simp only [map_add, map_mul, ha, d.leibniz, smul_eq_mul]) }
  refine ⟨D, fun h ↦ ?_⟩
  change a t = 0 at h
  have hz : d (f t) = 0 := by rw [← ha t, h, map_zero]
  change f (b : A) * Y (f t) = 0 at hz
  rw [hYt, mul_one] at hz
  exact nonZeroDivisors.coe_ne_zero b (hinj (hz.trans (map_zero f).symm))

end Derivation
