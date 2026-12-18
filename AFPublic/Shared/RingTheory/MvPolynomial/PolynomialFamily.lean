/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
# Vector-valued polynomial families

A family is polynomial if each linear functional gives a polynomial.
Bilinear operations preserve this property when the first input space
is finite-dimensional.
-/

public section

namespace MvPolynomial

variable {k β U V W : Type} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Polynomiality tested against scalar coordinates. -/
@[expose] def IsPolynomialFamily (f : (β → k) → U) : Prop :=
  ∀ l : U →ₗ[k] k, ∃ p : MvPolynomial β k, ∀ x, eval x p = l (f x)

namespace IsPolynomialFamily

variable {f g : (β → k) → U}

theorem const (u : U) : IsPolynomialFamily (fun _ : β → k => u) :=
  fun l => ⟨C (l u), fun _ => eval_C _⟩

theorem linear [Finite β] (L : (β → k) →ₗ[k] U) : IsPolynomialFamily L := by
  classical
  let _ := Fintype.ofFinite β
  intro l
  refine ⟨∑ i, X i * C (l (L (Pi.single i 1))), fun x => ?_⟩
  have he : ∑ i, x i • (Pi.single i 1 : β → k) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← he]
  simp

theorem add (hf : IsPolynomialFamily f) (hg : IsPolynomialFamily g) :
    IsPolynomialFamily (fun x => f x + g x) := by
  intro l
  obtain ⟨p, hp⟩ := hf l
  obtain ⟨q, hq⟩ := hg l
  exact ⟨p + q, fun x => by rw [map_add, hp, hq, map_add]⟩

theorem sub (hf : IsPolynomialFamily f) (hg : IsPolynomialFamily g) :
    IsPolynomialFamily (fun x => f x - g x) := by
  intro l
  obtain ⟨p, hp⟩ := hf l
  obtain ⟨q, hq⟩ := hg l
  exact ⟨p - q, fun x => by rw [map_sub, hp, hq, map_sub]⟩

theorem bilinear [FiniteDimensional k U] {h : (β → k) → V}
    (hf : IsPolynomialFamily f) (hh : IsPolynomialFamily h)
    (B : U →ₗ[k] V →ₗ[k] W) : IsPolynomialFamily (fun x => B (f x) (h x)) := by
  let b := Module.finBasis k U
  intro l
  choose p hp using fun i => hf (b.coord i)
  choose q hq using fun i => hh (l.comp (B (b i)))
  refine ⟨∑ i, p i * q i, fun x => ?_⟩
  change _ = l (B (f x) (h x))
  conv_rhs => rw [← b.sum_repr (f x)]
  simp only [map_sum, map_mul, hp, hq, LinearMap.comp_apply, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]

end IsPolynomialFamily
end MvPolynomial
