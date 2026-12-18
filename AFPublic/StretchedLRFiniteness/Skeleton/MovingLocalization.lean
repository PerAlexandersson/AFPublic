/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic

/-!
# Evaluation over a moving support prime

In `local-extension-blocks-and-residues`, a target-dominating prime lets
us invert all nonzero target polynomials. We retain the quotient by the
two equations, so the surviving numerator need not have nonzero value
in a residue field.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver.RepSpace MvPolynomial
open scoped nonZeroDivisors

/-- A nonzero local numerator gives a ring-valued test over the rational
target field. The source coordinates are specialized to the prescribed tuple. -/
theorem exists_moving_evaluation {p : Pair} {F α : Type} [Field F] [Algebra ℂ F]
    (P : Ideal (MvPolynomial (RepVar p.target) F)) [P.IsPrime]
    (hd : ∀ a : MvPolynomial (RepVar p.target) ℂ, map (algebraMap ℂ F) a ∈ P → a = 0)
    (f g h : MvPolynomial (RepVar p.target) F)
    (hh : ∀ r, r * h ∈ Ideal.span {f, g} → r ∈ P) (u : α → F) :
    ∃ (R : Type) (_ : CommRing R) (ρ : MvPolynomial (RepVar p.target) F →+* R)
      (φ : MvPolynomial α (TargetFunctionField p.target) →+* R),
      ρ f = 0 ∧ ρ g = 0 ∧ ρ h ≠ 0 ∧
      (∀ a : MvPolynomial (RepVar p.target) ℂ,
        φ (C (algebraMap (MvPolynomial (RepVar p.target) ℂ) _ a)) = ρ (map (algebraMap ℂ F) a)) ∧
      ∀ l, φ (X l) = ρ (C (u l)) := by
  let A := MvPolynomial (RepVar p.target) F
  let T := MvPolynomial (RepVar p.target) ℂ
  let S := Localization.AtPrime P
  let J := (Ideal.span {f, g} : Ideal A).map (algebraMap A S)
  let R := S ⧸ J
  let ρ := (Ideal.Quotient.mk J).comp (algebraMap A S)
  have he (a : A) : ρ a = 0 ↔ ∃ r ∈ P.primeCompl, r * a ∈ Ideal.span {f, g} := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S _ _
  let ψ := ρ.comp (map (σ := RepVar p.target) (algebraMap ℂ F))
  have hu (a : T⁰) : IsUnit (ψ a) := by
    have hnot : map (algebraMap ℂ F) a.val ∉ P :=
      fun ha ↦ nonZeroDivisors.ne_zero a.property (hd _ ha)
    exact (IsLocalization.map_units S (⟨_, hnot⟩ : P.primeCompl)).map (Ideal.Quotient.mk J)
  let ι : TargetFunctionField p.target →+* R := IsLocalization.lift hu
  let φ := eval₂Hom ι (fun i ↦ ρ (C (u i)))
  refine ⟨R, inferInstance, ρ, φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (he _).mpr ⟨1, one_mem _, by rw [one_mul]; exact Ideal.subset_span (by simp)⟩
  · exact (he _).mpr ⟨1, one_mem _, by rw [one_mul]; exact Ideal.subset_span (by simp)⟩
  · intro hz
    obtain ⟨r, hr, hmem⟩ := (he _).mp hz
    exact hr (hh r hmem)
  · intro a
    rw [eval₂Hom_C]
    exact IsLocalization.lift_eq hu a
  · intro i
    simp [φ]

end StretchedLRFiniteness.Skeleton.TestDecomposition
