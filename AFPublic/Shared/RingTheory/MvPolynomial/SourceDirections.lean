/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.CoordinateMinor
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RingTheory.MvPolynomial.GenericSpecialization
import Mathlib.Tactic

/-!
# First variations at two independent sources

The common-base calculation in `local-extension-blocks-and-residues`
first supplies special sources at which two linear terms are independent.
A nonzero coordinate minor persists at a jointly independent pair of
sources over the field of the target point.
-/

public section

noncomputable section

namespace MvPolynomial

variable {L k σ α β : Type} [Field L] [Field k] [Algebra L k]

/-- Specialize the first block of variables of an integral polynomial. -/
abbrev sourceSection (p : MvPolynomial (α ⊕ σ) ℤ) (u : α → k) : MvPolynomial σ k :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun i ↦ C (u i)) X) p

private theorem lineAt_section (p : MvPolynomial (α ⊕ σ) ℤ) (x v : σ → k) (u : α → k) :
    lineAt x v (sourceSection p u) =
      aeval (Sum.elim (fun i ↦ Polynomial.C (u i))
        (fun j ↦ Polynomial.C (x j) + Polynomial.X * Polynomial.C (v j))) p := by
  change (lineAt x v).toRingHom _ = _
  rw [sourceSection, map_eval₂Hom]
  congr 1
  ext i
  · simp
  · cases i <;> simp [lineAt]

private theorem coordinate_polynomial [DecidableEq σ] (p : MvPolynomial (α ⊕ σ) ℤ)
    (x : σ → k) (hx : Set.range x ⊆ Set.range (algebraMap L k)) (i : σ) :
    ∃ r : MvPolynomial α L, ∀ u : α → k,
      aeval u r = (lineAt x (Pi.single i 1) (sourceSection p u)).coeff 1 := by
  choose t ht using fun j ↦ hx (Set.mem_range_self j)
  obtain ⟨q, hq⟩ := exists_line_coeff_polynomial (k := k) t (Pi.single i 1) p 1
  refine ⟨q, fun u ↦ ?_⟩
  have he (j : σ) : algebraMap L k ((Pi.single i 1 : σ → L) j) =
      (Pi.single i 1 : σ → k) j := by
    by_cases h : j = i <;> simp [h]
  rw [hq, lineAt_section]
  simp only [ht, he]

private theorem minor_transfer (a b : MvPolynomial α L) (c d : MvPolynomial β L)
    {u u₀ : α → k} {v v₀ : β → k} (h : AlgebraicIndependent L (Sum.elim u v))
    (hne : aeval u₀ a * aeval v₀ d ≠ aeval u₀ b * aeval v₀ c) :
    aeval u a * aeval v d ≠ aeval u b * aeval v c := by
  let P := rename Sum.inl a * rename Sum.inr d - rename Sum.inl b * rename Sum.inr c
  have he (x : α → k) (y : β → k) :
      aeval (Sum.elim x y) P = aeval x a * aeval y d - aeval x b * aeval y c := by
    simp [P, aeval_rename, Function.comp_def]
  intro hz
  have hp : P = 0 := (algebraicIndependent_iff_injective_aeval.mp h)
    (by rw [he, hz, sub_self, map_zero])
  apply hne
  rw [← sub_eq_zero, ← he, hp, map_zero]

/-- A nonzero minor at one pair of sources gives a nonzero coordinate
minor at every jointly independent pair over the target field. -/
theorem exists_minor_at_independent_sources [Finite σ]
    (p : MvPolynomial (α ⊕ σ) ℤ) (q : MvPolynomial (β ⊕ σ) ℤ)
    (x y z : σ → k) (hx : Set.range x ⊆ Set.range (algebraMap L k))
    {u u₀ : α → k} {v v₀ : β → k} (h : AlgebraicIndependent L (Sum.elim u v))
    (hi : (lineAt x y (sourceSection p u₀)).coeff 1 * (lineAt x z (sourceSection q v₀)).coeff 1 ≠
      (lineAt x z (sourceSection p u₀)).coeff 1 * (lineAt x y (sourceSection q v₀)).coeff 1) :
    ∃ y z : σ → k,
      (lineAt x y (sourceSection p u)).coeff 1 * (lineAt x z (sourceSection q v)).coeff 1 ≠
      (lineAt x z (sourceSection p u)).coeff 1 * (lineAt x y (sourceSection q v)).coeff 1 := by
  classical
  obtain ⟨i, j, hij⟩ := exists_lineAt_minor x y z hi
  obtain ⟨a, ha⟩ := coordinate_polynomial p x hx i
  obtain ⟨b, hb⟩ := coordinate_polynomial p x hx j
  obtain ⟨c, hc⟩ := coordinate_polynomial q x hx i
  obtain ⟨d, hd⟩ := coordinate_polynomial q x hx j
  refine ⟨Pi.single i 1, Pi.single j 1, ?_⟩
  rw [← ha, ← hb, ← hc, ← hd] at hij ⊢
  exact minor_transfer a b c d h hij

end MvPolynomial
