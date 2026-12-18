/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import Mathlib.Algebra.Ring.Subring.Basic

/-! # Recovering graph chart coordinates over a subring -/

public section

namespace Quiver.RepSpace

universe v w

/-- If the ambient arrow matrices and the graph maps are defined over a subring,
then the three upper blocks in graph coordinates are defined over it as well. -/
theorem chartCoords_mem_subring {Q : Type v} [Quiver.{w} Q] {a b : Q → ℕ}
    {N : Type*} [CommRing N] (A : Subring N) (x : ChartVar a b → N)
    (hmap : ∀ j, chartMap x j ∈ A) (hC : ∀ i : VIdx a b, x (.inl i) ∈ A) :
    ∀ j, x j ∈ A := by
  let p := chartPtEquiv x
  have hblock (i j : Q) (e : i ⟶ j) (r : Fin (a j) ⊕ Fin (b j))
      (s : Fin (a i) ⊕ Fin (b i)) : chartBlock p i j e r s ∈ A := by
    simpa only [chartMap, flattenBlocks, Equiv.symm_apply_apply, p] using
      hmap ⟨⟨i, j, e⟩, finSumFinEquiv r, finSumFinEquiv s⟩
  have hc (i : Q) (r : Fin (b i)) (s : Fin (a i)) : p.C i r s ∈ A := hC ⟨i, r, s⟩
  have hX (i j : Q) (e : i ⟶ j) (r : Fin (a j)) (s : Fin (b i)) : p.X i j e r s ∈ A :=
    hblock i j e (.inl r) (.inr s)
  have hA (i j : Q) (e : i ⟶ j) (r : Fin (a j)) (s : Fin (a i)) : p.A i j e r s ∈ A := by
    have h₁ : (p.A i j e - p.X i j e * p.C i) r s ∈ A := hblock i j e (.inl r) (.inl s)
    have h₂ : (p.X i j e * p.C i) r s ∈ A := by
      rw [Matrix.mul_apply]
      exact A.sum_mem fun t _ ↦ A.mul_mem (hX i j e r t) (hc i t s)
    simpa only [Matrix.sub_apply, sub_add_cancel] using A.add_mem h₁ h₂
  have hB (i j : Q) (e : i ⟶ j) (r : Fin (b j)) (s : Fin (b i)) : p.B i j e r s ∈ A := by
    have h₁ : (p.B i j e + p.C j * p.X i j e) r s ∈ A := hblock i j e (.inr r) (.inr s)
    have h₂ : (p.C j * p.X i j e) r s ∈ A := by
      rw [Matrix.mul_apply]
      exact A.sum_mem fun t _ ↦ A.mul_mem (hc j r t) (hX i j e t s)
    simpa only [Matrix.add_apply, add_sub_cancel_right] using A.sub_mem h₁ h₂
  rintro (t | (⟨⟨i, j, e⟩, r, s⟩ | (⟨⟨i, j, e⟩, r, s⟩ | ⟨⟨i, j, e⟩, r, s⟩)))
  · exact hC t
  · exact hA i j e r s
  · exact hB i j e r s
  · exact hX i j e r s

end Quiver.RepSpace
