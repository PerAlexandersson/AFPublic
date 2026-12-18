/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.Galois.OrbitSpan
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Extracting coefficients from the full automorphism orbit -/

public section

namespace LinearIndependent

/-- The orbit rows of an independent family span the coordinate space when the full
automorphism group fixes only base scalars. -/
theorem orbit_rows {k K ι : Type} [Field k] [Field K] [Algebra k K] [Finite ι]
    {a : ι → K} (ha : LinearIndependent k a)
    (hf : ∀ x : K, (∀ σ : K ≃ₐ[k] K, σ x = x) → x ∈ Set.range (algebraMap k K)) :
    Submodule.span K (Set.range (fun σ : K ≃ₐ[k] K ↦ fun i ↦ σ (a i))) = ⊤ := by
  simpa only [Subgroup.coe_top, Set.image_univ] using
    IsGalois.span_orbit_eq_top (⊤ : Subgroup (K ≃ₐ[k] K))
      (fun x hx ↦ hf x fun σ ↦ hx σ (Subgroup.mem_top σ)) ha

/-- If every conjugate sum lies in a submodule, each of its vector coefficients lies there. -/
theorem mem_of_orbit_rows {k K ι W : Type} [Field k] [Field K] [Algebra k K]
    [Fintype ι] [AddCommGroup W] [Module K W] {a : ι → K} (ha : LinearIndependent k a)
    (hf : ∀ x : K, (∀ σ : K ≃ₐ[k] K, σ x = x) → x ∈ Set.range (algebraMap k K))
    (P : Submodule K W) (w : ι → W)
    (hw : ∀ σ : K ≃ₐ[k] K, (∑ i, σ (a i) • w i) ∈ P) (i : ι) : w i ∈ P := by
  classical
  let S := Submodule.span K (Set.range (fun σ : K ≃ₐ[k] K ↦ fun j ↦ σ (a j)))
  let f := Fintype.linearCombination K w
  have hle : S ≤ P.comap f := Submodule.span_le.mpr <| by
    rintro _ ⟨σ, rfl⟩
    exact hw σ
  have hm : Pi.single i (1 : K) ∈ S := by
    rw [show S = ⊤ from ha.orbit_rows hf]
    exact Submodule.mem_top
  have hi : f (Pi.single i 1) ∈ P := hle hm
  simpa only [f, Fintype.linearCombination_apply_single, one_smul] using hi

end LinearIndependent
