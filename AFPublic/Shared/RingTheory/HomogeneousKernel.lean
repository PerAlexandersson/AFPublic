/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-! # Lifting ideals to a homogeneous polynomial presentation -/

public section

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exists_homogeneous_preimage {R σ : Type} [CommRing R]
    (π : MvPolynomial (Option σ) R →ₐ[R] MvPolynomial σ R) (h₀ : π (X none) = 1)
    (hX : ∀ i, π (X (some i)) = X i) (f : MvPolynomial σ R) :
    ∃ (n : ℕ) (g : MvPolynomial (Option σ) R), g.IsHomogeneous n ∧ π g = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, isHomogeneous_C _ _, π.commutes a⟩
  | add p q hp hq =>
    obtain ⟨m, P, hP, hp⟩ := hp
    obtain ⟨n, Q, hQ, hq⟩ := hq
    let d := max m n
    have hm : m + (d - m) = d := Nat.add_sub_of_le (le_max_left m n)
    have hn : n + (d - n) = d := Nat.add_sub_of_le (le_max_right m n)
    have hP' : (P * X none ^ (d - m)).IsHomogeneous d := by
      have h := hP.mul (isHomogeneous_X_pow (R := R) (none : Option σ) (d - m))
      rwa [hm] at h
    have hQ' : (Q * X none ^ (d - n)).IsHomogeneous d := by
      have h := hQ.mul (isHomogeneous_X_pow (R := R) (none : Option σ) (d - n))
      rwa [hn] at h
    refine ⟨d, _, hP'.add hQ', ?_⟩
    simp only [map_add, map_mul, map_pow, h₀, one_pow, mul_one, hp, hq]
  | mul_X p i hp =>
    obtain ⟨n, P, hP, hp⟩ := hp
    exact ⟨n + 1, P * X (some i), hP.mul (isHomogeneous_X _ _), by rw [map_mul, hp, hX]⟩

/-- Every coefficient-saturated ideal is the specialization at one of a coefficient-saturated
homogeneous ideal in one extra variable. -/
theorem exists_homogeneous_lift {R σ : Type} [CommRing R] (I : Ideal (MvPolynomial σ R))
    (hs : ∀ a : R, a ≠ 0 → ∀ f, a • f ∈ I → f ∈ I) :
    ∃ (J : Ideal (MvPolynomial (Option σ) R))
      (π : MvPolynomial (Option σ) R →+* MvPolynomial σ R),
      Function.Surjective π ∧ Ideal.map π J = I ∧
        (∀ a : R, a ≠ 0 → ∀ f, a • f ∈ J → f ∈ J) ∧
        ∀ n f, f ∈ J → homogeneousComponent n f ∈ J := by
  let π := aeval (R := R) (fun i : Option σ ↦ i.elim 1 (X : σ → MvPolynomial σ R))
  have hl := exists_homogeneous_preimage π (aeval_X _ _) (fun i ↦ aeval_X _ (some i))
  let 𝒜 := homogeneousSubmodule (Option σ) R
  let J := (Ideal.comap π.toRingHom I).homogeneousCore 𝒜
  have hle : J.toIdeal ≤ Ideal.comap π.toRingHom I := Ideal.toIdeal_homogeneousCore_le _ _
  have hmem {g : MvPolynomial (Option σ) R} {n : ℕ} (hg : g.IsHomogeneous n) (hπ : π g ∈ I) :
      g ∈ J.toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem (𝒜 := 𝒜) ⟨n, hg⟩ hπ
  refine ⟨J.toIdeal, π.toRingHom, fun f ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨_, g, _, hg⟩ := hl f
    exact ⟨g, hg⟩
  · refine le_antisymm (Ideal.map_le_iff_le_comap.mpr hle) fun f hf ↦ ?_
    obtain ⟨_, g, hgh, rfl⟩ := hl f
    exact Ideal.mem_map_of_mem π.toRingHom (hmem hgh hf)
  · intro a ha f hf
    apply (mem_iff_homogeneousComponent_mem J.isHomogeneous f).mpr
    intro n
    apply hmem (homogeneousComponent_isHomogeneous n f)
    apply hs a ha
    have hn := hle (homogeneousComponent_mem_of_mem J.isHomogeneous hf n)
    change π (homogeneousComponent n (a • f)) ∈ I at hn
    rw [(homogeneousComponent n).map_smul] at hn
    change π.toLinearMap (a • homogeneousComponent n f) ∈ I at hn
    rwa [LinearMap.map_smul] at hn
  · intro n f hf
    exact homogeneousComponent_mem_of_mem J.isHomogeneous hf n

end MvPolynomial
