/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
import AFPublic.Shared.RingTheory.HomogeneousKernel
import AFPublic.Shared.RingTheory.ValuationGeneration
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Finite generation of saturated ideals in finite type algebras -/

public section

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]

/-- Homogenization with one extra variable reduces finite generation to the graded case. -/
theorem MvPolynomial.fg_of_saturated {σ : Type} [Finite σ] (I : Ideal (MvPolynomial σ R))
    (hs : ∀ a : R, a ≠ 0 → ∀ f, a • f ∈ I → f ∈ I) : I.FG := by
  obtain ⟨J, π, _, hπ, hj, hh⟩ := MvPolynomial.exists_homogeneous_lift I hs
  rw [← hπ]
  exact Ideal.FG.map (MvPolynomial.fg_of_homogeneous_saturated J hj hh) π

/-- In a finite type algebra over a valuation domain, every ideal whose quotient
is torsion-free over the base is finitely generated. -/
theorem ValuationRing.fg_of_saturated {S : Type} [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (I : Ideal S)
    (hs : ∀ a : R, a ≠ 0 → ∀ x : S, a • x ∈ I → x ∈ I) : I.FG := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  have hc : (I.comap π.toRingHom).FG := by
    apply MvPolynomial.fg_of_saturated
    intro a ha f hf
    apply hs a ha (π f)
    change π.toLinearMap (a • f) ∈ I at hf
    rw [map_smul] at hf
    exact hf
  rw [← Ideal.map_comap_of_surjective π.toRingHom hπ I]
  exact Ideal.FG.map hc π.toRingHom
