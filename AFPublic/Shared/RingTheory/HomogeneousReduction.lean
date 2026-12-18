/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Finite homogeneous generators for an ideal after reduction -/

public section

namespace MvPolynomial

/-- A homogeneous ideal contains a finitely generated homogeneous ideal with the same
image over the residue field. -/
theorem exists_fg_homogeneous_reduction {R σ : Type} [CommRing R] [IsLocalRing R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) (hi : ∀ n f, f ∈ I → homogeneousComponent n f ∈ I) :
    ∃ J : Ideal (MvPolynomial σ R), J.FG ∧ J ≤ I ∧
      (∀ n f, f ∈ J → homogeneousComponent n f ∈ J) ∧
      (∀ f ∈ I, ∃ g ∈ J,
        MvPolynomial.map (IsLocalRing.residue R) g =
          MvPolynomial.map (IsLocalRing.residue R) f) := by
  let ρ := MvPolynomial.map (σ := σ) (IsLocalRing.residue R)
  have hρ : Function.Surjective ρ :=
    MvPolynomial.map_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (I.map ρ))
  have hsurj (a : s) : ∃ f ∈ I, ρ f = a.val := by
    apply (Ideal.mem_map_iff_of_surjective ρ hρ).mp
    rw [← hspan]
    exact Submodule.subset_span a.property
  choose p hp hval using hsurj
  let : Finite s := hs.to_subtype
  let t (a : Σ a : s, Fin ((p a).totalDegree + 1)) := homogeneousComponent a.2.val (p a.1)
  let J := Ideal.span (Set.range t)
  have hJfg : J.FG := Submodule.fg_def.mpr ⟨Set.range t, Set.finite_range t, rfl⟩
  have hJle : J ≤ I := Ideal.span_le.mpr <| by
    rintro _ ⟨⟨a, n⟩, rfl⟩
    exact hi n.val (p a) (hp a)
  let : GradedAlgebra (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra (R := R) (σ := σ)
  have hJh : J.IsHomogeneous (homogeneousSubmodule σ R) :=
    Ideal.homogeneous_span (homogeneousSubmodule σ R) _ <| by
      rintro _ ⟨⟨a, n⟩, rfl⟩
      exact ⟨n.val, homogeneousComponent_mem n.val (p a)⟩
  have hgen (a : s) : p a ∈ J := by
    rw [← sum_homogeneousComponent (p a)]
    apply Ideal.sum_mem
    intro n hn
    exact Ideal.subset_span ⟨⟨a, ⟨n, Finset.mem_range.mp hn⟩⟩, rfl⟩
  have hmap : I.map ρ ≤ J.map ρ := by
    rw [← hspan]
    apply Ideal.span_le.mpr
    intro a ha
    let a' : s := ⟨a, ha⟩
    change a'.val ∈ J.map ρ
    rw [← hval a']
    exact Ideal.mem_map_of_mem ρ (hgen a')
  exact ⟨J, hJfg, hJle, fun n f hf ↦ homogeneousComponent_mem_of_mem hJh hf n,
    fun f hf ↦ (Ideal.mem_map_iff_of_surjective ρ hρ).mp (hmap (Ideal.mem_map_of_mem ρ hf))⟩

end MvPolynomial
