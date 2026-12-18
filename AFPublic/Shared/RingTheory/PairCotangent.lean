/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generating the maximal ideal by a pair

Two independent classes in a cotangent space of dimension at most two
lift to generators of the maximal ideal.
-/

public section

namespace IsLocalRing

/-- In a Noetherian local ring, two independent classes in a cotangent space of dimension
at most two lift to generators of the maximal ideal. -/
theorem maximalIdeal_eq_span_pair_of_cotangent {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {f g : R} (hf : f ∈ maximalIdeal R) (hg : g ∈ maximalIdeal R)
    (hd : Module.finrank (ResidueField R) (CotangentSpace R) ≤ 2)
    (hi : ∀ a b : R, a * f + b * g ∈ maximalIdeal R ^ 2 →
      a ∈ maximalIdeal R ∧ b ∈ maximalIdeal R) :
    maximalIdeal R = Ideal.span {f, g} := by
  let F : maximalIdeal R := ⟨f, hf⟩
  let G : maximalIdeal R := ⟨g, hg⟩
  let π := toCotangentSpace R
  let v : Fin 2 → CotangentSpace R := ![π F, π G]
  have hv : LinearIndependent (ResidueField R) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    obtain ⟨a, ha⟩ := residue_surjective (c 0)
    obtain ⟨b, hb⟩ := residue_surjective (c 1)
    rw [Fin.sum_univ_two, ← ha, ← hb] at hc
    change residue R a • π F + residue R b • π G = 0 at hc
    rw [← π.map_smulₛₗ, ← π.map_smulₛₗ, ← π.map_add] at hc
    change (maximalIdeal R).toCotangent (a • F + b • G) = 0 at hc
    have hm := ((maximalIdeal R).toCotangent_eq_zero _).mp hc
    change a * f + b * g ∈ maximalIdeal R ^ 2 at hm
    obtain ⟨ha', hb'⟩ := hi a b hm
    exact Fin.forall_fin_two.mpr
      ⟨ha.symm.trans ((residue_eq_zero_iff a).mpr ha'),
        hb.symm.trans ((residue_eq_zero_iff b).mpr hb')⟩
  have hcard : Fintype.card (Fin 2) = Module.finrank (ResidueField R) (CotangentSpace R) := by
    rw [Fintype.card_fin]
    exact le_antisymm (by simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank) hd
  have hcot : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' {F, G}) = ⊤ := by
    rw [Set.image_pair, ← Matrix.range_cons_cons_empty _ _ (![] : Fin 0 → CotangentSpace R)]
    exact hv.span_eq_top_of_card_eq_finrank hcard
  have hspan := CotangentSpace.span_image_eq_top_iff.mp hcot
  have hmap := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
  rw [Submodule.map_span, Set.image_pair, Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap.symm

end IsLocalRing
