/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ChartTrace
public import AFPublic.Shared.RingTheory.Derivation.Conjugate
import AFPublic.Shared.RingTheory.Derivation.ChartDirections

/-! # Invariant regular forms on finite covers of a rational chart -/

public section

namespace Derivation

open IntermediateField

variable {k K I : Type} [Field k] [Field K] [Algebra k K]

local notation "T" => Derivation ℤ K K

/-- A rational chart over which the field is finite and whose elements are
precisely the common fixed points of the given automorphisms. -/
def RationalQuotient (G : Set (K ≃ₐ[k] K)) : Prop :=
  ∃ (J : Type) (_ : Finite J) (z : J → K), AlgebraicIndependent k z ∧
    FiniteDimensional (adjoin k (Set.range z)) K ∧
    (∀ g ∈ G, ∀ j, g (z j) = z j) ∧
    ∀ a : K, (∀ g ∈ G, g a = a) → a ∈ adjoin k (Set.range z)

private theorem fixes_adjoin {J : Type} {z : J → K}
    {g : K ≃ₐ[k] K} (hg : ∀ j, g (z j) = z j) (a : K)
    (ha : a ∈ adjoin k (Set.range z)) : g a = a := by
  refine adjoin_induction k (motive := fun b _ ↦ g b = b) ?_ g.commutes ?_ ?_ ?_ ha
  · rintro _ ⟨j, rfl⟩
    exact hg j
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, ha, hb]

/-- Every invariant regular form of positive degree vanishes on relative derivations. -/
theorem RationalQuotient.vanishes [CharZero k] [Finite I] [Nonempty I]
    {G : Set (K ≃ₐ[k] K)} (hG : RationalQuotient G)
    {ω : T [⋀^I]→ₗ[K] K} (hω : RegularAlternating k ω)
    (hinv : ∀ (X : I → T), (∀ i, X i ∈ relative k K) →
      ∀ g ∈ G, (∀ i, conjDeriv g (X i) = X i) → g (ω X) = ω X)
    (X : I → T) (hX : ∀ i, X i ∈ relative k K) : ω X = 0 := by
  obtain ⟨J, _, z, hz, hfin, hfix, hrat⟩ := hG
  refine hω.zero_of_chart hz ?_ X hX
  intro Y hy hv
  apply hrat
  intro g hg
  apply hinv Y hy g hg
  intro i
  apply eq_of_chart_values (x := z) ((conjDeriv_mem_relative g _).mpr (hy i)) (hy i)
  intro j
  have he : g.symm (z j) = z j := g.symm_apply_eq.mpr (hfix g hg j).symm
  rw [conjDeriv_apply, he]
  exact fixes_adjoin (hfix g hg) _ (hv i j)

end Derivation
