/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.ClosedDescent
public import AFPublic.Shared.RingTheory.Kaehler.HorizontalDescent
import AFPublic.Shared.RingTheory.Kaehler.CompositePlace
import AFPublic.Shared.RingTheory.Kaehler.TransportPlace
import AFPublic.Shared.RingTheory.Kaehler.LinePlace
import AFPublic.Shared.RingTheory.Kaehler.FieldInjection
import AFPublic.Shared.RingTheory.RationalParameter
import Mathlib.Tactic

/-!
# Removing the free rational variables in the incidence

In `sec:kernel` the choices of injections and remaining arrow blocks
contribute purely transcendental parameters. We descend any finite
family of independent regular closed forms through these parameters.
-/

public section

open IntermediateField

/-- Compose the places at zero in one rational parameter at a time. -/
theorem DifferentialPlace.rational {L K I : Type} [Field L] [Field K] [Algebra L K]
    [Finite I] {x : I → K} (hi : AlgebraicIndependent L x) (hg : adjoin L (Set.range x) = ⊤) :
    Nonempty (DifferentialPlace L K) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he =>
    have h : (⊥ : IntermediateField L K) = ⊤ := by
      rwa [Set.range_eq_empty x, IntermediateField.adjoin_empty] at hg
    refine DifferentialPlace.of_surjective fun a ↦ ?_
    exact IntermediateField.mem_bot.mp (show a ∈ (⊥ : IntermediateField L K) by
      rw [h]
      exact IntermediateField.mem_top)
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨M, t, ht, hM, hi', hg'⟩ := hi.split_off_parameter hg i
    obtain ⟨p⟩ := DifferentialPlace.line ht hM
    obtain ⟨q⟩ := DifferentialPlace.rational hi' hg'
    exact p.comp q
termination_by Nat.card I
decreasing_by
  exact Finite.card_subtype_lt (p := fun j ↦ j ∈ ({i} : Set I)ᶜ) (x := i) (by simp)

namespace KaehlerDifferential

variable {k L K I : Type} [Field k] [Field L] [Field K] [CharZero L] [Finite I]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- Every regular closed form over a rational extension comes from a
regular closed form on the base field of the extension. -/
theorem exists_regular_of_rational {x : I → K}
    (hi : AlgebraicIndependent L x) (hg : adjoin L (Set.range x) = ⊤)
    {ω : KaehlerDifferential k K} (hr : ValuativelyRegular ω) (hc : TensorClosed ω) :
    ∃ η : KaehlerDifferential k L, map k k L K η = ω ∧ ValuativelyRegular η ∧ TensorClosed η := by
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp
    (hg ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  obtain ⟨η, rfl⟩ := hr.mem_range_of_rational hi hg hc
  obtain ⟨p⟩ := DifferentialPlace.rational hi hg
  exact ⟨η, rfl, p.regular hr, p.closed hc⟩

/-- A lower bound on the number of independent valuatively regular
closed one-forms descends through a rational extension. -/
theorem independent_regular_of_rational {x : I → K}
    (hi : AlgebraicIndependent L x) (hg : adjoin L (Set.range x) = ⊤)
    {J : Type} {ω : J → KaehlerDifferential k K} (hw : LinearIndependent k ω)
    (h : ∀ i, ValuativelyRegular (ω i) ∧ TensorClosed (ω i)) :
    ∃ η : J → KaehlerDifferential k L, LinearIndependent k η ∧
      ∀ i, ValuativelyRegular (η i) ∧ TensorClosed (η i) := by
  choose η he hη using fun i ↦ exists_regular_of_rational hi hg (h i).1 (h i).2
  refine ⟨η, ?_, hη⟩
  apply LinearIndependent.of_comp ((map k k L K).restrictScalars k)
  exact (show (map k k L K).restrictScalars k ∘ η = ω from funext he).symm ▸ hw

/-- For the incidence comparison in `sec:kernel`, a dominant map from
a rational extension of the flag field to the determinant variety
suffices to transfer the lower bound on regular closed forms. -/
theorem independent_regular_of_dominance {F J : Type} [Field F] [CharZero F]
    [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Algebra.EssFiniteType F K]
    {x : I → K} (hi : AlgebraicIndependent L x) (hg : adjoin L (Set.range x) = ⊤)
    {ω : J → KaehlerDifferential k F} (hw : LinearIndependent k ω)
    (h : ∀ i, ValuativelyRegular (ω i) ∧ TensorClosed (ω i)) :
    ∃ η : J → KaehlerDifferential k L, LinearIndependent k η ∧
      ∀ i, ValuativelyRegular (η i) ∧ TensorClosed (η i) := by
  let f := (map k k F K).restrictScalars k
  have hf : Function.Injective f := map_injective_of_charZero k F K
  exact independent_regular_of_rational hi hg (hw.map' f (LinearMap.ker_eq_bot.mpr hf))
    fun i ↦ ⟨(h i).1.map, (h i).2.map⟩

end KaehlerDifferential
