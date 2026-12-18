/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import AFPublic.Shared.FieldTheory.CompositumGenerators

/-! # The moving copy of the parameter field generates the compositum -/

public section

namespace ParameterCurve

/-- After adjoining the coefficients, elements from the original parameter field
still generate the whole ambient field. -/
theorem moving_generators {K C F E T : Type} [Field K] [Field C] [Field F] [Field E]
    [Algebra K C] [Algebra K F] [Algebra K E] [Algebra C E] [Algebra F E]
    [IsScalarTower K C E] [IsScalarTower K F E] (x : T → C)
    (ht : IntermediateField.adjoin K (Set.range x) = ⊤)
    (he : IntermediateField.adjoin F (Set.range (algebraMap C E)) = ⊤) :
    IntermediateField.adjoin F (Set.range (algebraMap C E ∘ x)) = ⊤ := by
  apply IntermediateField.compositum_generators _ x ht
  apply IntermediateField.toSubfield_inj.mp
  rw [IntermediateField.adjoin_toSubfield, Set.union_comm]
  simpa only [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] using
    congrArg IntermediateField.toSubfield he

/-- A subalgebra containing field generators of the compositum has the correct
fraction field. -/
theorem fraction_of_generators {F A E T : Type} [Field F] [CommRing A] [Field E]
    [Algebra F A] [Algebra F E] (j : A →ₐ[F] E) (hj : Function.Injective j) (g : T → E)
    (hg : ∀ t, g t ∈ j.range) (he : IntermediateField.adjoin F (Set.range g) = ⊤) :
    letI := j.toRingHom.toAlgebra
    IsFractionRing A E := by
  let : Algebra A E := j.toRingHom.toAlgebra
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr hj
  have hle : Algebra.adjoin F (Set.range g) ≤ j.range := Algebra.adjoin_le <| by
    rintro _ ⟨t, rfl⟩
    exact hg t
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ IntermediateField.adjoin F (Set.range g) := by
    rw [he]
    exact IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, h⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  obtain ⟨a', rfl⟩ := hle ha
  obtain ⟨b', rfl⟩ := hle hb
  exact ⟨a', b', h⟩

end ParameterCurve
