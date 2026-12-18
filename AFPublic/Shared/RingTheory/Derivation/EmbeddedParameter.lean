/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.ParameterModel

/-! # A parameter in an embedded curve field -/

public section

namespace ParameterCurve

/-- Realize a curve in an independent compositum, retaining its original embedding and
the image of its transcendental parameter. -/
theorem exists_embedded_parameter (k T K F : Type) [Field k] [IsAlgClosed k]
    [Field T] [Field K] [IsAlgClosed K] [Field F] [Algebra k T] [Algebra k K] [Algebra K F]
    [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T] [Module.Finite (RatFunc k) T] :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (_ : Algebra K C) (_ : IsScalarTower k K C)
      (g : T →ₐ[k] C),
      g.fieldRange.LinearDisjoint K ∧ IntermediateField.adjoin K (Set.range g) = ⊤ ∧
      ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E) (_ : Algebra C E)
        (_ : IsScalarTower K F E) (_ : IsScalarTower K C E),
        let A := (IsScalarTower.toAlgHom K C E).fieldRange
        A.LinearDisjoint F ∧ IntermediateField.adjoin F (A : Set E) = ⊤ ∧
        ∃ (_ : Algebra (RatFunc K) A) (t : A), IsScalarTower K (RatFunc K) A ∧
          Module.Finite (RatFunc K) A ∧ Transcendental K t ∧
          (t : E) = algebraMap C E (g (algebraMap (RatFunc k) T RatFunc.X)) := by
  obtain ⟨C, _, _, _, _, _, _, hd, hc, E, _, _, _, _, _, _, he, hg, a, ha, hf, hx⟩ :=
    exists_parameter_model k T K F
  let g := IsScalarTower.toAlgHom k T C
  let A := (IsScalarTower.toAlgHom K C E).fieldRange
  let : Algebra (RatFunc K) A := a
  let t : A := algebraMap (RatFunc K) A RatFunc.X
  have ht : Transcendental K t :=
    (transcendental_algebraMap_iff (R := K) (algebraMap (RatFunc K) A).injective).mpr
      RatFunc.transcendental_X
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, g, hd, hc,
    E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    he, hg, a, t, ha, hf, ht, hx⟩

end ParameterCurve
