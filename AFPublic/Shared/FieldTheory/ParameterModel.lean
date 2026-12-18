/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.IndependentCompositum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import AFPublic.Shared.FieldTheory.ParameterExtension
import AFPublic.Shared.FieldTheory.ParameterTransport

/-! # Realizing a parameter curve and its generic base change -/

public section

namespace ParameterCurve

/-- Starting with a finite extension of the parameter field over small constants,
extend the constants to the full ground field and then adjoin the coefficients
of the hypersurface. The same parameter acts at each stage. -/
theorem exists_parameter_model (k T K F : Type) [Field k] [IsAlgClosed k]
    [Field T] [Field K] [IsAlgClosed K] [Field F] [Algebra k T] [Algebra k K] [Algebra K F]
    [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T] [Module.Finite (RatFunc k) T] :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (_ : Algebra K C) (_ : Algebra T C)
      (_ : IsScalarTower k K C) (_ : IsScalarTower k T C),
      (IsScalarTower.toAlgHom k T C).fieldRange.LinearDisjoint K ∧
      IntermediateField.adjoin K (Set.range (algebraMap T C)) = ⊤ ∧
      ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E) (_ : Algebra C E)
        (_ : IsScalarTower K F E) (_ : IsScalarTower K C E),
        let A := (IsScalarTower.toAlgHom K C E).fieldRange
        A.LinearDisjoint F ∧ IntermediateField.adjoin F (A : Set E) = ⊤ ∧
        ∃ _ : Algebra (RatFunc K) A, IsScalarTower K (RatFunc K) A ∧
          Module.Finite (RatFunc K) A ∧
          (algebraMap (RatFunc K) A RatFunc.X : E) =
            algebraMap C E (algebraMap T C (algebraMap (RatFunc k) T RatFunc.X)) := by
  obtain ⟨C, _, _, _, _, _, _, hd, ht⟩ := exists_compositum k K T
  obtain ⟨a, h, hfin, hx⟩ := extend_parameter hd ht
  obtain ⟨E, _, _, _, _, _, _, hd', ht'⟩ := exists_compositum K F C
  let f := IsScalarTower.toAlgHom K C E
  obtain ⟨a', h', hfin', hx'⟩ := transport_parameter f
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hd, ht, E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hd', ht', a', h', hfin', ?_⟩
  rw [hx] at hx'
  exact hx'

end ParameterCurve
