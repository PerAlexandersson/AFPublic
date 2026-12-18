/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.BaseJet
public import AFPublic.Shared.RingTheory.CurveJets.MapLog
import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! # The same point jet on the curve over the product field -/

public section

namespace ParameterCurve

/-- All factor embeddings induce the same jet on the first chart. -/
theorem product_jet {K R E D : Type} [Field K] [Field R] [Field E] [Field D]
    [Algebra K R] [Algebra K E] [Algebra K D] [Algebra R D] [IsScalarTower K R D]
    (T : IntermediateField K E) (η : E →ₐ[K] D) (hd : (T.map η).LinearDisjoint R)
    {U : Subalgebra K E} (hu : U ≤ T.toSubalgebra)
    (p : U →ₐ[K] DualNumber K) {n : ℕ} (f : Fin n → E →ₐ[K] D)
    (hf : ∀ r x, x ∈ T → f r x = η x) :
    ∃ (q : U.map η →ₐ[K] DualNumber K) (_ : BaseJet R q),
      (∀ a : U, q ⟨_, a, a.property, rfl⟩ = p a) ∧
      ∀ r, ∀ a : U, ∃ b : U.map η, f r (a : E) = (b : D) ∧ q b = p a := by
  let e := U.equivMapOfInjective η η.injective
  let q := p.comp e.symm.toAlgHom
  have he (a : U) : q (e a) = p a := congrArg p (e.symm_apply_apply a)
  have hu' : U.map η ≤ (T.map η).toSubalgebra := Subalgebra.map_mono hu
  obtain ⟨J⟩ := BaseJet.exists_jet (T.map η) hd hu' q
  exact ⟨q, J, he, fun r a ↦ ⟨e a, hf r _ (hu a.property), he a⟩⟩

end ParameterCurve
