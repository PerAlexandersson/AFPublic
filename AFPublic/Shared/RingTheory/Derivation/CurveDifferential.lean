/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineRegular
public import Mathlib.FieldTheory.LinearDisjoint
import AFPublic.Shared.FieldTheory.LinearDisjointProjection
import AFPublic.Shared.RingTheory.Derivation.ConstantExtensionDerivation
import Mathlib.Tactic

/-! # Closed forms from families of invertible ideals on a two-chart curve -/

public section

namespace Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]

/-- The derivations act only on the coefficients. Any constant linear
functional annihilating the two charts gives a regular closed form on
the coefficient field, with the displayed evaluation on derivations. -/
theorem curve_differentials (T : IntermediateField k E)
    (hd : T.LinearDisjoint F) (ht : IntermediateField.adjoin F (T : Set E) = ⊤)
    (U V W : Subring E) (huw : U ≤ W) (hvw : V ≤ W) (hw : ∀ w ∈ W, w ∈ T)
    {A B : LineFrame E}
    (ha : A.Compatible A (chart (⊤ : Subalgebra k F) U))
    (hb : B.Compatible B (chart (⊤ : Subalgebra k F) V))
    (hab : A.Compatible B (chart (⊤ : Subalgebra k F) W))
    (hl : ∀ L : Subalgebra k F, (∀ a : F, a ∈ L ∨ a⁻¹ ∈ L) → ExtendsAt U V W A B L) :
    ∃ D : Derivation ℤ F F → Derivation ℤ E E,
      (∀ X ∈ relative k F, ∀ a, D X (algebraMap F E a) = algebraMap F E (X a)) ∧
      (∀ X ∈ relative k F, ∀ w ∈ T, D X w = 0) ∧
      ∀ q : E →ₗ[k] k, (∀ u ∈ U, q u = 0) → (∀ v ∈ V, q v = 0) →
        ∃ (p : E →ₗ[F] F) (ω : KaehlerDifferential k F),
          (∀ w ∈ T, p w = algebraMap k F (q w)) ∧
          KaehlerDifferential.ValuativelyRegular ω ∧ KaehlerDifferential.TensorClosed ω ∧
          ∀ X ∈ relative k F, kaehlerEval k F ω X = p (B.theta (D X) - A.theta (D X)) := by
  obtain ⟨D, he, hz, hbr⟩ := exists_constant_extension T hd ht
  refine ⟨D, he, hz, fun q hu hv ↦ ?_⟩
  obtain ⟨p, hp⟩ := hd.extend_projection q
  have hpU (u : E) (h : u ∈ U) : p u = 0 := by
    rw [hp u (hw u (huw h)), hu u h, map_zero]
  have hpV (v : E) (h : v ∈ V) : p v = 0 := by
    rw [hp v (hw v (hvw h)), hv v h, map_zero]
  obtain ⟨ω, hreg, hc, hω⟩ := exists_regular_closed U V W p hpU hpV
    (fun w h ↦ ⟨q w, hp w (hw w h)⟩) D he
    (fun X hX w h ↦ hz X hX w (hw w h)) hbr huw hvw ha hb hab hl
  exact ⟨p, ω, hp, hreg, hc, hω⟩

end Derivation.LineFrame
