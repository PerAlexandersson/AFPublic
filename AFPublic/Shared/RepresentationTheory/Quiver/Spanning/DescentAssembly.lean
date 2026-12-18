/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.Support
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FieldDescent
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Descent of determinantal spanning -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

universe u u' v w

variable {k : Type u} [Field k] {K : Type u'} [Field K] [Algebra k K]
variable {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ}

/-- The integral universal determinant, now with coefficients in the chosen field. -/
def universalSchofieldPolynomial (k : Type u) [Field k] (τ : AIdx a b ≃ VIdx a b) :
    MvPolynomial (RepVar a ⊕ RepVar b) k :=
  map (Int.castRingHom k) (schofieldDetPoly a b τ)

/-- Specializing the universal determinant is the existing Schofield polynomial. -/
theorem specializeRight_universalSchofieldPolynomial
    (τ : AIdx a b ≃ VIdx a b) (B : CoordRep k Q b) :
    specializeRight (arrowCoords b b k B) (universalSchofieldPolynomial k τ) =
      schofieldPolyLeft τ B := by
  unfold universalSchofieldPolynomial specializeRight schofieldPolyLeft
  rw [eval₂Hom_map_hom]
  congr 1

/-- The representation coordinates exhaust the universal polynomial's evaluation span. -/
theorem schofieldSpan_eq_sourceEvaluationSpan (τ : AIdx a b ≃ VIdx a b) :
    Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B) =
      sourceEvaluationSpan (universalSchofieldPolynomial k τ) := by
  unfold sourceEvaluationSpan
  congr 1
  ext p
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨arrowCoords b b k B, specializeRight_universalSchofieldPolynomial τ B⟩
  · rintro ⟨y, rfl⟩
    let B : CoordRep k Q b := (arrowCoords b b k).symm y
    have hy : arrowCoords b b k B = y := LinearEquiv.apply_symm_apply _ y
    exact ⟨B, (specializeRight_universalSchofieldPolynomial τ B).symm.trans
      (congrArg (fun z ↦ specializeRight z (universalSchofieldPolynomial k τ)) hy)⟩

/-- The universal determinant is defined over the integers and commutes with every
coefficient-field extension. -/
theorem map_universalSchofieldPolynomial (τ : AIdx a b ≃ VIdx a b) :
    map (algebraMap k K) (universalSchofieldPolynomial k τ) =
      universalSchofieldPolynomial K τ := by
  unfold universalSchofieldPolynomial
  have he : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [map_map, he]

/-- Membership of a base-field polynomial in a fixed-dimension Schofield span descends. -/
theorem map_mem_schofieldSpan_iff [Infinite k] (τ : AIdx a b ≃ VIdx a b)
    (p : MvPolynomial (RepVar a) k) :
    map (algebraMap k K) p ∈
        Submodule.span K (Set.range fun B : CoordRep K Q b ↦ schofieldPolyLeft τ B) ↔
      p ∈ Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B) := by
  rw [schofieldSpan_eq_sourceEvaluationSpan, schofieldSpan_eq_sourceEvaluationSpan,
    ← map_universalSchofieldPolynomial (k := k), map_mem_sourceEvaluationSpan_iff]

/-- A nonzero complete character space stays nonzero after extension of an infinite field. -/
theorem semiInvariants_ne_bot_of_extension [Infinite k] {θ : Q → ℤ}
    (hθ : semiInvariants k a θ ≠ ⊥) : semiInvariants K a θ ≠ ⊥ := by
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hθ
  intro hbot
  have hz : map (algebraMap k K) p = 0 := by
    have hm := map_mem_semiInvariants (K := K) hp
    simpa only [hbot, Submodule.mem_bot] using hm
  exact hp0 (MvPolynomial.map_injective _ (algebraMap k K).injective
    (by simpa only [map_zero] using hz))

/-- Determinantal spanning descends from any extension of an infinite field.
The dimension and square index are selected once for each weight over the extension,
and then the entire weight space descends for those same data. -/
theorem determinantalSpanning_of_extension [Infinite k]
    (hK : DeterminantalSpanning K a) : DeterminantalSpanning k a := by
  intro θ hθ
  obtain ⟨b, τ, hw, hs⟩ := hK θ (semiInvariants_ne_bot_of_extension (K := K) hθ)
  refine ⟨b, τ, hw, le_antisymm ?_ ?_⟩
  · intro p hp
    apply (map_mem_schofieldSpan_iff (K := K) τ p).mp
    rw [← hs]
    exact map_mem_semiInvariants hp
  · apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    rw [semiInvariants_eq_of_weight_eq_on_support a θ (eulerWeightRight b) hw]
    exact schofieldPolyLeft_mem_semiInvariants τ B

/-- Reduce the complete infinite-field spanning problem, including non-sincere dimensions,
to the sincere problem over the algebraic closure. This is a conditional theorem. -/
theorem determinantalSpanning_of_sincere_algebraicClosure_input [Infinite k]
    (hS : SincereDeterminantalSpanningInput.{u, v, w} (AlgebraicClosure k))
    (a : Q → ℕ) {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    DeterminantalSpanning k a := by
  exact determinantalSpanning_of_extension (K := AlgebraicClosure k)
    (determinantalSpanning_of_sincere_input hS a hQ)

/-- The remaining characteristic-zero input, restricted to sincere dimensions over
algebraically closed fields. This is precisely an unproved hypothesis, with the AF
supported right-weight convention. Its source is SVdB Sections 2--3 / DW Theorem 2.3;
its missing proof consists of worksheet A2 polarization through A7 sincere assembly. -/
def AlgebraicallyClosedSincereSpanningInput : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] [IsAlgClosed F],
    SincereDeterminantalSpanningInput.{u, v, w} F

/-- The sincere algebraically closed characteristic-zero input suffices over every
characteristic-zero field, including all characteristic-zero function fields.
The invariant-theory input remains explicit. -/
theorem determinantalSpanning_of_algebraicallyClosedSincere_input [CharZero k]
    (hS : AlgebraicallyClosedSincereSpanningInput.{u, v, w})
    (a : Q → ℕ) {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    DeterminantalSpanning k a :=
  determinantalSpanning_of_sincere_algebraicClosure_input (hS (AlgebraicClosure k)) a hQ

end Quiver.RepSpace.Spanning
