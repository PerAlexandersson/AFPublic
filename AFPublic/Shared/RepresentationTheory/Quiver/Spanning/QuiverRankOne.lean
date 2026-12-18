/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RankOneCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.Polarization
import Mathlib.Tactic

/-!
# Rank-one coordinates and the actual inverse quiver gauge

## Main declarations

* `quiverRankOneSubstitution_gauge`
* `quiverRankOneSubstitution_injective_multilinear`
* `quiverRankOneMultilinearEquiv`

Worksheet A3: issue144-7594089647.md, issue144-7599861785.md, and
issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] (a : Q → ℕ)

/-- Incoming row slots and outgoing column slots, each tagged by its actual arrow. -/
abbrev QuiverRankOneVar := RankOneVar
  (fun e : ArrowIndex Q ↦ Fin (a e.2.1)) (fun e : ArrowIndex Q ↦ Fin (a e.1))

/-- The actual arrow-matrix rank-one substitution; parallel arrows keep separate slots. -/
def quiverRankOneSubstitution : MvPolynomial (RepVar a) k →ₐ[k]
    MvPolynomial (QuiverRankOneVar a) k := rankOneSubstitution

/-- AF's inverse gauge action on the incoming row and outgoing column slots. -/
def quiverRankOneGauge (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k) :
    MvPolynomial (QuiverRankOneVar a) k →ₐ[k] MvPolynomial (QuiverRankOneVar a) k :=
  aeval fun x ↦ match x with
    | ⟨Sum.inl e, r⟩ => ∑ s, C (((U e.2.1)⁻¹).val r s) * X ⟨Sum.inl e, s⟩
    | ⟨Sum.inr e, c⟩ => ∑ t, C ((U e.1).val t c) * X ⟨Sum.inr e, t⟩

/-- Rank-one substitution intertwines the actual AF inverse gauge, with no change of
arrow orientation or entry indices. At a vertex the local mixed parameter is the transpose gauge. -/
theorem quiverRankOneSubstitution_gauge
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) k)
    (f : MvPolynomial (RepVar a) k) :
    quiverRankOneSubstitution a (matrixGaugePullback U f) =
      quiverRankOneGauge a U (quiverRankOneSubstitution a f) := by
  have he : (quiverRankOneSubstitution (k := k) a).comp (matrixGaugePullback U) =
      (quiverRankOneGauge a U).comp (quiverRankOneSubstitution (k := k) a) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨e, r, c⟩
    simp only [AlgHom.comp_apply, quiverRankOneSubstitution, rankOneSubstitution,
      matrixGaugePullback, aeval_X, Matrix.mul_apply, Matrix.map_apply,
      representationMatrix, map_sum, map_mul, aeval_C, quiverRankOneGauge,
      Finset.sum_mul, Finset.mul_sum, algebraMap_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  exact congrArg (fun F ↦ F f) he

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The rank-one specialization is injective on the actual arrow-multilinear space. -/
theorem quiverRankOneSubstitution_injective_multilinear
    {f g : MvPolynomial (RepVar a) k}
    (hf : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)))
    (hg : g.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)))
    (he : quiverRankOneSubstitution a f = quiverRankOneSubstitution a g) : f = g := by
  exact rankOneSubstitution_injective_multilinear hf hg he

/-- The actual multilinear quiver polynomials identify with one degree in each of their
incoming and outgoing arrow slots. -/
def quiverRankOneMultilinearEquiv :
    weightedHomogeneousSubmodule k (arrowWeight (a := a))
        (squarefreeExponent (ArrowIndex Q)) ≃ₗ[k]
      weightedHomogeneousSubmodule k (sigmaBlockWeight (J := Sum.elim
        (fun e : ArrowIndex Q ↦ Fin (a e.2.1)) (fun e : ArrowIndex Q ↦ Fin (a e.1))))
        (squarefreeExponent (ArrowIndex Q ⊕ ArrowIndex Q)) := rankOneMultilinearEquiv

/-- The quiver equivalence is the actual rank-one algebra substitution. -/
theorem quiverRankOneMultilinearEquiv_coe
    (f : weightedHomogeneousSubmodule k (arrowWeight (a := a))
      (squarefreeExponent (ArrowIndex Q))) :
    (quiverRankOneMultilinearEquiv (k := k) a f : MvPolynomial (QuiverRankOneVar a) k) =
      quiverRankOneSubstitution a f := rankOneMultilinearEquiv_coe f

end Quiver.RepSpace.Spanning
