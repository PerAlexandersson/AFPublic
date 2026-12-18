/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GcdOne
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineDimension
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.Topology.KrullDimension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Codimension two gives gcd one -/

@[expose] public section

namespace Quiver.RepSpace.Reduction

open AlgebraicGeometry

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {a : Q → ℕ} {θ : Q → ℤ}

/-- The complement has dimension at most ambient dimension minus two.
Coordinates carry the affine Zariski topology, independently of any topology on `k`. -/
def ComplementCodimensionAtLeastTwo (O : Set (CoordRep k Q a)) : Prop :=
  letI := affineZariskiTopology k (RepVar a)
  topologicalKrullDim {x : RepVar a → k | (arrowCoords a a k).symm x ∉ O} + 1 <
    (Nat.card (RepVar a) : WithBot ℕ∞)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A hypersurface cannot be contained in a complement of codimension at least two. -/
theorem everyPrimeHypersurfaceMeets_of_codimension [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    (O : Set (CoordRep k Q a)) (hcodim : ComplementCodimensionAtLeastTwo O) :
    EveryPrimeHypersurfaceMeets O := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  let _ := affineZariskiTopology k (RepVar a)
  intro f hf
  by_contra! hmiss
  have hsub : {x : RepVar a → k | MvPolynomial.eval x f = 0} ⊆
      {x | (arrowCoords a a k).symm x ∉ O} := by
    intro x hx hO
    exact (hmiss _ hO) (by simpa using hx)
  have hle := (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  have hdim : topologicalKrullDim {x : RepVar a → k | MvPolynomial.eval x f = 0} + 1 =
      (Nat.card (RepVar a) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed
      (by
        convert isClosed_affineZariski_zeroLocus (Ideal.span {f}) using 1
        ext x
        simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]),
      MvPolynomial.vanishingIdeal_zeroLocus_span_singleton hf]
    exact MvPolynomial.ringKrullDim_quotient_span_singleton_add_one hf.ne_zero hf.not_isUnit
  exact (not_lt_of_ge (hdim ▸ add_le_add_left hle 1)) hcodim

/-- Codimension two and semistability rule out every common prime divisor.
Only determinantal spanning and the nonzero unit space remain as algebraic hypotheses. -/
theorem unitGcdOne_of_codimension [IsAlgClosed k] [CharZero k]
    (hDS : DeterminantalSpanning k a) (hθ : semiInvariants k a θ ≠ ⊥)
    (O : Set (CoordRep k Q a)) (hO : ∀ A ∈ O, IsSemistable θ A)
    (hcodim : ComplementCodimensionAtLeastTwo O) :
    ∀ f : MvPolynomial (RepVar a) k, Irreducible f →
      ∃ s ∈ semiInvariants k a θ, ¬ f ∣ s := by
  exact unitGcdOne_of_hypersurface_meets hDS hθ O hO
    (everyPrimeHypersurfaceMeets_of_codimension O hcodim)

end Quiver.RepSpace.Reduction
