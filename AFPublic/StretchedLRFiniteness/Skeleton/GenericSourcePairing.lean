/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourceComplex
public import AFPublic.Shared.RingTheory.MvPolynomial.MovingIncidence
public import AFPublic.Shared.LinearAlgebra.Matrix.AdjugatePairing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The pairing over two generic sources -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- The moving incidence in the target ring over the two-source field. -/
abbrev genericSourceIdeal (τ : AIdx a b ≃ VIdx a b) : Ideal (TwoSourceRing a b) :=
  genericIncidence (sourceEquation τ)

/-- The target determinant of a fixed complex source after extending scalars. -/
@[expose] def genericChartValue (τ : AIdx a b ≃ VIdx a b) (U : CoordRep ℂ Q.Vertex a) :
    TwoSourceRing a b :=
  genericOuter (C (targetDeterminant τ U))

open Classical in
/-- The same ideal tests vanishing on every nonempty determinant chart. -/
theorem mem_genericSourceIdeal_iff (τ : AIdx a b ≃ VIdx a b)
    (U : CoordRep ℂ Q.Vertex a) (hu : targetDeterminant τ U ≠ 0) :
    let A := genericSourceMatrix τ Sum.inl
    let B := genericSourceMatrix τ Sum.inr
    ∀ x, x ∈ genericSourceIdeal τ ↔
      ∃ n : ℕ, genericChartValue τ U ^ n * x ∈ Ideal.span {A.det, B.det} := by
  dsimp only
  rw [genericSourceMatrix_det, genericSourceMatrix_det]
  exact mem_genericIncidence_iff (sourceEquation τ) _ _ hu (eval_sourceEquation τ U)

/-- Reducedness persists at the generic source pair, even on the reducible branch. -/
theorem genericSourceIdeal_isRadical (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (U : CoordRep ℂ Q.Vertex (m • a)) (hu : targetDeterminant τm U ≠ 0) :
    (genericSourceIdeal τm).IsRadical := by
  apply genericIncidence_isRadical
  rw [movingIncidence_eq_comap (S := DeterminantChart τm U) _ _ _ hu (eval_sourceEquation τm U)]
  exact (determinantIncidence_isRadical_nsmul τ hp m hm τm U hu).comap _

/-- On the irreducible branch the only alternative to primality is an empty
generic incidence. A surviving matrix class below rules this out. -/
theorem genericSourceIdeal_isPrime (τ : AIdx a b ≃ VIdx a b)
    (hs : Sincere a) (ht : PrimitiveDimension b)
    (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (U : CoordRep ℂ Q.Vertex (m • a)) (hu : targetDeterminant τm U ≠ 0)
    (hne : genericSourceIdeal τm ≠ ⊤) : (genericSourceIdeal τm).IsPrime := by
  apply genericIncidence_isPrime _ hne
  rw [movingIncidence_eq_comap (S := DeterminantChart τm U) _ _ _ hu (eval_sourceEquation τm U)]
  have hi := determinantIncidence_isPrime_nsmul τ hs ht hirr m hm τm U hu
  exact Ideal.comap_isPrime _ (determinantIncidence τm U)

/-- Some nonempty determinant chart sees a nonzero raw extension class.
The boundary equation is written after clearing a common denominator. -/
@[expose] def SurvivesOnChart (τ : AIdx a b ≃ VIdx a b)
    (A B H : Matrix (AIdx a b) (AIdx a b) (TwoSourceRing a b)) : Prop :=
  ∃ U, targetDeterminant τ U ≠ 0 ∧
    ¬ ∃ (n : ℕ) (S T : Matrix (AIdx a b) (AIdx a b) (TwoSourceRing a b)),
      (genericChartValue τ U ^ n) • H = A * S + T * B

open Classical in
/-- Nonvanishing of (7.4) for any two surviving blocks, in opposite
orientations. In particular the trace avoids the original determinant ideal. -/
theorem genericSource_trace_notMem (τ : AIdx a b ≃ VIdx a b)
    (hs : Sincere a) (ht : PrimitiveDimension b)
    (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    let A := genericSourceMatrix τm Sum.inl
    let B := genericSourceMatrix τm Sum.inr
    ∀ H G, SurvivesOnChart τm A B H → SurvivesOnChart τm B A G →
      (A.adjugate * H * B.adjugate * G).trace ∉ genericSourceIdeal τm := by
  intro A B H G hH hG
  obtain ⟨U, hu, hH⟩ := hH
  obtain ⟨V, hv, hG⟩ := hG
  obtain ⟨ha, hb, hc⟩ := genericSourceMatrix_pair_of_irreducible τ hs ht hirr m hm τm
  have hr := mem_genericSourceIdeal_iff τm U hu
  have hsV := mem_genericSourceIdeal_iff τm V hv
  have hne : genericSourceIdeal τm ≠ ⊤ := by
    intro he
    apply hH
    apply (Matrix.adjugate_mem_iff_pow_boundary A B ha hb hc _ _ hr H).mp
    rw [he]
    simp
  have hP := genericSourceIdeal_isPrime τ hs ht hirr m hm τm U hu hne
  exact Matrix.adjugate_trace_notMem_of_survival A B ha hb hc _ hP _ _ hr hsV H G hH hG

end StretchedLRFiniteness.Skeleton
