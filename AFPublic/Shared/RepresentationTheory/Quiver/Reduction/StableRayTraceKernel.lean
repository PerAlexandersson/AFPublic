/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldTraces
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayFiniteTraces
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAuxiliaryKernel
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayJacobianRank
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The finite word-trace differential kernel is a gauge tangent -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open Module

variable {k : Type*} {Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- The kernel of finitely many principal-open word traces is contained in the
infinitesimal gauge image at a stable point. -/
theorem exists_finite_word_trace_kernel_gauge {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hB : IsDimensionStable (leftEulerWeight a) B) (hs : schofieldDet tau A B ≠ 0) :
    ∃ S : Finset (List (StableRayGeneratorIndex a)), ∀ dB : CoordRep k Q b,
      (∀ w ∈ S, (MvPolynomial.principalJetEval (schofieldPolyRight tau A)
        (arrowCoords b b k B) (arrowCoords b b k dB)
        (by rwa [eval_schofieldPolyRight]) (localWordTrace tau A w)).snd = 0) →
      dB ∈ LinearMap.range (homDifferential B B) := by
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hB.1 (funext h)
  let o : VertexCopy b := ⟨i, 0, Nat.pos_of_ne_zero hi⟩
  let E := MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
    (by rwa [eval_schofieldPolyRight])
  let X := fun j ↦ (localTraceGenerators tau A j).map E
  have hX : Algebra.adjoin k (Set.range X) = ⊤ :=
    adjoin_principalEval_localTraceGenerators_eq_top tau A B hB hs
  obtain ⟨S, hS⟩ := Matrix.exists_finset_words_detecting_inner o X hX
  refine ⟨S, fun dB hdB ↦ ?_⟩
  let J := MvPolynomial.principalJetEval (schofieldPolyRight tau A)
    (arrowCoords b b k B) (arrowCoords b b k dB) (by rwa [eval_schofieldPolyRight])
  let Y := fun j ↦ (localTraceGenerators tau A j).map J
  have hY (j) : (Matrix.dualNumberEquiv (Y j)).fst = X j := by
    ext c d
    exact MvPolynomial.fst_principalJetEval (schofieldPolyRight tau A)
      (arrowCoords b b k B) (arrowCoords b b k dB) (by rwa [eval_schofieldPolyRight])
      (localTraceGenerators tau A j c d)
  have htr (w : List (StableRayGeneratorIndex a)) :
      J (localWordTrace tau A w) = Matrix.trace (w.map Y).prod := by
    rw [localWordTrace, AddMonoidHom.map_trace]
    change Matrix.trace (J.mapMatrix ((w.map (localTraceGenerators tau A)).prod)) = _
    rw [map_list_prod, List.map_map]
    rfl
  obtain ⟨H, hH⟩ := hS Y hY (fun w hw ↦ by rw [← htr]; exact hdB w hw)
  have hArrow (i j : Q) (e : i ⟶ j) :
      arrowBlockMatrix k b i j (LinearMap.toMatrix' (dB i j e)) =
        H * arrowBlockMatrix k b i j (LinearMap.toMatrix' (B i j e)) -
          arrowBlockMatrix k b i j (LinearMap.toMatrix' (B i j e)) * H := by
    let l : StableRayGeneratorIndex a := .inr (.inl ⟨i, j, e⟩)
    have he : Y l = Matrix.firstJet
        (arrowBlockMatrix k b i j (LinearMap.toMatrix' (B i j e)))
        (arrowBlockMatrix k b i j (LinearMap.toMatrix' (dB i j e))) :=
      principalJetEval_localTraceGenerators_arrow tau A B dB hs i j e
    have hv := hY l
    rw [he] at hv
    have h := hH l
    rwa [he, ← hv] at h
  obtain ⟨G, hG⟩ := exists_gauge_tangent_of_inner_arrow_blocks B dB H hArrow
  refine ⟨-G, ?_⟩
  rw [map_neg, ← hG]

end Quiver.RepSpace.Reduction
