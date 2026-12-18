/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourcePair
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleOneCycle
public import AFPublic.StretchedLRFiniteness.Skeleton.MovingArrow
import AFPublic.StretchedLRFiniteness.Skeleton.CochainBoundarySpan
import Mathlib.Tactic

/-!
# An arrow detected on a semistable chart

In `local-extension-blocks-and-residues`, take the two source tuples
to be the variables in their joint function field. The only remaining
condition on a positive Ext arrow is failure of splitting on some chart.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p)

/-- Every cochain splits after clearing some power of each positive
semi-invariant for the full target weight. The exponent and the two
polynomial matrices may depend on the cochain and on the section. -/
@[expose] def SplitsOnCharts (i j : Fin D.count) : Prop :=
  let F := D.genericSourceField i j
  ∀ (η : ArrowMaps F p.quiver.Vertex (fun v ↦ Fin (D.dimension i v) → F)
      (fun v ↦ Fin (D.dimension j v) → F)) (m : ℕ), 0 < m →
    ∀ s ∈ semiInvariants F p.target (m • leftEulerWeight p.source),
      ∃ (n : ℕ) (S T : Matrix (AIdx (D.dimension i) p.target)
        (AIdx (D.dimension j) p.target) (MvPolynomial (RepVar p.target) F)),
        s ^ n • ((extensionMatrix η).submatrix id (D.test j).indexing).map C =
          rightSchofieldMatrix (D.test i).indexing (D.genericSourceLeft i j) * S +
          T * rightSchofieldMatrix (D.test j).indexing (D.genericSourceRight i j)

/-- Failure of chartwise splitting on an off-diagonal Ext arrow
suffices for detection in the original geometric label system. -/
theorem detectedArrow_of_not_splitsOnCharts (hp : p.IsReduced) {i j : Fin D.count}
    (hij : i ≠ j) (he : D.extArrow i j) (hn : ¬ D.SplitsOnCharts i j) :
    D.detectedArrow i j := by
  classical
  refine ⟨he, ?_⟩
  apply of_not_not
  intro h
  apply hn
  intro η m hm s hs
  by_contra hb
  obtain ⟨ξ, hξ⟩ := D.exists_standard_nonboundary
    (D.genericSourceLeft i j) (D.genericSourceRight i j) η s hb
  obtain ⟨hu, hF⟩ := D.genericSourcePair_independent i j
  obtain ⟨hf, hg, hc⟩ := D.genericSourcePair_coprime hp i j
  exact h (D.moving_of_standard_nonboundary _ _ hp hij hu hF hf hg hc hm hs ξ hξ)

end StretchedLRFiniteness.Skeleton.TestDecomposition
