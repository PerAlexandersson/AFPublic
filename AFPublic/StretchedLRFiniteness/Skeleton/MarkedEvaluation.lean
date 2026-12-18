/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SemistableSpecialization
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChartCover
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.NormalizedMarked

/-!
# Rank and determinant evaluation at marked pairs
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

/-- An algebraically independent marked point has the prescribed rank vector. -/
theorem rankLocus_marked_independent {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ}
    {K : Type} [Field K] [Algebra ℂ K] {m : MarkedVar a b c → K}
    (hm : AlgebraicIndependent ℂ m) : markedMap m ∈ rankLocus (k := K) (a + b) (b + c) b := by
  let p := markedPtEquiv m
  have hd : ∀ i, (p.M i).det ≠ 0 := by
    apply det_ne_zero_of_marked_independent (k := ℂ) p
    simpa only [p, Equiv.symm_apply_apply] using hm
  have he : coords p.srcRep p.tgtRep = markedMap m := by
    rw [MarkedPt.coords_srcRep_tgtRep]
    simp only [p, Equiv.symm_apply_apply]
  rw [← he, rankLocus, Set.mem_ofPred_eq, ← pairCoordsEquiv_apply,
    LinearEquiv.symm_apply_apply]
  exact ⟨p.toHom, (show IsStdMarked p.toHom.val from p.isStdMarked hd).vertexRank⟩

open Classical in
/-- A nonzero marked rank forces the specialized Schofield determinant to vanish. -/
theorem aeval_right_of_rankLocus {Q : FiniteAcyclicQuiver} {s t b : Q.Vertex → ℕ}
    {K : Type} [Field K] [Algebra ℂ K] (τ : AIdx s t ≃ VIdx s t)
    (U : CoordRep ℂ Q.Vertex s) (hb : b ≠ 0) (v : RepVar t → K)
    (h : Sum.elim (algebraMap ℂ K ∘ arrowCoords s s ℂ U) v ∈ rankLocus (k := K) s t b) :
    aeval v (rightSchofieldMatrix τ U).det = 0 := by
  let A : CoordRep K Q.Vertex s :=
    (arrowCoords s s K).symm (algebraMap ℂ K ∘ arrowCoords s s ℂ U)
  let B : CoordRep K Q.Vertex t := (arrowCoords t t K).symm v
  have he : coords A B = Sum.elim (algebraMap ℂ K ∘ arrowCoords s s ℂ U) v := by
    simp only [coords, A, B, LinearEquiv.apply_symm_apply]
  rw [← he, rankLocus, Set.mem_ofPred_eq, ← pairCoordsEquiv_apply,
    LinearEquiv.symm_apply_apply] at h
  have hd : schofieldDet τ A B = 0 := by
    by_contra hn
    obtain ⟨f, hf⟩ := h
    have hf0 : f = 0 := Subtype.ext (((schofieldDet_ne_zero_iff τ A B).mp hn).le f.property)
    exact hb (hf.symm.trans ((vertexRank_eq_zero_iff f).mpr hf0))
  have hv : arrowCoords t t K B = v := LinearEquiv.apply_symm_apply _ _
  rw [rightSchofieldMatrix_det, ← hv, aeval_schofieldPolyRight]
  exact hd

end StretchedLRFiniteness.Skeleton
