/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericMovingSupport
import AFPublic.StretchedLRFiniteness.Skeleton.FullChart
import AFPublic.StretchedLRFiniteness.Skeleton.PaddingComplement
import AFPublic.StretchedLRFiniteness.Skeleton.PaddingCochain
import Mathlib.Algebra.CharZero.Infinite
import AFPublic.StretchedLRFiniteness.Skeleton.PaddingBoundary
import AFPublic.Shared.RingTheory.MvPolynomial.ComplexEmbedding
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Detecting extensions by completing the two tests to full sources

We apply the chart criterion of `local-extension-blocks-and-residues`
to a standard cochain between two direct sums. A splitting on the original
two tests would give a splitting of this cochain on the same chart.
-/

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b d : Q.Vertex → ℕ}

open Classical in
private theorem exists_nonsplit_single (U : CoordRep ℂ Q.Vertex a)
    (V : CoordRep ℂ Q.Vertex d) (he : 0 < genericExt a d ℂ) :
    ∃ l : AIdx a d, (arrowCoords a d ℂ).symm (Pi.single l 1) ∉
      LinearMap.range (homDifferential U V) := by
  by_contra! h
  let R := LinearMap.range (homDifferential U V)
  have ht : R = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let E := arrowCoords a d ℂ
    have hx : E x = ∑ l, E x l • Pi.single l 1 := by
      funext l
      simp [Pi.single_apply]
    rw [← E.symm_apply_apply x, hx, map_sum]
    exact R.sum_mem fun l _ ↦ by rw [map_smul]; exact R.smul_mem _ (h l)
  have hd := R.finrank_quotient_add_finrank
  have hh : 0 < Module.finrank ℂ (_ ⧸ R) := he.trans_le (genericExt_le U V)
  rw [ht, finrank_top] at hd
  rw [ht] at hh
  lia

variable {p : Pair} (D : TestDecomposition p)

open Classical in
private theorem embedded_boundary {i j : Fin D.count} (h : D.SplitsOnCharts i j)
    (φ : D.genericSourceField i j →+* ℂ) (l : AIdx (D.dimension i) (D.dimension j))
    {m : ℕ} (hm : 0 < m) {s} (hs : s ∈ semiInvariants (D.genericSourceField i j)
      p.target (m • leftEulerWeight p.source)) :
    ∃ (n : ℕ) (S T : Matrix (AIdx (D.dimension i) p.target)
      (AIdx (D.dimension j) p.target) (MvPolynomial (RepVar p.target) ℂ)),
      map φ s ^ n • ((extensionMatrix
        ((arrowCoords (D.dimension i) (D.dimension j) ℂ).symm (Pi.single l 1))).submatrix
        id (D.test j).indexing).map C =
        rightSchofieldMatrix (D.test i).indexing (embeddedSource φ (D.genericSourceLeft i j)) * S +
          T * rightSchofieldMatrix (D.test j).indexing
            (embeddedSource φ (D.genericSourceRight i j)) := by
  classical
  obtain ⟨n, S, T, he⟩ := h
    ((arrowCoords (D.dimension i) (D.dimension j) (D.genericSourceField i j)).symm
      (Pi.single l 1)) m hm s hs
  refine ⟨n, S.map (map φ), T.map (map φ), ?_⟩
  rw [← map_right_matrix, ← map_right_matrix]
  have he' := congrArg (fun A ↦ A.map (map φ)) he
  refine Eq.trans ?_ (he'.trans ?_)
  · ext x y
    simp [extensionMatrix_standard]
  · ext x y
    simp [Matrix.mul_apply]

/-- Every positive Ext arrow has a cochain surviving on a semistable chart
for the full weight. -/
public theorem not_splitsOnCharts_of_extArrow (hp : p.IsReduced) {i j : Fin D.count}
    (he : D.extArrow i j) : ¬ D.SplitsOnCharts i j := by
  classical
  intro h
  obtain ⟨φ⟩ : Nonempty (D.genericSourceField i j →+* ℂ) :=
    nonempty_fractionRing_to_complex _
  let U := embeddedSource φ (D.genericSourceLeft i j)
  let V := embeddedSource φ (D.genericSourceRight i j)
  let τ := (D.test i).indexing
  let υ := (D.test j).indexing
  have hc : schofieldPolyRight τ U ≠ 0 ∧ schofieldPolyRight υ V ≠ 0 ∧
      IsRelPrime (schofieldPolyRight τ U) (schofieldPolyRight υ V) := by
    obtain ⟨hf, hg, hr⟩ := D.genericSourcePair_coprime hp i j
    dsimp only [U, V]
    rw [← map_right_test, ← map_right_test]
    exact ⟨fun h ↦ hf (map_injective φ φ.injective (h.trans (map_zero _).symm)),
      fun h ↦ hg (map_injective φ φ.injective (h.trans (map_zero _).symm)),
      isRelPrime_map_of_field φ hf hr⟩
  obtain ⟨hf, hg, hr⟩ := hc
  obtain ⟨c, τW, W, hW, hw, hwg⟩ := D.exists_coprime_complement hp i _ hg
  obtain ⟨e, τZ, Z, hZ, hz, hzf⟩ := D.exists_coprime_complement hp j _ (mul_ne_zero hf hw)
  obtain ⟨l, hl⟩ := exists_nonsplit_single U V he
  let η := (arrowCoords (D.dimension i) (D.dimension j) ℂ).symm (Pi.single l 1)
  obtain ⟨ξ, hn, hξ⟩ := exists_padded_cochain p.target U V W Z η hl
  obtain ⟨σ, δ, m, hm, s, hs, hsurv⟩ := full_chart_survival hp φ D.indexing hW hZ
    (coordProd U W) (coordProd V Z) ξ hn (by
      intro σ δ
      have ha := schofieldPolyRight_coordProd_associated σ τ τW U W
      have hb := schofieldPolyRight_coordProd_associated δ υ τZ V Z
      have hr' := (hr.mul_left hwg).mul_right hzf.symm
      exact ⟨ha.ne_zero_iff.mpr (mul_ne_zero hf hw), hb.ne_zero_iff.mpr (mul_ne_zero hg hz),
        (hr'.of_dvd_left ha.dvd).of_dvd_right hb.dvd⟩)
  obtain ⟨n, hb⟩ := D.embedded_boundary h φ l hm hs
  exact hsurv ⟨n, padded_boundary U V W Z τ υ σ δ η ξ hξ _ hb⟩

end StretchedLRFiniteness.Skeleton.TestDecomposition
