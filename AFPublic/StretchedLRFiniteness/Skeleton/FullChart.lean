/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ComplexSourceChart
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Analysis.Complex.Polynomial.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.AffineExtension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# Chart survival for any two coprime full sources

In `local-extension-blocks-and-residues`, the sources have the full
dimension but need not be general. The chart equations can be chosen
over any infinite field embedded in the complex numbers.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b d e : Q.Vertex → ℕ} {F : Type} [Field F]

/-- The right determinant commutes with the field embedding. -/
theorem map_right_test (φ : F →+* ℂ) (τ : AIdx a b ≃ VIdx a b) (U : CoordRep F Q.Vertex a) :
    map φ (schofieldPolyRight τ U) = schofieldPolyRight τ (embeddedSource φ U) := by
  classical
  rw [← rightSchofieldMatrix_det, RingHom.map_det, map_right_matrix, rightSchofieldMatrix_det]

variable [Infinite F]

/-- For an arbitrary embedding of an infinite field, the fixed-source
sections with coordinates in its image still cover the semistable locus. -/
theorem exists_embedded_chart (φ : F →+* ℂ) (τ : AIdx a b ≃ VIdx a b)
    {m : ℕ} (τm : AIdx (m • a) b ≃ VIdx (m • a) b) (hc : CoversRay τm (eulerWeightLeft a))
    (B : CoordRep ℂ Q.Vertex b) (hb : IsSemistable (eulerWeightLeft a) B) :
    ∃ U : CoordRep F Q.Vertex (m • a),
      aeval (arrowCoords b b ℂ B) (map φ (schofieldPolyRight τm U)) ≠ 0 := by
  obtain ⟨V, hv⟩ := (hc _).mp ((mem_eulerRay_iff_semistable τ B).mpr hb)
  by_contra! h
  have he : schofieldPolyLeft τm B = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range φ)
      (fun _ ↦ Set.infinite_range_of_injective φ.injective)
    intro x hx
    choose y hy using fun i ↦ hx i (Set.mem_univ _)
    let U : CoordRep F Q.Vertex (m • a) := (arrowCoords _ _ F).symm y
    have hu : arrowCoords _ _ ℂ (embeddedSource φ U) = x := by
      simp only [embeddedSource, U, LinearEquiv.apply_symm_apply]
      exact funext hy
    have hz := h U
    rw [map_right_test, aeval_eq_eval, eval_schofieldPolyRight] at hz
    rw [← hu, eval_schofieldPolyLeft, map_zero]
    exact hz
  apply hv
  change eval (arrowCoords b b ℂ B) (schofieldPolyRight τm V) = 0
  rw [eval_schofieldPolyRight, ← eval_schofieldPolyLeft, he, map_zero]

private theorem block_eq_extension (τ : AIdx a b ≃ VIdx a b) (ξ : CoordRep ℂ Q.Vertex a) :
    sourceExtensionBlock τ ξ = ((extensionMatrix ξ).submatrix id τ).map C := by
  have he : extensionDifferential (W := fun i ↦ Fin (b i) → ℂ) ξ =
      homDifferential ξ (0 : CoordRep ℂ Q.Vertex b) := by
    ext f i j r x
    simp [extensionDifferential]
  change ((diffMatrix ξ (0 : CoordRep ℂ Q.Vertex b)).submatrix id τ).map C = _
  unfold extensionMatrix diffMatrix
  rw [he]

/-- A nonsplit cochain between full sources with coprime determinants survives
on a chart defined over the smaller field. -/
theorem full_chart_survival (hp : Pair.IsReduced ⟨Q, a, b⟩) (φ : F →+* ℂ)
    (τ : AIdx a b ≃ VIdx a b) (hd : d = a) (he : e = a)
    (U : CoordRep ℂ Q.Vertex d) (V : CoordRep ℂ Q.Vertex e)
    (ξ : ArrowMaps ℂ Q.Vertex (fun v ↦ Fin (d v) → ℂ) (fun v ↦ Fin (e v) → ℂ))
    (hn : ξ ∉ LinearMap.range (homDifferential U V))
    (hc : ∀ (σ : AIdx d b ≃ VIdx d b) (δ : AIdx e b ≃ VIdx e b),
      schofieldPolyRight σ U ≠ 0 ∧ schofieldPolyRight δ V ≠ 0 ∧
        IsRelPrime (schofieldPolyRight σ U) (schofieldPolyRight δ V)) :
    ∃ (σ : AIdx d b ≃ VIdx d b) (δ : AIdx e b ≃ VIdx e b) (m : ℕ), 0 < m ∧
      ∃ s ∈ semiInvariants F b (m • leftEulerWeight a),
        ¬ ∃ (n : ℕ) (S T : Matrix (AIdx d b) (AIdx e b) (MvPolynomial (RepVar b) ℂ)),
          map φ s ^ n • ((extensionMatrix ξ).submatrix id δ).map C =
            rightSchofieldMatrix σ U * S + T * rightSchofieldMatrix δ V := by
  subst d
  subst e
  classical
  obtain ⟨m, hm, τm, hcov⟩ := exists_determinant_ray_cover hp
  have hall : ∀ τ' : AIdx (1 • a) b ≃ VIdx (1 • a) b, SourceChartData τ' (eulerWeightLeft a) :=
    sourceChartData_nsmul 1 (by decide)
  rw [one_nsmul] at hall
  have data := (hall τ).complexChartData U V ξ
  have h := hc τ τ
  rw [← rightSchofieldMatrix_det, ← rightSchofieldMatrix_det] at h
  obtain ⟨hf, hg, hr⟩ := h
  obtain ⟨W, _, hw⟩ := exists_chart_of_nonboundary _ _ _ hf hg hr
    data.equations data.entries data.charts (fun W ↦ map φ (schofieldPolyRight τm W))
    (exists_embedded_chart φ τ τm hcov) (by
      rintro ⟨S, T, h⟩
      exact hn (Spanning.sourceExtensionBlock_reflects_boundary (height := Q.height)
        (fun i j r ↦ Q.increasing i j ⟨r⟩) hp.2.2.1 τ _ _ ξ S T h))
  refine ⟨τ, τ, m, hm, schofieldPolyRight τm W, ?_, ?_⟩
  · have hs := schofieldPolyRight_mem_semiInvariants τm W
    rw [coordLeftEulerWeight_nsmul] at hs
    exact hs
  · rw [← block_eq_extension τ ξ]
    exact hw

end StretchedLRFiniteness.Skeleton
