/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedCount
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedPermutation
import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Permuting framed critical marks

Permuting the two bases acts on the diagonal pair by gauge transformations.
The associated determinant polynomials generate the same ideal in the
framed coordinates.
-/

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ} {K : Type} [Field K]

private def permutationGauge {I : Type} {d : I → ℕ} (π : ∀ i, Equiv.Perm (Fin (d i))) :
    Quiver.GaugeGroup K I (fun i ↦ Fin (d i) → K) :=
  fun i ↦ LinearEquiv.funCongrLeft K K (π i)

private theorem toMatrix'_permutationGauge {d : Q.Vertex → ℕ}
    (π : ∀ i, Equiv.Perm (Fin (d i))) (A : CoordRep K Q.Vertex d)
    (i j : Q.Vertex) (a : i ⟶ j) :
    LinearMap.toMatrix' ((permutationGauge (K := K) π • A) i j a) =
      (LinearMap.toMatrix' (A i j a)).submatrix (π j) (π i) := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix', Matrix.toLin'_submatrix, Matrix.toLin'_toMatrix', gaugeSmul_apply]
  rfl

private def markSource (x : ChartPt s t K) : CoordRep K Q.Vertex s :=
  (arrowCoords s s K).symm (markPair x ∘ Sum.inl)

private def markTarget (x : ChartPt s t K) : CoordRep K Q.Vertex t :=
  (arrowCoords t t K).symm (markPair x ∘ Sum.inr)

private theorem markPair_eq_coords (x : ChartPt s t K) :
    coords (markSource x) (markTarget x) = markPair x := by
  funext a
  cases a <;> simp [coords, markSource, markTarget]

private theorem markPair_permute_eq_coords (x : ChartPt s t K)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) :
    markPair (x.permute π ρ) =
      coords (permutationGauge (K := K) π • markSource x)
        (permutationGauge (K := K) ρ • markTarget x) := by
  funext a
  rcases a with ⟨⟨i, j, e⟩, r, c⟩ | ⟨⟨i, j, e⟩, r, c⟩
  · change (x.permute π ρ).A i j e r c =
      LinearMap.toMatrix' ((permutationGauge (K := K) π • markSource x) i j e) r c
    rw [toMatrix'_permutationGauge, Matrix.submatrix_apply]
    change (x.permute π ρ).A i j e r c = arrowCoords s s K (markSource x)
      ⟨⟨i, j, e⟩, π j r, π i c⟩
    rw [markSource, LinearEquiv.apply_symm_apply]
    rfl
  · change (x.permute π ρ).B i j e r c =
      LinearMap.toMatrix' ((permutationGauge (K := K) ρ • markTarget x) i j e) r c
    rw [toMatrix'_permutationGauge, Matrix.submatrix_apply]
    change (x.permute π ρ).B i j e r c = arrowCoords t t K (markTarget x)
      ⟨⟨i, j, e⟩, ρ j r, ρ i c⟩
    rw [markTarget, LinearEquiv.apply_symm_apply]
    rfl

private theorem aeval_determinantPolynomial_coords [Algebra ℂ K]
    (ι : AIdx s t ≃ VIdx s t) (A : CoordRep K Q.Vertex s) (B : CoordRep K Q.Vertex t) :
    aeval (coords A B) (determinantPolynomial ι) = schofieldDet ι A B := by
  rw [schofieldDet_eq_aeval, determinantPolynomial, aeval_eq_eval₂Hom,
    eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  have he : (algebraMap ℂ K).comp (Int.castRingHom ℂ) = algebraMap ℤ K := by
    ext z
    simp
  rw [he]

private theorem associated_framed_permute (ι : AIdx s t ≃ VIdx s t)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) :
    Associated (rename (ChartPt.framedVarPerm π ρ)
      (rename diagonalEntry (determinantPolynomial ι)))
      (rename diagonalEntry (determinantPolynomial ι)) := by
  let g := permutationGauge (K := ℂ) π
  let h := permutationGauge (K := ℂ) ρ
  let c := LinearEquiv.det (arrowChange g⁻¹ h) * LinearEquiv.det (familyChange g h⁻¹)
  let f := rename diagonalEntry (determinantPolynomial ι)
  have he : rename (ChartPt.framedVarPerm π ρ) f = C (c : ℂ) * f := by
    apply MvPolynomial.funext
    intro w
    let x : ChartPt s t ℂ := chartPtEquiv (Sum.elim 0 w)
    have hw : framedCoords x = w := by
      change chartPtEquiv.symm (chartPtEquiv (Sum.elim 0 w)) ∘ Sum.inr = w
      rw [Equiv.symm_apply_apply, Sum.elim_comp_inr]
    have hf (p : ChartPt s t ℂ) : aeval (framedCoords p) f =
        aeval (markPair p) (determinantPolynomial ι) := by
      change aeval (framedCoords p) (rename diagonalEntry (determinantPolynomial ι)) = _
      rw [aeval_rename, markPair_eq]
    have hscale : aeval (markPair (x.permute π ρ)) (determinantPolynomial ι) =
        (c : ℂ) * aeval (markPair x) (determinantPolynomial ι) := by
      rw [markPair_permute_eq_coords, aeval_determinantPolynomial_coords,
        ← markPair_eq_coords x, aeval_determinantPolynomial_coords, schofieldDet_gauge]
      simp only [c, g, h, Units.val_mul, LinearEquiv.coe_det]
      rw [mul_right_comm]
    calc
      eval w (rename (ChartPt.framedVarPerm π ρ) f) =
          aeval (framedCoords (x.permute π ρ)) f := by
        rw [aeval_eq_eval, ChartPt.framedCoords_permute, hw, eval_rename]
      _ = (c : ℂ) * aeval (markPair x) (determinantPolynomial ι) := (hf _).trans hscale
      _ = eval w (C (c : ℂ) * f) := by
        rw [map_mul, eval_C, ← hw, ← aeval_eq_eval, hf]
  change Associated (rename (ChartPt.framedVarPerm π ρ) f) f
  rw [he]
  exact (associated_unit_mul_right _ _ (c.isUnit.map C)).symm

variable [Algebra ℂ K]

/-- A standard permutation of the two bases preserves critical genericity. -/
public theorem GenericCriticalMark.permute {ι : AIdx s t ≃ VIdx s t} {x : ChartPt s t K}
    (h : GenericCriticalMark ι x)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) :
    GenericCriticalMark ι (x.permute π ρ) := by
  intro q
  rw [ChartPt.framedCoords_permute, ← aeval_rename, h]
  exact (associated_framed_permute ι π ρ).symm.dvd_iff_dvd_left.trans
    (map_dvd_iff (renameEquiv ℂ (ChartPt.framedVarPerm π ρ)))

/-- Permuting a mark preserves nonvanishing of its diagonal determinant. -/
public theorem aeval_markPair_permute_ne_zero_iff (ι : AIdx s t ≃ VIdx s t) (x : ChartPt s t K)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) :
    aeval (markPair (x.permute π ρ)) (determinantPolynomial ι) ≠ 0 ↔
      aeval (markPair x) (determinantPolynomial ι) ≠ 0 := by
  have he (p : ChartPt s t K) : aeval (markPair p) (determinantPolynomial ι) =
      aeval (framedCoords p) (rename diagonalEntry (determinantPolynomial ι)) := by
    rw [markPair_eq, aeval_rename]
  rw [he (x.permute π ρ), he x, ChartPt.framedCoords_permute, ← aeval_rename]
  exact ((associated_framed_permute ι π ρ).map (aeval (framedCoords x))).ne_zero_iff

end StretchedLRFiniteness.Skeleton
