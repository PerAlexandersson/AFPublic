/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAffineSlice
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayRationalJacobian
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayMatrixJets
import Mathlib.Algebra.CharZero.Infinite

/-! # A common-denominator polynomial gauge parametrization -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Matrix

/-- The product of all other vertex determinants clears the inverse at the
source vertex, leaving the same denominator for every arrow. -/
theorem gaugeNumerator_of_units {R Q : Type*} [CommRing R] [Fintype Q] [DecidableEq Q]
    (b : Q → ℕ) (g : ∀ i, (Matrix (Fin (b i)) (Fin (b i)) R)ˣ)
    (i j : Q) (M : Matrix (Fin (b j)) (Fin (b i)) R) :
    (∏ v ∈ Finset.univ.erase i, (g v).val.det) •
        ((g j).val * M * (g i).val.adjugate) =
      (∏ v, (g v).val.det) •
        ((g j).val * M * ((g i)⁻¹).val) := by
  rw [adjugate_unit_eq, Matrix.mul_smul, smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

end Matrix

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]

/-- Coordinates for vertex gauge matrices and the affine slice. -/
abbrev GaugeSliceVar (b : Q → ℕ) (r : ℕ) := VIdx b b ⊕ Fin r

/-- A variable square matrix at a vertex. -/
def genericGaugeMatrix (b : Q → ℕ) (r : ℕ) (i : Q) :
    Matrix (Fin (b i)) (Fin (b i)) (MvPolynomial (GaugeSliceVar b r) k) :=
  fun s t ↦ MvPolynomial.X (.inl ⟨i, s, t⟩)

/-- One common denominator for the action on every arrow. -/
def genericGaugeDenominator (b : Q → ℕ) (r : ℕ) :
    MvPolynomial (GaugeSliceVar b r) k := ∏ i, (genericGaugeMatrix (k := k) b r i).det

/-- Slice coordinate polynomials, with the gauge variables adjoined. -/
def genericSliceMatrix {b : Q → ℕ} {r : ℕ}
    (f : RepVar b → MvPolynomial (Fin r) k) (i j : Q) (e : i ⟶ j) :
    Matrix (Fin (b j)) (Fin (b i)) (MvPolynomial (GaugeSliceVar b r) k) :=
  fun s t ↦ MvPolynomial.rename Sum.inr (f ⟨⟨i, j, e⟩, s, t⟩)

open Classical in
/-- Polynomial numerator for the gauge action on an arrow matrix. -/
def gaugeSliceNumeratorMatrix {b : Q → ℕ} {r : ℕ}
    (f : RepVar b → MvPolynomial (Fin r) k) (i j : Q) (e : i ⟶ j) :
    Matrix (Fin (b j)) (Fin (b i)) (MvPolynomial (GaugeSliceVar b r) k) :=
  (∏ v ∈ Finset.univ.erase i, (genericGaugeMatrix (k := k) b r v).det) •
    (genericGaugeMatrix (k := k) b r j * genericSliceMatrix f i j e *
      (genericGaugeMatrix (k := k) b r i).adjugate)

/-- All arrow-entry numerators as a polynomial map. -/
def gaugeSliceNumerator {b : Q → ℕ} {r : ℕ}
    (f : RepVar b → MvPolynomial (Fin r) k) (c : RepVar b) :
    MvPolynomial (GaugeSliceVar b r) k :=
  gaugeSliceNumeratorMatrix f c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2

/-- Evaluating the polynomial numerator at unit vertex matrices gives the
common denominator times the corresponding gauge-transformed arrow. -/
theorem map_gaugeSliceNumeratorMatrix {R : Type*} [CommRing R] [Algebra k R]
    {b : Q → ℕ} {r : ℕ} (f : RepVar b → MvPolynomial (Fin r) k)
    (φ : MvPolynomial (GaugeSliceVar b r) k →ₐ[k] R)
    (g : ∀ i, (Matrix (Fin (b i)) (Fin (b i)) R)ˣ)
    (hg : ∀ i, (genericGaugeMatrix (k := k) b r i).map φ = (g i).val)
    (i j : Q) (e : i ⟶ j) :
    (gaugeSliceNumeratorMatrix f i j e).map φ =
      φ (genericGaugeDenominator b r) •
        ((g j).val * (genericSliceMatrix f i j e).map φ * ((g i)⁻¹).val) := by
  classical
  have hscalar (c : MvPolynomial (GaugeSliceVar b r) k)
      (M : Matrix (Fin (b j)) (Fin (b i)) (MvPolynomial (GaugeSliceVar b r) k)) :
      (c • M).map φ = φ c • M.map φ := by
    ext s t
    exact φ.map_mul c (M s t)
  have hdet (v : Q) : φ (genericGaugeMatrix (k := k) b r v).det = (g v).val.det := by
    rw [← hg v]
    exact φ.toRingHom.map_det _
  have hadj (M : Matrix (Fin (b i)) (Fin (b i))
      (MvPolynomial (GaugeSliceVar b r) k)) :
      M.adjugate.map φ = (M.map φ).adjugate := φ.map_adjugate M
  simp only [gaugeSliceNumeratorMatrix, hscalar, map_prod, hdet, Matrix.map_mul,
    hadj, hg, genericGaugeDenominator]
  exact Matrix.gaugeNumerator_of_units b g i j _

end Quiver.RepSpace.Reduction

namespace Quiver.RepSpace.Reduction

open Module

variable {k : Type*} {Q : Type} [Field k] [CharZero k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Finite (i ⟶ j)]

/-- The identity gauge matrices and the origin of the slice. -/
def gaugeSliceBasePoint (b : Q → ℕ) (r : ℕ) : GaugeSliceVar b r → k :=
  Sum.elim (fun c ↦ if c.2.1 = c.2.2 then 1 else 0) 0

/-- Tangent coordinates for a vertex endomorphism and a slice vector. -/
def gaugeSliceTangent {b : Q → ℕ} {r : ℕ}
    (H : VertexMaps k Q (fun i ↦ Fin (b i) → k) (fun i ↦ Fin (b i) → k))
    (x : Fin r → k) : GaugeSliceVar b r → k :=
  Sum.elim (vertexCoords b b k H) x

omit [CharZero k] [Quiver Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- The common determinant equals one at the identity gauge. -/
theorem eval_genericGaugeDenominator_base (b : Q → ℕ) (r : ℕ) :
    MvPolynomial.eval (gaugeSliceBasePoint b r) (genericGaugeDenominator b r) = (1 : k) := by
  classical
  have hg (i : Q) : (genericGaugeMatrix (k := k) b r i).map
      (MvPolynomial.eval (gaugeSliceBasePoint b r)) = 1 := by
    ext s t
    simp [genericGaugeMatrix, gaugeSliceBasePoint, Matrix.one_apply]
  simp only [genericGaugeDenominator, map_prod, RingHom.map_det]
  change (∏ i, ((genericGaugeMatrix (k := k) b r i).map
    (MvPolynomial.eval (gaugeSliceBasePoint b r))).det) = 1
  simp only [hg, Matrix.det_one, Finset.prod_const_one]

set_option maxHeartbeats 800000 in
-- Coordinate wrappers and dual-number matrix products require extra normalization.
/-- A transverse affine slice gives algebraically independent homogeneous
coordinates for the common-denominator gauge parametrization. -/
theorem algebraicIndependent_auxiliaryGaugeSlice {b : Q → ℕ} (B : CoordRep k Q b)
    (r : ℕ) (L : (Fin r → k) →ₗ[k] (RepVar b → k))
    (hL : ∀ v : RepVar b → k,
      ∃ (H : VertexMaps k Q (fun i ↦ Fin (b i) → k) (fun i ↦ Fin (b i) → k))
        (x : Fin r → k), v = arrowCoords b b k (-(homDifferential B B H)) + L x) :
    AlgebraicIndependent k (MvPolynomial.auxiliaryFamily
      (genericGaugeDenominator b r)
      (gaugeSliceNumerator (MvPolynomial.affineCoordinates (arrowCoords b b k B) L))) := by
  classical
  let f := MvPolynomial.affineCoordinates (arrowCoords b b k B) L
  apply MvPolynomial.algebraicIndependent_auxiliaryFamily_of_jet_surjective
    _ _ (gaugeSliceBasePoint b r)
    (by rw [eval_genericGaugeDenominator_base]; exact one_ne_zero)
    (arrowCoords b b k B)
  intro v
  obtain ⟨H, x, hv⟩ := hL v
  let φ := MvPolynomial.jetEval (gaugeSliceBasePoint b r) (gaugeSliceTangent H x)
  have hg (i : Q) : (genericGaugeMatrix (k := k) b r i).map φ =
      (Matrix.infinitesimalUnit (LinearMap.toMatrix' (H i))).val := by
    refine Matrix.ext fun s t ↦ ?_
    change MvPolynomial.jetEval (gaugeSliceBasePoint b r) (gaugeSliceTangent H x)
      (MvPolynomial.X (.inl ⟨i, s, t⟩)) =
        Matrix.firstJet (1 : Matrix (Fin (b i)) (Fin (b i)) k)
          (LinearMap.toMatrix' (H i)) s t
    rw [MvPolynomial.jetEval_X]
    apply TrivSqZeroExt.ext <;>
      simp [gaugeSliceBasePoint, gaugeSliceTangent, Matrix.firstJet,
        Matrix.one_apply, vertexCoords]
  have hs (i j : Q) (e : i ⟶ j) :
      (genericSliceMatrix f i j e).map φ =
        Matrix.firstJet (LinearMap.toMatrix' (B i j e))
          (fun s t ↦ L x ⟨⟨i, j, e⟩, s, t⟩) := by
    refine Matrix.ext fun s t ↦ ?_
    change MvPolynomial.jetEval _ _ (MvPolynomial.rename Sum.inr
      (MvPolynomial.affineCoordinates (arrowCoords b b k B) L ⟨⟨i, j, e⟩, s, t⟩)) = _
    rw [MvPolynomial.jetEval_rename]
    exact MvPolynomial.jetEval_affineCoordinates _ _ x _
  refine ⟨gaugeSliceTangent H x, ?_⟩
  rintro ⟨⟨i, j, e⟩, s, t⟩
  have h := map_gaugeSliceNumeratorMatrix f φ
    (fun i ↦ Matrix.infinitesimalUnit (LinearMap.toMatrix' (H i))) hg i j e
  change (gaugeSliceNumeratorMatrix f i j e).map φ s t = _
  rw [h, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.coe_infinitesimalUnit, Matrix.coe_inv_infinitesimalUnit, hs,
    Matrix.firstJet_mul, Matrix.firstJet_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  apply TrivSqZeroExt.ext
  · rfl
  · change (LinearMap.toMatrix' (H j) * LinearMap.toMatrix' (B i j e)) s t +
        L x ⟨⟨i, j, e⟩, s, t⟩ +
        (LinearMap.toMatrix' (B i j e) * -LinearMap.toMatrix' (H i)) s t =
          v ⟨⟨i, j, e⟩, s, t⟩
    rw [hv]
    change (LinearMap.toMatrix' (H j) * LinearMap.toMatrix' (B i j e)) s t +
        L x ⟨⟨i, j, e⟩, s, t⟩ +
        (LinearMap.toMatrix' (B i j e) * -LinearMap.toMatrix' (H i)) s t =
      -LinearMap.toMatrix' ((homDifferential B B H) i j e) s t +
        L x ⟨⟨i, j, e⟩, s, t⟩
    rw [homDifferential_apply, map_sub, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_comp]
    simp only [Matrix.sub_apply, Matrix.mul_neg, Matrix.neg_apply]
    ring

end Quiver.RepSpace.Reduction
