/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayGaugeNumerator
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayHomogenization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayPrincipalJets
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Injective restriction of semi-invariants to an affine transverse slice -/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

open Module

variable {k Q : Type} [Field k] [CharZero k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Restriction to an affine transverse slice is injective on each complete
semi-invariant weight space. -/
theorem affineSliceRestriction_injective {b : Q → ℕ} (B : CoordRep k Q b)
    (r : ℕ) (L : (Fin r → k) →ₗ[k] (RepVar b → k))
    (hL : ∀ v : RepVar b → k,
      ∃ (H : VertexMaps k Q (fun i ↦ Fin (b i) → k) (fun i ↦ Fin (b i) → k))
        (x : Fin r → k), v = arrowCoords b b k (-(homDifferential B B H)) + L x)
    (theta : Q → ℤ) :
    Function.Injective ((MvPolynomial.aeval
      (MvPolynomial.affineCoordinates (arrowCoords b b k B) L)).toLinearMap.comp
        (semiInvariants k b theta).subtype) := by
  classical
  let f := MvPolynomial.affineCoordinates (arrowCoords b b k B) L
  let d := genericGaugeDenominator (k := k) b r
  let N := gaugeSliceNumerator f
  have hA := algebraicIndependent_auxiliaryGaugeSlice B r L hL
  have hd : d ≠ 0 := by
    intro h
    have he := eval_genericGaugeDenominator_base (k := k) b r
    change MvPolynomial.eval (gaugeSliceBasePoint b r) d = 1 at he
    rw [h, map_zero] at he
    exact zero_ne_one he
  refine LinearMap.ker_eq_bot.mp (bot_unique fun p hp ↦ Subtype.ext ?_)
  change p.val = 0
  have hp0 : MvPolynomial.aeval f p.val = 0 := hp
  apply MvPolynomial.eq_zero_of_homogeneousLift_relation
    (MvPolynomial.rename (some : GaugeSliceVar b r → Option (GaugeSliceVar b r)))
    (MvPolynomial.X none) d N hA p.val
  refine MvPolynomial.eq_zero_of_eval_eq_zero_on_principal hd fun x hx ↦ ?_
  let φ : MvPolynomial (GaugeSliceVar b r) k →ₐ[k] k := MvPolynomial.aeval x
  have hprod : (∏ i, ((genericGaugeMatrix (k := k) b r i).map φ).det) ≠ 0 := by
    simpa only [d, genericGaugeDenominator, map_prod, RingHom.map_det,
      RingHom.mapMatrix_apply, φ, MvPolynomial.aeval_eq_eval] using hx
  let g : ∀ i, Matrix.GeneralLinearGroup (Fin (b i)) k := fun i ↦
    Matrix.GeneralLinearGroup.mkOfDetNeZero ((genericGaugeMatrix b r i).map φ)
      ((Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ _))
  have hg (i : Q) : (genericGaugeMatrix b r i).map φ = (g i).val := rfl
  let u : RepVar b → k := fun c ↦ MvPolynomial.eval (x ∘ Sum.inr) (f c)
  let w := inverseGaugeCoords b (linearGaugeOfMatrices g⁻¹) u
  have hu : MvPolynomial.eval u p.val = 0 := by
    have h := congrArg (MvPolynomial.aeval (x ∘ Sum.inr)) hp0
    rw [MvPolynomial.comp_aeval_apply] at h
    simpa only [map_zero, MvPolynomial.aeval_eq_eval, u] using h
  have hw : MvPolynomial.eval w p.val = 0 := by
    have h := congrArg (MvPolynomial.eval u) (p.property (linearGaugeOfMatrices g⁻¹))
    rw [eval_polynomialGaugePullback] at h
    simpa only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hu,
      mul_zero] using h
  have hN (c : RepVar b) : φ (N c) = φ d * w c := by
    rcases c with ⟨⟨i, j, e⟩, s, t⟩
    have h := map_gaugeSliceNumeratorMatrix f φ g hg i j e
    have hs : (genericSliceMatrix f i j e).map φ =
        Matrix.of (fun s t ↦ u ⟨⟨i, j, e⟩, s, t⟩) := by
      ext s t
      simp only [genericSliceMatrix, Matrix.map_apply, φ, MvPolynomial.eval_rename,
        u, Function.comp_def, MvPolynomial.aeval_eq_eval, Matrix.of_apply]
    have hcoords := inverseGaugeCoords_linearGaugeOfMatrices g⁻¹ u
      (⟨⟨i, j, e⟩, s, t⟩ : RepVar b)
    change (gaugeSliceNumeratorMatrix f i j e).map φ s t = _
    rw [h, Matrix.smul_apply, smul_eq_mul, hs]
    congr 1
    simpa only [w, Pi.inv_apply, inv_inv] using hcoords.symm
  change MvPolynomial.aeval x
    (MvPolynomial.aeval (Option.elim' d N)
      (MvPolynomial.homogeneousLift p.val.totalDegree p.val)) = 0
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i ↦ MvPolynomial.aeval x (Option.elim' d N i)) =
      Option.elim' (φ d) (fun c ↦ φ d * w c) := by
    funext i
    cases i with
    | none => rfl
    | some c => exact hN c
  rw [he, MvPolynomial.aeval_homogeneousLift_mul _ _ le_rfl]
  change φ d ^ p.val.totalDegree * MvPolynomial.eval w p.val = 0
  rw [hw, mul_zero]

open LittlewoodRichardson

/-- The upper stable-ray degree comparison is purely algebraic, conditional only
on the common DW spanning package in the two acyclic orientations. -/
theorem lrDim_le_stable_ext_of_spanning
    {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning ℂ a)
    (hDop : ∀ a : Qᵒᵖ → ℕ, DeterminantalSpanning ℂ a) {a b : Q → ℕ}
    {B : CoordRep ℂ Q b} (hB : IsDimensionStable (leftEulerWeight a) B)
    {lam mu nu : YoungDiagram} (hreal : ReciprocalLRRealization a b lam mu nu) :
    lrDim lam.transpose mu.transpose nu.transpose ≤ finrank ℂ (extSpace B B) := by
  classical
  obtain ⟨L, hL⟩ := exists_transverse_linearSlice B
  exact lrDim_le_stable_ext_of_injective_affineRestriction
    (circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop)
    hQ hD hDop hB hreal (MvPolynomial.affineCoordinates (arrowCoords b b ℂ B) L)
    (MvPolynomial.totalDegree_affineCoordinates_le _ L)
    fun _ ↦ affineSliceRestriction_injective B _ L hL _

end Quiver.RepSpace.Reduction
