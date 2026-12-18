/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.GenericSourcePairing
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace
public import AFPublic.Shared.LinearAlgebra.Matrix.ClearedHomotopy
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.AffineExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.CircleBaseChange
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # The numerical trace estimate on the irreducible branch -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- Rational functions on the product of two copies of the source space. -/
abbrev TwoSourceField (a : Q.Vertex → ℕ) :=
  FractionRing (MvPolynomial (RepVar a ⊕ RepVar a) ℂ)

/-- Pick one of the two independent generic sources. -/
@[expose] def sourcePoint (a : Q.Vertex → ℕ) (ι : RepVar a → RepVar a ⊕ RepVar a) :
    CoordRep (TwoSourceField a) Q.Vertex a :=
  (arrowCoords a a _).symm fun i => algebraMap (MvPolynomial _ ℂ) _ (X (ι i))

open Classical in
/-- The matrices used for incidence are the usual right Schofield matrices
at the corresponding points over the function field. -/
theorem genericSourceMatrix_eq (τ : AIdx a b ≃ VIdx a b)
    (ι : RepVar a → RepVar a ⊕ RepVar a) :
    genericSourceMatrix τ ι = rightSchofieldMatrix τ (sourcePoint a ι) := by
  let φ : MvPolynomial (RepVar a ⊕ RepVar b) ℤ →+* TwoSourceRing a b :=
    genericOuter.comp ((rename ι).toRingHom.comp
      ((sumAlgEquiv ℂ (RepVar a) (RepVar b)).toRingHom.comp (map (Int.castRingHom ℂ))))
  have he : φ = rightSpecialization (b := b) (sourcePoint a ι) := by
    apply ringHom_ext
    · intro c
      exact DFunLike.congr_fun (RingHom.ext_int (φ.comp C)
        ((rightSpecialization (b := b) (sourcePoint a ι)).comp C)) c
    · rintro (i | j) <;>
        simp [φ, genericOuter, genericRight, rightSpecialization, sourcePoint]
  change φ.mapMatrix _ = _
  rw [he]
  rfl

/-- Every nonzero Ext class, in either orientation, is nonzero on at
least one determinant chart. This is the outstanding survival requirement. -/
@[expose] def SourceExtSurvival (τ : AIdx a b ≃ VIdx a b) : Prop :=
  let U := sourcePoint a Sum.inl
  let V := sourcePoint a Sum.inr
  let A := genericSourceMatrix τ Sum.inl
  let B := genericSourceMatrix τ Sum.inr
  (∀ ξ, ξ ∉ LinearMap.range (homDifferential U V) →
    SurvivesOnChart τ A B (sourceExtensionBlock τ ξ)) ∧
  (∀ η, η ∉ LinearMap.range (homDifferential V U) →
    SurvivesOnChart τ B A (sourceExtensionBlock τ η))

/-- The Euler lower bound in (7.2), with no Hom-vanishing assumption. -/
theorem scaled_ext_lower_bound {K : Type} [Field K] (a : Q.Vertex → ℕ) (m : ℕ)
    (U V : CoordRep K Q.Vertex (m • a)) :
    (m : ℤ) ^ 2 * (srcDeg a - 1) ≤ Module.finrank K (extSpace U V) := by
  have he := finrank_homSpace_sub_finrank_extSpace U V
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Pi.smul_apply,
    smul_eq_mul, Nat.cast_mul, eulerForm_mul_left, eulerForm_mul_right] at he
  unfold srcDeg
  rw [show ∀ x : ℤ, (m : ℤ) ^ 2 * (1 - x - 1) = -(m * (m * x)) by intro x; ring]
  rw [← he, neg_sub]
  exact sub_le_self _ (by positivity)

private theorem nonboundary_of_negative (h : 1 < srcDeg a) (m : ℕ) (hm : 0 < m)
    {K : Type} [Field K] (U V : CoordRep K Q.Vertex (m • a)) :
    ∃ η, η ∉ LinearMap.range (homDifferential U V) := by
  have he := scaled_ext_lower_bound a m U V
  have hpos : (0 : ℤ) < (m : ℤ) ^ 2 * (srcDeg a - 1) :=
    mul_pos (by positivity) (sub_pos.mpr h)
  by_contra! htop
  have hd : LinearMap.range (homDifferential U V) = ⊤ := eq_top_iff.mpr (fun x _ => htop x)
  have hc := (LinearMap.range (homDifferential U V)).finrank_quotient_add_finrank
  have hz : Module.finrank K (extSpace U V) = 0 := by
    unfold extSpace
    rw [hd, finrank_top] at hc
    rw [hd]
    exact Nat.add_right_cancel (hc.trans (Nat.zero_add _).symm)
  rw [hz] at he
  exact (not_lt_of_ge he) (by simpa using hpos)

open Classical in
private theorem source_trace_detects (τ : AIdx a b ≃ VIdx a b)
    (hneg : 1 < srcDeg a) (ha : Sincere a) (ht : PrimitiveDimension b)
    (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (hs : SourceExtSurvival τm) :
    let U := sourcePoint (m • a) Sum.inl
    let V := sourcePoint (m • a) Sum.inr
    let A := genericSourceMatrix τm Sum.inl
    let B := genericSourceMatrix τm Sum.inr
    ∃ η, ∀ ξ, ξ ∉ LinearMap.range (homDifferential U V) →
      sourceExtensionTrace τm U V η ξ ∉ Ideal.span {A.det, B.det} := by
  intro U V A B
  obtain ⟨η, hη⟩ := nonboundary_of_negative hneg m hm V U
  refine ⟨η, fun ξ hξ => ?_⟩
  have hG := hs.2 η hη
  have h := genericSource_trace_notMem τ ha ht hirr m hm τm _ _ (hs.1 ξ hξ) hG
  obtain ⟨Z, hz, _⟩ := hG
  have hle : Ideal.span {A.det, B.det} ≤ genericSourceIdeal τm :=
    fun x hx => (mem_genericSourceIdeal_iff τm Z hz x).mpr ⟨0, by rwa [pow_zero, one_mul]⟩
  intro he
  apply h
  rw [genericSourceMatrix_eq, genericSourceMatrix_eq]
  exact hle he

/-- The target rank over two generic sources equals the complex circle function. -/
theorem twoSource_target_finrank {d : Q.Vertex → ℕ} (τ : AIdx d b ≃ VIdx d b)
    (hd : Sincere d) (hb : Sincere b) (n : ℕ) (hn : 0 < n) :
    Module.finrank (TwoSourceField d)
      (semiInvariants (TwoSourceField d) b (n • coordLeftEulerWeight d)) =
        circ ℂ (n • d) b := by
  classical
  obtain ⟨τn⟩ := exists_schofieldIndex_nsmul (eulerForm_eq_zero_of_schofieldIndex τ) n
  have hnd (i) : (n • d) i ≠ 0 := (Nat.mul_pos hn (hd i)).ne'
  have hw : coordLeftEulerWeight (n • d) = n • coordLeftEulerWeight d := by
    rw [coordLeftEulerWeight_nsmul]
    congr 1
    funext i
    exact (coordLeftEulerWeight_eq_eulerForm d i).symm
  rw [← hw]
  exact Spanning.finrank_target_eq_circ_of_field_extension Q.increasing hnd
    (fun i => (hb i).ne') τn

theorem source_degree_trace_bound (τ : AIdx a b ≃ VIdx a b)
    (hneg : 1 < srcDeg a) (ha : Sincere a) (hsb : Sincere b)
    (ht : PrimitiveDimension b)
    (hirr : Irreducible (determinantPolynomial τ))
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (hs : SourceExtSurvival τm) :
    (m : ℤ) ^ 2 * (srcDeg a - 1) + 2 * (circ ℂ (m • a) b : ℤ) ≤
      (circ ℂ ((2 * m) • a) b : ℤ) + 1 := by
  classical
  let U := sourcePoint (m • a) Sum.inl
  let V := sourcePoint (m • a) Sum.inr
  obtain ⟨η, hη⟩ := source_trace_detects τ hneg ha ht hirr m hm τm hs
  obtain ⟨_, hb, hc⟩ := genericSourceMatrix_pair_of_irreducible τ ha ht hirr m hm τm
  have hw (ι : RepVar (m • a) → RepVar (m • a) ⊕ RepVar (m • a)) :
      (genericSourceMatrix τm ι).det ∈ semiInvariants (TwoSourceField (m • a)) b
        (coordLeftEulerWeight (m • a)) := by
    rw [genericSourceMatrix_eq, rightSchofieldMatrix_det]
    exact schofieldPolyRight_mem_semiInvariants _ _
  have hD := Spanning.determinantalSpanning_charZero_of_acyclic
    (k := TwoSourceField (m • a)) b Q.increasing
  have hbound := finrank_bound_of_trace_detection Q.increasing hD (hw Sum.inl) (hw Sum.inr)
    hb hc (LinearMap.range (homDifferential U V)) (sourceExtensionTrace τm U V η)
    (sourceExtensionTrace_mem τm U V η) hη
  have hd : Sincere (m • a) := fun i => Nat.mul_pos hm (ha i)
  have h1 := twoSource_target_finrank τm hd hsb 1 (by decide)
  rw [one_smul, one_smul] at h1
  have h2 := twoSource_target_finrank τm hd hsb 2 (by decide)
  rw [← mul_smul] at h2
  rw [h1, h2] at hbound
  have hlow := scaled_ext_lower_bound a m U V
  change Module.finrank _ (extSpace U V) + _ ≤ _ at hbound
  lia

open Classical in
/-- The outstanding vanishing condition on the actual polynomial cocycles of
one orientation. The cover includes all nonzero complex determinants and
the two generic determinants. -/
@[expose] def SourceSplittingVanishing (τ : AIdx a b ≃ VIdx a b)
    (ι κ : RepVar a → RepVar a ⊕ RepVar a) : Prop :=
  ∀ ξ : CoordRep (TwoSourceField a) Q.Vertex a,
    Matrix.SplittingCocycleVanishing (genericSourceMatrix τ ι) (genericSourceMatrix τ κ)
      (sourceExtensionBlock τ ξ)
      (fun U : {U : CoordRep ℂ Q.Vertex a // targetDeterminant τ U ≠ 0} =>
        genericChartValue τ U.val)

open Classical in
private theorem oriented_survival (τ : AIdx a b ≃ VIdx a b) (hb : Sincere b)
    (ι κ : RepVar a → RepVar a ⊕ RepVar a)
    (ha : (genericSourceMatrix τ ι).det ≠ 0)
    (hc : IsRelPrime (genericSourceMatrix τ ι).det (genericSourceMatrix τ κ).det)
    (hv : SourceSplittingVanishing τ ι κ) (ξ : CoordRep (TwoSourceField a) Q.Vertex a)
    (hξ : ξ ∉ LinearMap.range (homDifferential (sourcePoint a ι) (sourcePoint a κ))) :
    SurvivesOnChart τ (genericSourceMatrix τ ι) (genericSourceMatrix τ κ)
      (sourceExtensionBlock τ ξ) := by
  by_contra hn
  have hl (U : {U : CoordRep ℂ Q.Vertex a // targetDeterminant τ U ≠ 0}) :
      ∃ (n : ℕ) (S T : Matrix (AIdx a b) (AIdx a b) (TwoSourceRing a b)),
        (genericChartValue τ U.val ^ n) • sourceExtensionBlock τ ξ =
          genericSourceMatrix τ ι * S + T * genericSourceMatrix τ κ :=
    by_contra fun h => hn ⟨U.val, U.property, h⟩
  obtain ⟨⟨S, T⟩, he⟩ :=
    Matrix.boundary_of_splittingCocycleVanishing _ _ ha hc _ _ (hv ξ) hl
  rw [genericSourceMatrix_eq, genericSourceMatrix_eq] at he
  exact hξ (Spanning.sourceExtensionBlock_reflects_boundary (height := Q.height)
    (fun i j e => Q.increasing i j ⟨e⟩) hb τ _ _ ξ S T he.symm)

open Classical in
/-- Reduction of source survival to regular primitives on the determinant
cover. Coprimality, polynomial extension and affine injection are proved. -/
theorem sourceExtSurvival_of_splittingVanishing (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (h : SourceSplittingVanishing τm Sum.inl Sum.inr)
    (h' : SourceSplittingVanishing τm Sum.inr Sum.inl) : SourceExtSurvival τm := by
  obtain ⟨ha, hb, hc⟩ := genericSourceMatrix_pair τ hp m hm τm
  exact ⟨oriented_survival τm hp.2.2.1 _ _ ha hc h,
    oriented_survival τm hp.2.2.1 _ _ hb hc.symm h'⟩

end StretchedLRFiniteness.Skeleton
