/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveInterpolation.FixedBasis
public import AFPublic.Shared.RingTheory.CurveJets.RegularLog
import AFPublic.Shared.RingTheory.CurveSections.DiagonalEvaluation
import AFPublic.Shared.RingTheory.CurveSections.MovingRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Choose

/-! # Interpolation at the mark and at moving points on a product chart -/

public section

namespace Derivation.LineFrame

open ParameterCurve Matrix

variable {E : Type} [Field E]

/-- Vanishing at a point does not depend on the local generator. -/
theorem vanish_transfer {C : Subring E} {A G : LineFrame E} (hc : ∀ k m, G.z k * A.w m ∈ C)
    {x : E} (hx : ∀ m, A.z m * x ∈ C) : ∃ h : ∀ k, G.z k * x ∈ C,
      ∀ {R : Type} [CommRing R] (Q : C →+* R), (∀ m, Q ⟨_, hx m⟩ = 0) → ∀ k, Q ⟨_, h k⟩ = 0 := by
  have he (k) : G.z k * x = ∑ m, (G.z k * A.w m) * (A.z m * x) := by
    conv_lhs => rw [← A.frame_sum x]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hmem (k) : G.z k * x ∈ C := he k ▸ C.sum_mem fun m _ ↦ C.mul_mem (hc k m) (hx m)
  refine ⟨hmem, fun Q hq k ↦ ?_⟩
  have : (⟨_, hmem k⟩ : C) = ∑ m, (⟨_, hc k m⟩ : C) * ⟨_, hx m⟩ :=
    Subtype.ext (by push_cast; exact he k)
  rw [this, map_sum]
  simp only [map_mul, hq, mul_zero, Finset.sum_const_zero]

/-- A diagonal pairing with nonzero value detects vanishing in all coordinates. -/
theorem vanish_of_diagonal {C : Subring E} {R : Type} [Field R] (Q : C →+* R)
    {A : LineFrame E} (g : ∀ i j, A.z i * A.w j ∈ C) {x : E} (hx : ∀ m, A.z m * x ∈ C)
    (a : Fin A.n) (ha : Q ⟨_, g a a⟩ ≠ 0) (h : Q ⟨_, hx a⟩ = 0) : ∀ m, Q ⟨_, hx m⟩ = 0 := by
  intro m
  have he : (⟨_, g a a⟩ : C) * ⟨_, hx m⟩ = (⟨_, g m a⟩ : C) * ⟨_, hx a⟩ :=
    Subtype.ext (by push_cast; ring)
  have hq := congrArg Q he
  rw [map_mul, map_mul, h, mul_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_left ha

variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra F E]

/-- Generic sections vanishing at every moving point. -/
@[expose] def movingSections {U : Subring E} {r : ℕ} (G H : LineFrame E) (V : Subring E)
    (Q : Fin (r + 1) → chart (⊤ : Subalgebra K F) U →+* F) : Set E :=
  {s | s ∈ Submodule.span F (genericSections K F G H U V) ∧
    ∃ h : ∀ i, G.z i * s ∈ chart (⊤ : Subalgebra K F) U,
      ∀ l : Fin (r + 1), l ≠ 0 → ∀ i, Q l ⟨_, h i⟩ = 0}

/-- The nonzero vanishing sections of which all others are multiples. -/
@[expose] def movingLine {U : Subring E} {r : ℕ} (G H : LineFrame E) (V : Subring E)
    (Q : Fin (r + 1) → chart (⊤ : Subalgebra K F) U →+* F) : Set E :=
  {s | s ≠ 0 ∧ s ∈ movingSections G H V Q ∧
    ∀ s' ∈ movingSections G H V Q, ∃ a : F, s' = algebraMap F E a * s}

theorem movingLine_proportional {U : Subring E} {r : ℕ} (G H : LineFrame E) (V : Subring E)
    (Q : Fin (r + 1) → chart (⊤ : Subalgebra K F) U →+* F) :
    ∀ s ∈ movingLine G H V Q, ∀ s' ∈ movingLine G H V Q,
      ∃ a : F, a ≠ 0 ∧ s' = algebraMap F E a * s := by
  rintro s ⟨_, _, h⟩ s' ⟨hs', hm, _⟩
  obtain ⟨a, rfl⟩ := h s' hm
  exact ⟨a, fun ha ↦ hs' (by rw [ha, map_zero, zero_mul]), rfl⟩

/-- Reduction of a local basis gives the evaluation matrix at the mark and the moving
points. It is invertible on the fiber, so the section with marked value one and
zeros at the moving points is defined over the base chart and spans the common
generic line. Its logarithmic correction is therefore regular. -/
theorem moving_local_system {K F E : Type} [Field K] [CharZero K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    {B : Subalgebra K F} [IsFractionRing B F] {U V W : Subalgebra K E} {t : E}
    {A C G H D L : LineFrame E} {y : B →ₐ[K] K} {f : chart B W.toSubring →+* E}
    {p : U →ₐ[K] DualNumber K} (h : ReciprocalBounds U V W t)
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (hw : W ≤ T.toSubalgebra)
    (g : A.Compatible A (chart B U.toSubring)) (k : C.Compatible C (chart B V.toSubring))
    (c : A.Compatible C (chart B W.toSubring))
    (hg : G.Compatible A (chart (⊤ : Subalgebra K F) U.toSubring))
    (hh : H.Compatible C (chart (⊤ : Subalgebra K F) V.toSubring))
    (m : ℕ) (hsections :
      let C' := C.scale (t ^ m) (pow_ne_zero m h.ne)
      let I := A.frameModule B U.toSubring
      let J := C'.frameModule B V.toSubring
      C'.Compatible C' (chart B V.toSubring) ∧ A.Compatible C' (chart B W.toSubring) ∧
      (∀ i, A.w i ∈ J) ∧ I ⊔ J = A.frameModule B W.toSubring ∧
      Module.Projective B ↥(I ⊓ J) ∧ Module.Finite B ↥(I ⊓ J))
    (hf : EvaluatesAt y f) (hl : ∀ b : B, y b ≠ 0 → IsUnit b)
    (j : BaseJet F p) [Ring.DimensionLEOne U]
    (g₀ : D.Compatible D U.toSubring) (e : Fin D.n ≃ Fin A.n) (d : Fin L.n ≃ Fin C.n)
    (hmat : ∀ i j, D.z i * D.w j = f ⟨_, chart_mono le_rfl h.first (g.1 (e i) (e j))⟩)
    (hmat' : ∀ i j, L.z i * L.w j = f ⟨_, chart_mono le_rfl h.second (k.1 (d i) (d j))⟩)
    (hcross : ∀ j i, L.z j * D.w i = f ⟨_, c.2 (d j) (e i)⟩)
    (r : ℕ) (hN : r + 1 = Module.finrank F (Submodule.span F (genericSections K F G
      (H.scale (t ^ m) (pow_ne_zero m h.ne)) U.toSubring V.toSubring)))
    (points : Fin (r + 1) → U →ₐ[K] K)
    (Q : Fin (r + 1) → chart (⊤ : Subalgebra K F) U.toSubring →+* F)
    (hF : ∀ l a, Q l ⟨algebraMap F E a, Subring.subset_closure (Or.inl ⟨a, trivial, rfl⟩)⟩ = a)
    (q : Fin (r + 1) → chart B U.toSubring →+* B)
    (hq : ∀ l (z : chart B U.toSubring),
      (q l z : F) = Q l ⟨_, chart_mono le_top le_rfl z.property⟩)
    (hev : ∀ l (z : chart B U.toSubring)
      (hz : f ⟨_, chart_mono le_rfl h.first z.property⟩ ∈ U),
      y (q l z) = points l ⟨_, hz⟩)
    (hjet : ∀ z, (q 0 z : F) = (j.J ⟨_, chart_mono le_top le_rfl z.property⟩).fst)
    (hmove : ∀ l : Fin (r + 1), 0 < l.val → ∃ (Y : Derivation ℤ E E) (c : E)
      (hY : ∀ z ∈ U, Y z ∈ U) (π : U), c - D.theta Y ∈ U ∧
      (let S := D.fiberModule U ⊓ (L.scale (t ^ m) (pow_ne_zero m h.ne)).fiberModule V
        ∀ x ∈ S, Y x - c * x ∈ S) ∧
      (∀ l' < l, ∀ z : U, points l' z = 0 → points l' ⟨Y z, hY _ z.property⟩ = 0) ∧
      points l π = 0 ∧ points l ⟨Y π, hY _ π.property⟩ ≠ 0)
    {u δ : E} (hu : u ≠ 0) (hδ : δ ∈ chart B U.toSubring)
    (hn : (j.J ⟨δ, chart_mono le_top le_rfl hδ⟩).fst ≠ 0)
    (hi : (j.J ⟨δ, chart_mono le_top le_rfl hδ⟩).fst⁻¹ ∈ B)
    (hw' : ∀ i, δ * (A.w i / u) ∈ chart B U.toSubring)
    (hz : ∀ i, A.z i * u ∈ chart B U.toSubring)
    {t₀ t₁ : F}
    (hlog : ∀ z ∈ movingLine G (H.scale (t ^ m) (pow_ne_zero m h.ne)) V.toSubring Q,
      ∀ v, HasLog j.J (z / u) v → t₀ = t₁ - v) :
    t₀ - t₁ ∈ B := by
  obtain ⟨b, s, hb, hspan, hli, hsp, hwD, he⟩ :=
    fixed_basis h T hd hw g k c hg hh m hsections hf hl g₀ e d hmat hmat' hcross (r + 1) hN
  set P : Submodule K E :=
    D.fiberModule U ⊓ (L.scale (t ^ m) (pow_ne_zero m h.ne)).fiberModule V with hP
  choose a ha using fun l ↦ diagonal_evaluation (points l) g₀
  have hcoord (i l) : A.z i * b l ∈ chart B U.toSubring := mem_frameModule.mp (hb l).1 i
  have hsP (l) : s l ∈ P := by
    rw [← hsp]
    exact Submodule.subset_span (Set.mem_range_self l)
  let Mx : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun l i ↦ points l ⟨_, (hsP i).1 (a l)⟩
  -- the evaluation matrix on the fiber is invertible
  have hdet : Mx.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let σ := ∑ i, v i • s i
    have hσ : σ ∈ P := P.sum_mem fun i _ ↦ P.smul_mem _ (hsP i)
    have hcoef (i') : (⟨_, hσ.1 i'⟩ : U) = ∑ i, v i • (⟨_, (hsP i).1 i'⟩ : U) :=
      Subtype.ext (by simp [σ, Finset.mul_sum])
    have hvan (l) : ∀ i', points l ⟨_, hσ.1 i'⟩ = 0 := by
      refine (diagonal_vanish (points l) g₀ (a l) (ha l) hσ.1).mp ?_
      have hl := congrFun hMv l
      rw [hcoef, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hl
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        mul_comm]
      rfl
    have : FiniteDimensional K P := hsp ▸ FiniteDimensional.span_of_finite K (Set.finite_range s)
    have hdim : Module.finrank K P = r + 1 := by
      rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
    have h0 := rows_injective g₀ P hdim (fun x hx ↦ hx.1) hwD points hmove σ hσ hvan
    exact hv (funext (Fintype.linearIndependent_iff.mp hli v h0))
  -- the same matrix over the base chart has a unit determinant
  let R : Matrix (Fin (r + 1)) (Fin (r + 1)) B :=
    Matrix.of fun l i ↦ q l ⟨_, hcoord (e (a l)) i⟩
  have hred : R.map y = Mx := by
    ext l i
    have hz : f ⟨_, chart_mono le_rfl h.first (hcoord (e (a l)) i)⟩ ∈ U := by
      rw [← he i (a l)]
      exact (hsP i).1 (a l)
    exact (hev l ⟨_, hcoord (e (a l)) i⟩ hz).trans
      (congrArg (points l) (Subtype.ext (he i (a l)).symm))
  have hunit : IsUnit R.det := hl _ (by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    change (R.map y).det ≠ 0
    rwa [hred])
  have hcB (x : B) : algebraMap F E x ∈ chart B U.toSubring :=
    Subring.subset_closure (Or.inl ⟨_, x.property, rfl⟩)
  have hQB (l) (x : B) : q l ⟨_, hcB x⟩ = x := Subtype.ext ((hq l _).trans (hF l x))
  -- the section with marked value one and zeros at the moving points
  let c₀ : Fin (r + 1) → B := R⁻¹ *ᵥ Pi.single 0 1
  have hRc : R *ᵥ c₀ = Pi.single 0 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let σ : E := ∑ i, algebraMap F E (c₀ i) * b i
  have hσ (k) : A.z k * σ ∈ chart B U.toSubring := by
    simp only [σ, Finset.mul_sum, mul_left_comm (A.z k)]
    exact sum_mem fun i _ ↦ mul_mem (hcB _) (hcoord k i)
  have hrow (l) : q l ⟨_, hσ (e (a l))⟩ = (Pi.single 0 1 : Fin (r + 1) → B) l := by
    have : (⟨_, hσ (e (a l))⟩ : chart B U.toSubring) =
        ∑ i, ⟨_, hcB (c₀ i)⟩ * ⟨_, hcoord (e (a l)) i⟩ :=
      Subtype.ext (by push_cast; simp only [σ, Finset.mul_sum, mul_left_comm])
    rw [this, map_sum, ← hRc]
    change _ = ∑ i, R l i * c₀ i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hQB, mul_comm]
    rfl
  have he1 : (j.J ⟨_, chart_mono le_top le_rfl (hσ (e (a 0)))⟩).fst = 1 :=
    (hjet ⟨_, hσ (e (a 0))⟩).symm.trans (by rw [hrow]; simp)
  obtain ⟨v, hvB, hv⟩ := j.regular_log B A hu hδ hn hi hw' hσ (e (a 0)) (hz _) he1
  rw [hlog σ ?_ v hv, sub_right_comm, sub_self, zero_sub]
  · exact B.neg_mem hvB
  -- this section spans the vanishing generic sections
  have hdiag (l) : Q l ⟨_, chart_mono le_top le_rfl (g.1 (e (a l)) (e (a l)))⟩ ≠ 0 := by
    intro h0
    have h0 : q l ⟨_, g.1 (e (a l)) (e (a l))⟩ = 0 := Subtype.ext ((hq l _).trans h0)
    apply ha l
    have hz : f ⟨_, chart_mono le_rfl h.first (g.1 (e (a l)) (e (a l)))⟩ ∈ U := by
      rw [← hmat]
      exact g₀.1 _ _
    rw [show (⟨_, g₀.1 (a l) (a l)⟩ : U) = ⟨_, hz⟩ from Subtype.ext (hmat _ _),
      ← hev l ⟨_, g.1 (e (a l)) (e (a l))⟩ hz, h0, map_zero]
  have hvanA (l : Fin (r + 1)) (hl0 : l ≠ 0) (k) :
      Q l ⟨_, chart_mono le_top le_rfl (hσ k)⟩ = 0 := by
    refine vanish_of_diagonal (Q l) (fun i j ↦ chart_mono le_top le_rfl (g.1 i j))
      (fun m ↦ chart_mono le_top le_rfl (hσ m)) (e (a l)) (hdiag l) ?_ k
    exact (hq l ⟨_, hσ _⟩).symm.trans (by rw [hrow, Pi.single_eq_of_ne hl0]; rfl)
  have hRF : (R.map B.val).det ≠ 0 := by
    rw [show (R.map B.val).det = (R.det : F) from (RingHom.map_det B.val.toRingHom R).symm]
    exact fun h0 ↦ hunit.ne_zero (Subtype.ext h0)
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · have h1 := hrow 0
    rw [show (⟨_, hσ (e (a 0))⟩ : chart B U.toSubring) = 0 from
      Subtype.ext (by simp [h0]), map_zero, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  · refine ⟨?_, ?_⟩
    · rw [← hspan]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · obtain ⟨hG, h0⟩ := vanish_transfer (fun k m ↦ hg.1 k m)
        (fun m ↦ chart_mono le_top le_rfl (hσ m))
      exact ⟨hG, fun l hl0 ↦ h0 (Q l) (hvanA l hl0)⟩
  · rintro τ ⟨hτ, hG, hτG⟩
    rw [← hspan] at hτ
    obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hτ
    obtain ⟨hA, hA0⟩ := vanish_transfer (fun k m ↦ hg.2 k m) hG
    have hcF (x : F) : algebraMap F E x ∈ chart (⊤ : Subalgebra K F) U.toSubring :=
      Subring.subset_closure (Or.inl ⟨x, trivial, rfl⟩)
    have hval (l) : Q l ⟨_, hA (e (a l))⟩ = (R.map B.val *ᵥ c') l := by
      have : (⟨_, hA (e (a l))⟩ : chart (⊤ : Subalgebra K F) U.toSubring) =
          ∑ i, ⟨_, hcF (c' i)⟩ * ⟨_, chart_mono le_top le_rfl (hcoord (e (a l)) i)⟩ :=
        Subtype.ext (by push_cast; simp only [Finset.mul_sum, Algebra.smul_def, mul_left_comm])
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, hF, mul_comm]
      exact congrArg (· * c' i) (hq l ⟨_, hcoord (e (a l)) i⟩).symm
    let cF : Fin (r + 1) → F := fun i ↦ (c₀ i : F)
    have hRcF : R.map B.val *ᵥ cF = Pi.single 0 1 := by
      funext l
      have := RingHom.map_mulVec B.val.toRingHom R c₀ l
      rw [hRc] at this
      refine this.symm.trans ?_
      by_cases hl0 : l = 0 <;> simp [hl0, Pi.single_eq_of_ne]
    let μ := (R.map B.val *ᵥ c') 0
    have hz : R.map B.val *ᵥ (c' - μ • cF) = 0 := by
      funext l
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hRcF]
      by_cases hl0 : l = 0
      · subst hl0
        simp [μ]
      · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hl0, smul_zero, sub_zero,
          Pi.zero_apply, ← hval]
        exact hA0 (Q l) (hτG l hl0) _
    have hc' : c' = μ • cF := sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hRF hz)
    refine ⟨μ, ?_⟩
    change _ = algebraMap F E μ * ∑ i, algebraMap F E (c₀ i) * b i
    rw [hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul, mul_assoc]

end Derivation.LineFrame
