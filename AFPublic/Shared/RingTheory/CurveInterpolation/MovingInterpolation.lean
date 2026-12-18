/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.MarkedSpread
public import AFPublic.Shared.RingTheory.CurveInterpolation.MovingCover
import AFPublic.Shared.RingTheory.Branch.NormalizedCurve
import AFPublic.Shared.RingTheory.CurveInterpolation.FixedPoints
import AFPublic.Shared.RingTheory.CurveInterpolation.FixedProduct
import AFPublic.Shared.RingTheory.CurveInterpolation.MovingLocal
import AFPublic.Shared.RingTheory.CurveInterpolation.MovingVelocity
import AFPublic.Shared.RingTheory.CurveInterpolation.JetDenominator
import AFPublic.Shared.RingTheory.CurveInterpolation.ProductFrames
import AFPublic.Shared.RingTheory.CurveInterpolation.UniformTwist
import AFPublic.Shared.RingTheory.CurveJets.ProductLog
import AFPublic.Shared.RingTheory.CurveProduct.JetMap
import AFPublic.Shared.RingTheory.CurveProduct.ProductField
import AFPublic.Shared.RingTheory.Derivation.ChartEvaluation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Choose

/-! # Moving samples on one normalized marked curve over a product field -/

public section

namespace CechCube

open ParameterCurve Derivation.LineFrame

private theorem rank_pos {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] {G H A C : Derivation.LineFrame E} {U V : Subring E}
    (hg : G.Compatible A (chart (⊤ : Subalgebra K F) U))
    (hh : H.Compatible C (chart (⊤ : Subalgebra K F) V))
    (ga : A.Compatible A (chart (⊤ : Subalgebra K F) U))
    (hw : ∀ i, A.w i ∈ C.frameModule (⊤ : Subalgebra K F) V)
    (hfin : Module.Finite (⊤ : Subalgebra K F)
      ↥(A.frameModule (⊤ : Subalgebra K F) U ⊓ C.frameModule (⊤ : Subalgebra K F) V)) :
    0 < Module.finrank F (Submodule.span F (genericSections K F G H U V)) := by
  let B := (⊤ : Subalgebra K F)
  let I := A.frameModule B U ⊓ C.frameModule B V
  have hf : Module.Finite F (Submodule.span F (I : Set E)) := by
    obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp hfin)
    change Module.Finite F (Submodule.span F (↑(A.frameModule B U ⊓ C.frameModule B V) : Set E))
    rw [← he, Submodule.span_span_of_tower]
    exact Module.Finite.of_fg (Submodule.fg_span hs)
  unfold genericSections
  rw [hg.frame_eq, hh.frame_eq]
  change 0 < Module.finrank F (Submodule.span F (I : Set E))
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (A.unit.trans_ne one_ne_zero)
  have hmem : A.w i ∈ I := ⟨mem_frameModule.mpr (fun l ↦ ga.1 l i), hw i⟩
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_, Submodule.subset_span hmem⟩,
      fun h ↦ (left_ne_zero_of_mul hi) (congrArg Subtype.val h)⟩

/-- On one normalized auxiliary curve take the mark and one moving sample less than
the rank. Where the samples move freely, the section with marked value one and
zeros at the samples spans a common generic line, so its correction is regular. -/
theorem moving_interpolation :
  ∀ (F E : Type) [Field F] [Algebra ℂ F] [Field E] [Algebra ℂ E] [Algebra F E]
    [IsScalarTower ℂ F E] (I : Type) [Finite I] (w : I → F) (Z : Derivation ℤ F F)
    (M : MarkedFrames ℂ w Z E), M.Normalized → ∀ (J : Type) [Finite J] [Nonempty J]
    (A : J → Subalgebra ℂ F) (l : J → I), (∀ j, w (l j) ≠ 0) →
    (∀ j, M.Good (l j) (A j)) →
    ∀ (R : Type) [Field R] [Algebra ℂ R] (n : ℕ) [NeZero n] (e : Fin n → F →ₐ[ℂ] R),
      MovingSystem A e (fun j ↦ -(Z (w (l j)) / w (l j))) := by
  classical
  intro F E _ _ _ _ _ _ I _ w Z M hnorm J _ _ A l hl hgood R _ _ n _ e
  let := Fintype.ofFinite I
  choose d hd data using hgood
  choose G H hg hh hc g h hz hw using fun i ↦ (data i).2.2
  obtain ⟨p, j, hj⟩ := M.marked_jet
  let a := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp p
  obtain ⟨m, ω, θ, S, hs, _, hω, hsplit⟩ :=
    chart_connection_forms A M.U M.V M.W M.bounds.first M.bounds.second
      M.T M.disjoint M.overlap M.D M.extend M.fixed hg hh hc M.projected
  obtain ⟨D, _, _, _, _, η, f, hd', he, hf⟩ :=
    curve_product_field M.T M.disjoint M.compositum e
  have ht := M.bounds.map η
  have ht' := M.inverse.map η
  rw [map_inv₀] at ht'
  have hW : M.W.map η ≤ (M.T.map η).toSubalgebra := Subalgebra.map_mono M.overlap
  have hfW (r) : ∀ z ∈ M.W, f r z = η z := fun z hz ↦ hf r z (M.overlap hz)
  have hfU (r) : ∀ z ∈ M.U, f r z = η z := fun z hz ↦ hfW r z (M.bounds.first hz)
  have hfV (r) : ∀ z ∈ M.V, f r z = η z := fun z hz ↦ hfW r z (M.bounds.second hz)
  obtain ⟨q, J', hq, hq'⟩ :=
    product_jet M.T η hd' (M.bounds.first.trans M.overlap) p f hf
  let a' := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp q
  have ha (z : M.U) : a' ⟨_, z, z.property, rfl⟩ = a z :=
    congrArg TrivSqZeroExt.fst (hq z)
  obtain ⟨G', b', gw, gz⟩ := mapped_product f (fun _ ↦ M.A)
  obtain ⟨H', c', hw', hz'⟩ := mapped_product f (fun _ ↦ M.B)
  choose C b cw cz using fun u : Fin n → J ↦ mapped_product f (fun r ↦ G (u r))
  choose L c lw lz using fun u : Fin n → J ↦ mapped_product f (fun r ↦ H (u r))
  have hcharts (u : Fin n → J) (B : Subalgebra ℂ R)
      (hb : ∀ r, ∀ z ∈ A (u r), e r z ∈ B) :
      (C u).Compatible (C u) (chart B (M.U.map η).toSubring) ∧
      (L u).Compatible (L u) (chart B (M.V.map η).toSubring) ∧
      (C u).Compatible (L u) (chart B (M.W.map η).toSubring) := by
    refine ⟨mapped_compatible e f η he hfU hb (b u) (b u) (cw u) (cz u) (cw u) (cz u)
      (fun r ↦ g (u r)), mapped_compatible e f η he hfV hb (c u) (c u) (lw u) (lz u)
      (lw u) (lz u) (fun r ↦ h (u r)), mapped_compatible e f η he hfW hb (b u) (c u)
      (cw u) (cz u) (lw u) (lz u) (fun r ↦ hc (u r))⟩
  obtain ⟨M₀, hM⟩ := uniform_twist ht ht' (M.T.map η) hd' hW e A C L hcharts
  let H₀ := H'.scale (η M.t ^ M₀) (pow_ne_zero M₀ ht.ne)
  let N := Module.finrank R (Submodule.span R (genericSections ℂ R G' H₀
    (M.U.map η).toSubring (M.V.map η).toSubring))
  have htop (u : Fin n → J) (r) (z : F) (_ : z ∈ A (u r)) :
      e r z ∈ (⊤ : Subalgebra ℂ R) := trivial
  have htop' (r : Fin n) (z : F) (_ : z ∈ (⊤ : Subalgebra ℂ F)) :
      e r z ∈ (⊤ : Subalgebra ℂ R) := trivial
  have hG (u) := mapped_compatible e f η he hfU htop' b' (b u) gw gz (cw u) (cz u)
    (fun r ↦ hg (u r))
  have hH (u) := mapped_compatible e f η he hfV htop' c' (c u) hw' hz' (lw u) (lz u)
    (fun r ↦ hh (u r))
  have hn : 0 < N := by
    let u : Fin n → J := fun _ ↦ Classical.arbitrary J
    obtain ⟨_, _, hw, _, _, hfin⟩ := hM u ⊤ (htop u)
    exact rank_pos (hG u) ((hH u).scale_both (pow_ne_zero M₀ ht.ne))
      (hcharts u ⊤ (htop u)).1 hw hfin
  obtain ⟨hint, hdim, hpts⟩ := hnorm.curve η
  obtain ⟨s, hfin, hlift⟩ :=
    moving_velocity M.U M.V M.first M.second a M.t M.bounds.param hint S hs η
  refine ⟨N - 1, m, ω, θ, s, hfin, hω, ?_⟩
  intro k _ _ _ hk x
  choose pt hpt using fun i ↦ hpts (x i)
  let points : Fin (N - 1 + 1) → M.U.map η →ₐ[ℂ] ℂ := Fin.cons a' pt
  choose Q hF hbase using fun i ↦
    fixed_point_value (M.T.map η) hd' (ht.first.trans hW) (points i)
  obtain ⟨t₀, hlog⟩ := M.common_correction hj J' e f he hq'
    (movingLine G' H₀ (M.V.map η).toSubring Q) (movingLine_proportional _ _ _ _)
  refine ⟨t₀, ?_⟩
  intro u B _ ρ y hρ hy d₀ β hβ hfree
  have hb (r) (z) (hz : z ∈ A (u r)) : e r z ∈ B :=
    (hy r ⟨z, hz⟩).choose_spec.1 ▸ (hy r ⟨z, hz⟩).choose.property
  obtain ⟨g₁, h₁, c₁⟩ := hcharts u B hb
  obtain ⟨f₀, hf₀, hvel⟩ := hsplit n u y
  obtain ⟨f₁, hf₁⟩ := chart_evaluation B (M.W.map η) (M.T.map η) hd' hW ρ
  have hf₁' : EvaluatesAt ρ f₁ := hf₁
  have htU : η M.t ∈ M.U.map η := ⟨M.t, M.bounds.param, rfl⟩
  obtain ⟨P₀, P₁, e₀, e₁, gp, hmat, hmat', hcross, hact⟩ :=
    fixed_product_fiber M.bounds.first M.bounds.second e f η he hfW hy hf₀ hf₁'
      (b u) (c u) (cw u) (cz u) (lw u) (lz u) (fun r ↦ g (u r)) (fun r ↦ h (u r))
      (fun r ↦ hc (u r)) g₁ h₁ c₁ a a' ha M.t M₀ (pow_ne_zero M₀ ht.ne)
      (fun X Z ↦ ∀ q : M.U.map η →ₐ[ℂ] ℂ, X (q ⟨_, htU⟩) = 0 →
        ∀ v : M.U.map η, ∃ w : M.U.map η, (w : D) = Z v ∧ q w = X (q v)) β (by
        intro X hX
        obtain ⟨Y, hY, hYS, hpoints⟩ := hlift k hk X
        exact ⟨Y, hY, hpoints, hvel k X Y hY.scalars hYS (hβ X hX)⟩)
  have hmove (i : Fin (N - 1 + 1)) (hi : 0 < i.val) : ∃ (Y : Derivation ℤ D D) (c : D)
      (hY : ∀ z ∈ M.U.map η, Y z ∈ M.U.map η) (π : M.U.map η), c - P₀.theta Y ∈ M.U.map η ∧
      (let S := P₀.fiberModule (M.U.map η) ⊓
          (P₁.scale (η M.t ^ M₀) (pow_ne_zero M₀ ht.ne)).fiberModule (M.V.map η)
        ∀ x ∈ S, Y x - c * x ∈ S) ∧
      (∀ l' < i, ∀ z : M.U.map η, points l' z = 0 → points l' ⟨Y z, hY _ z.property⟩ = 0) ∧
      points i π = 0 ∧ points i ⟨Y π, hY _ π.property⟩ ≠ 0 := by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hi)
    obtain ⟨X, hX, hXv⟩ := hfree (Pi.single i 1)
    obtain ⟨Y, c, hΦ, hv, hc, hS⟩ := hact X hX
    have hπ : η M.t - algebraMap ℂ D (x i) ∈ M.U.map η :=
      sub_mem htU (Subalgebra.algebraMap_mem _ _)
    refine ⟨Y, c, hv.first, ⟨_, hπ⟩, hc, hS, fun l' hl' z hz ↦ ?_, ?_, ?_⟩
    · induction l' using Fin.cases with
      | zero => exact (hv.marked z).trans (by rw [show a' z = 0 from hz, map_zero])
      | succ l' =>
        have hl'' : l' ≠ i := fun h ↦ (lt_irrefl _) (h ▸ hl')
        obtain ⟨w, hw, hw'⟩ := hΦ (pt l') (by rw [hpt, hXv, Pi.single_eq_of_ne hl'']) z
        change pt l' _ = 0
        rw [show (⟨Y z, hv.first _ z.property⟩ : M.U.map η) = w from Subtype.ext hw.symm, hw',
          show pt l' z = 0 from hz, map_zero]
    · change pt i ⟨_, hπ⟩ = 0
      rw [show (⟨_, hπ⟩ : M.U.map η) = ⟨_, htU⟩ - algebraMap ℂ _ (x i) from rfl, map_sub,
        AlgHom.commutes, hpt, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · change pt i ⟨_, _⟩ ≠ 0
      have he' : Y (η M.t - algebraMap ℂ D (x i)) = -algebraMap ℂ _ (X (x i)) := by
        rw [map_sub, hv.parameter, hv.scalars, zero_sub]
      rw [show (⟨_, hv.first _ hπ⟩ : M.U.map η) = -algebraMap ℂ _ (X (x i)) from
        Subtype.ext he', map_neg, AlgHom.commutes, hXv, Pi.single_eq_same, map_one]
      exact neg_ne_zero.mpr one_ne_zero
  have hw₀ (r i) : (d (u r) : E) * ((G (u r)).w i / (M.u (l (u r)) : E)) ∈
      chart (A (u r)) M.U.toSubring := by
    rw [← M.column]
    exact hw _ _
  have hz₀ (r i) : (G (u r)).z i * (M.u (l (u r)) : E) ∈ chart (A (u r)) M.U.toSubring := by
    rw [← M.column]
    exact hz _ _ _
  obtain ⟨hδ, hw₁, hz₁⟩ := mapped_denominators e f η he hfU hb (b u) (cw u) (cz u)
    (fun r ↦ (d (u r) : E)) (fun r ↦ (M.u (l (u r)) : E))
    (fun r ↦ (data (u r)).2.1) hw₀ hz₀
  obtain ⟨hu, hn', hi⟩ := M.jet_denominator hj J' e f he hq'
    (fun r ↦ l (u r)) (fun r ↦ hl (u r)) (fun r ↦ A (u r)) B hb
    (fun r ↦ d (u r)) (fun r ↦ (data (u r)).2.1) (fun r ↦ hd (u r))
    (fun r ↦ (data (u r)).1) hδ
  choose q₀ hQ _ hev hjet using fun i ↦ hbase i B
  exact moving_local_system ht (M.T.map η) hd' hW g₁ h₁ c₁ (hG u) (hH u) M₀ (hM u B hb)
    hf₁' hρ J' gp e₀ e₁ hmat hmat' hcross (N - 1) (Nat.sub_add_cancel hn) points Q hF q₀
    hQ (fun i ↦ hev i ht.first ρ f₁ hf₁') (hjet 0 J' (fun _ ↦ rfl)) hmove hu hδ hn' hi hw₁ hz₁
    (hlog (fun r ↦ l (u r)) (fun r ↦ hl (u r)) (fun r ↦
      ⟨A (u r), d (u r), hd (u r), data (u r)⟩))

end CechCube
