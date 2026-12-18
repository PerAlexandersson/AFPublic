/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveInterpolation.ProductEvaluation
public import AFPublic.Shared.RingTheory.CurveProduct.FrameMap
public import AFPublic.Shared.RingTheory.Derivation.ProductConnection
public import AFPublic.Shared.RingTheory.CurveSections.FiberModule
import AFPublic.Shared.RingTheory.CurveProduct.Velocity
import AFPublic.Shared.RingTheory.Derivation.SectionAction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The specialized frames and connection on a product chart -/

public section

namespace Derivation.LineFrame

/-- The factor specializations give the pairings for the product fiber. The split
connection on that fiber acts on the full section space of the specified twist. -/
theorem fixed_product_fiber {K F E R D k : Type} [Field K] [Field F] [Field E] [Field R]
    [Field D] [Field k] [CharZero k] [Algebra k K] [Algebra K F] [Algebra K R] [Algebra K E]
    [Algebra K D] [Algebra F E] [Algebra R D] {n d₀ : ℕ}
    {A : Fin n → Subalgebra K F} {B : Subalgebra K R} {U V W : Subalgebra K E}
    (hu : U ≤ W) (hv : V ≤ W)
    (e : Fin n → F →ₐ[K] R) (f : Fin n → E →ₐ[K] D) (η : E →ₐ[K] D)
    (he : ∀ r a, f r (algebraMap F E a) = algebraMap R D (e r a))
    (hf : ∀ r, ∀ x ∈ W, f r x = η x)
    {y : ∀ r, A r →ₐ[K] K} {ρ : B →ₐ[K] K}
    (hy : ∀ r (a : A r), ∃ b : B, (b : R) = e r a ∧ ρ b = y r a)
    {g : ∀ r, chart (A r) W.toSubring →+* E} {h : chart B (W.map η).toSubring →+* D}
    (hg : ∀ r, EvaluatesAt (y r) (g r)) (hh : EvaluatesAt ρ h)
    {G H : Fin n → LineFrame E} {C L : LineFrame D}
    (b : Fin C.n ≃ ((r : Fin n) → Fin (G r).n)) (d : Fin L.n ≃ ((r : Fin n) → Fin (H r).n))
    (cw : ∀ i, C.w i = ∏ r, f r ((G r).w (b i r)))
    (cz : ∀ i, C.z i = ∏ r, f r ((G r).z (b i r)))
    (lw : ∀ j, L.w j = ∏ r, f r ((H r).w (d j r)))
    (lz : ∀ j, L.z j = ∏ r, f r ((H r).z (d j r)))
    (g₀ : ∀ r, (G r).Compatible (G r) (chart (A r) U.toSubring))
    (h₀ : ∀ r, (H r).Compatible (H r) (chart (A r) V.toSubring))
    (c₀ : ∀ r, (G r).Compatible (H r) (chart (A r) W.toSubring))
    (g₁ : C.Compatible C (chart B (U.map η).toSubring))
    (h₁ : L.Compatible L (chart B (V.map η).toSubring))
    (c₁ : C.Compatible L (chart B (W.map η).toSubring))
    (p : U →ₐ[K] K) (q : U.map η →ₐ[K] K)
    (hq : ∀ a : U, q ⟨_, a, a.property, rfl⟩ = p a) (t : E) (m : ℕ)
    (ht : η t ^ m ≠ 0) (Φ : Derivation k K K → Derivation ℤ D D → Prop)
    (β : Derivation k K K →ₗ[K] (Fin d₀ → K))
    (hact : ∀ X : Derivation k K K, β X = 0 →
      ∃ Y : Derivation ℤ E E, CurveVelocity U V p t X Y ∧
        (∀ Z : Derivation ℤ D D, (∀ a, Z (η a) = η (Y a)) → Φ X Z) ∧
        ∃ a ∈ U, ∃ b ∈ V, a + b = ∑ r, transitionValue (c₀ r) (g r) Y) :
    ∃ (D' L' : LineFrame D) (e' : Fin D'.n ≃ Fin C.n) (d' : Fin L'.n ≃ Fin L.n),
      D'.Compatible D' (U.map η).toSubring ∧
      (∀ i j, D'.z i * D'.w j =
        h ⟨_, chart_mono le_rfl (Subalgebra.map_mono hu) (g₁.1 (e' i) (e' j))⟩) ∧
      (∀ i j, L'.z i * L'.w j =
        h ⟨_, chart_mono le_rfl (Subalgebra.map_mono hv) (h₁.1 (d' i) (d' j))⟩) ∧
      (∀ j i, L'.z j * D'.w i = h ⟨_, c₁.2 (d' j) (e' i)⟩) ∧
      ∀ X : Derivation k K K, β X = 0 →
        ∃ (Z : Derivation ℤ D D) (c : D), Φ X Z ∧
          CurveVelocity (U.map η) (V.map η) q (η t) X Z ∧ c - D'.theta Z ∈ U.map η ∧
          let M := D'.fiberModule (U.map η) ⊓ (L'.scale (η t ^ m) ht).fiberModule (V.map η)
          ∀ x ∈ M, Z x - c * x ∈ M := by
  obtain ⟨P₀, Q₀, a, c, ga, gb, _, ha, hb, _, hc, hconn⟩ :=
    product_transition hu hv A G H g₀ h₀ c₀ y g hg
  refine ⟨P₀.map η, Q₀.map η, a.trans b.symm, c.trans d.symm, ga.map η, ?_, ?_, ?_, ?_⟩
  · exact product_pairing e f η he hf hy hg hh hu b b cz cw g₀ g₁ a a ha
  · exact product_pairing e f η he hf hy hg hh hv d d lz lw h₀ h₁ c c hb
  · exact product_pairing e f η he hf hy hg hh (le_rfl : W ≤ W) d b lz cw
      (fun r ↦ ⟨(c₀ r).2, (c₀ r).1⟩) ⟨c₁.2, c₁.1⟩ c a hc
  · intro X hX
    obtain ⟨Y, hY, hpoints, hs⟩ := hact X hX
    obtain ⟨a, ha, b, hb, hab⟩ := hs
    let z := P₀.theta Y + a
    have hz : z - P₀.theta Y ∈ U := by simpa only [z, add_sub_cancel_left] using ha
    have hz' : z - Q₀.theta Y ∈ V := by
      rw [← hconn] at hab
      rw [show z - Q₀.theta Y = -b by unfold z; linear_combination hab]
      exact V.neg_mem hb
    obtain ⟨Z, hZ, hv⟩ := hY.transport η q hq
    have hu' : η z - (P₀.map η).theta Z ∈ U.map η :=
      ⟨_, hz, by rw [map_sub, P₀.map_theta η hZ]; rfl⟩
    have hv' : η z - (Q₀.map η).theta Z ∈ V.map η :=
      ⟨_, hz', by rw [map_sub, Q₀.map_theta η hZ]; rfl⟩
    refine ⟨Z, η z, hpoints Z hZ, hv, hu', ?_⟩
    intro M x hx
    refine ⟨mem_fiberModule.mpr (section_action (ga.map η) hv.first hu'
      (mem_fiberModule.mp hx.1)), mem_fiberModule.mpr ?_⟩
    have hscale (y : D) (i : Fin (Q₀.map η).n) :
        ((Q₀.map η).scale (η t ^ m) ht).z i * y =
          (Q₀.map η).z i * ((η t ^ m)⁻¹ * y) := by
      change (η t ^ m)⁻¹ * (Q₀.map η).z i * y = _
      ac_rfl
    have hx' (i) : (Q₀.map η).z i * ((η t ^ m)⁻¹ * x) ∈ V.map η := by
      rw [← hscale]
      exact mem_fiberModule.mp hx.2 i
    have heq : Z ((η t ^ m)⁻¹ * x) - η z * ((η t ^ m)⁻¹ * x) =
        (η t ^ m)⁻¹ * (Z x - η z * x) := by
      rw [leibniz, leibniz_inv, leibniz_pow, hv.parameter, smul_zero, smul_zero, smul_zero,
        smul_eq_mul]
      ring
    intro i
    erw [hscale, ← heq]
    exact section_action (gb.map η) hv.second hv' hx' i

end Derivation.LineFrame
