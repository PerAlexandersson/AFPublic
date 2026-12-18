/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.MovingFrames
public import AFPublic.Shared.RingTheory.Derivation.MarkedDirection
import AFPublic.Shared.RingTheory.Branch.ParameterDenominator
import AFPublic.Shared.RingTheory.Branch.ProjectedFrames
import AFPublic.Shared.RingTheory.Branch.ConstantVelocity
import AFPublic.Shared.RingTheory.CurveSections.NormalizedCharts
import AFPublic.Shared.RingTheory.Derivation.NormalizedPoints
import AFPublic.Shared.RingTheory.Derivation.EmbeddedChart
import AFPublic.Shared.RingTheory.Derivation.ChartGenerators
import AFPublic.Shared.RingTheory.CurveNormalization

/-! # Spreading the frames of a marked direction at every permitted generator -/

public section

namespace ParameterCurve

open Derivation Derivation.LineFrame MvPolynomial

variable {K F I : Type} [Field K] [Field F] [Algebra K F] {w : I → F} {Z : Derivation ℤ F F}

/-- The first chart is the normalization over the parameter. This records
the construction without choosing any moving points. -/
@[expose] def MarkedFrames.Normalized {E : Type} [Field E] [Algebra K E] [Algebra F E]
    [IsScalarTower K F E] (M : MarkedFrames K w Z E) : Prop :=
  ∃ (_ : Algebra (RatFunc K) M.T) (_ : IsScalarTower K (RatFunc K) M.T)
    (_ : Module.Finite (RatFunc K) M.T) (t : M.T), Transcendental K t ∧
    M.U = ((integralClosure (Algebra.adjoin K {t}) M.T).restrictScalars K).map M.T.val ∧
    M.t = (t : E)

/-- The chosen denominators spread together with the extended frames. -/
theorem MarkedFrames.spreads {E : Type} [Field E] [Algebra K E] [Algebra F E]
    [IsScalarTower K F E] (M : MarkedFrames K w Z E)
    (huv : ∀ L : Subalgebra K F, ChartModel L M.U.toSubring M.W.toSubring ∧
      ChartModel L M.V.toSubring M.W.toSubring)
    (ha : M.A.Compatible M.A (chart (⊤ : Subalgebra K F) M.U.toSubring))
    (hb : M.B.Compatible M.B (chart (⊤ : Subalgebra K F) M.V.toSubring))
    (hab : M.A.Compatible M.B (chart (⊤ : Subalgebra K F) M.W.toSubring))
    (hw : ∀ j, ∃ i, M.B.w j = M.A.w i)
    (R : Subalgebra K F)
    (hd : ∀ (l : I), M.ρ (M.u l) ≠ 0 → ∀ (q : Ideal R) [q.IsPrime],
      (∀ i, ∃ a : R, a ∉ q ∧ (a : F) * (M.ρ (M.u i) / M.ρ (M.u l)) ∈ R) →
      ∃ (d : M.P) (a : R), a ∉ q ∧ M.ρ d = (a : F) ∧ (d : E) ≠ 0 ∧
        (d : E) ∈ chart R M.U.toSubring ∧
        ∀ i, (d : E) * ((M.u i : E) / (M.u l : E)) ∈ chart R M.U.toSubring) :
    SpreadsAtGenerators R w M.Good := by
  intro q hq l hl hreg L hL hv hi
  have hn : M.ρ (M.u l) ≠ 0 := by rwa [M.value]
  obtain ⟨d, a, hq', he, hd', hmem, hden⟩ :=
    hd l hn q (by simpa only [M.value] using hreg)
  have hn' : M.A.w (M.e l) ≠ 0 := by
    rw [M.column]
    exact fun h ↦ hn (by rw [show M.u l = 0 from Subtype.ext h, map_zero])
  have hd0 : M.ρ d ≠ 0 := by
    rw [he]
    exact fun h ↦ hq' ((show a = 0 from Subtype.ext h).symm ▸ q.zero_mem)
  have hden' (i : Fin M.A.n) :
      (d : E) * (M.A.w i / M.A.w (M.e l)) ∈ chart L M.U.toSubring := by
    obtain ⟨j, rfl⟩ := M.e.surjective i
    rw [M.column, M.column]
    exact chart_mono hL le_rfl (hden j)
  obtain ⟨S, hs, hsL, hp⟩ := spread_column hv (huv L).1 (huv L).2 ha hb hab hw
    (M.e l) hn' hd' hden' (M.ρ d) (by rw [he]; exact hi a hq') (chart_mono hL le_rfl hmem)
  exact ⟨S, hs, hsL, fun B hB ↦ ⟨d, hd0, hp B hB⟩⟩

/-- The parameter model supplies a single pair of generic frames and compatible
spreading conditions at all generators of the original column. -/
theorem HasMarkedDirection.marked_frames {B : Type} [Field B] [CharZero B] [CharZero K]
    [IsAlgClosed K] [Algebra B K] [Algebra B F] [IsScalarTower B K F] [Fintype I]
    {L : IntermediateField B F} {x : K} (h : HasMarkedDirection L x w Z)
    (hd : L.LinearDisjoint K) (htop : IntermediateField.adjoin K (L : Set F) = ⊤)
    {X : Set F} (hX : X ⊆ L)
    [Algebra.FiniteType K (Algebra.adjoin K X)] [IsFractionRing (Algebra.adjoin K X) F] :
    let R := (integralClosure (Algebra.adjoin K X) F).restrictScalars K
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E) (_ : IsScalarTower K F E)
      (M : MarkedFrames K w Z E), M.Normalized ∧ SpreadsAtGenerators R w M.Good := by
  intro R
  obtain ⟨k, T, _, _, C, _, _, _, _, g, _, _, E, _, _, _, _, _, _, hdis, hgen,
    _, t, _, _, htr, P, ρ, δ, _, _, hunit, hstab, hf, ht, _, hδ, heval,
    u, v, _, huv, hforms⟩ := h
  let Y := (IsScalarTower.toAlgHom K C E).fieldRange
  let U₀ := (integralClosure (Algebra.adjoin K {t}) Y).restrictScalars K
  let V₀ := (integralClosure (Algebra.adjoin K {t⁻¹}) Y).restrictScalars K
  let U := U₀.map Y.val
  let V := V₀.map Y.val
  have hff := (exists_parameter (k := K) (T := Y)).1
  have htri : Transcendental K t⁻¹ := fun h ↦ htr (IsAlgebraic.inv_iff.mp h)
  obtain ⟨_, _, _⟩ := normalization hff t htr
  obtain ⟨_, _, _⟩ := normalization hff t⁻¹ htri
  obtain ⟨_, ftU, _, _, _⟩ := embedded_chart Y U₀
  obtain ⟨_, ftV, _, _, _⟩ := embedded_chart Y V₀
  obtain ⟨W, hW, h₁, h₂, hc⟩ := normalized_charts Y hdis t htr
  obtain ⟨A, A', e, D, he, hw, ha, hb, hab, hD, hz, hp⟩ :=
    hforms.frames W h₁.first h₁.second
  have hu : U.toSubring ≤ P := by
    intro a ha
    obtain ⟨y, rfl, _⟩ := heval a ha
    exact y.property
  have hu' (y : P) (hy : (y : E) ∈ U) : ∃ a : K, ρ y = algebraMap K F a := by
    obtain ⟨z, heq, hz⟩ := heval y hy
    exact (show z = y from Subtype.ext heq) ▸ hz
  let M : MarkedFrames K w Z E :=
    ⟨Y, hdis, hgen, U, V, W, t, U.fg_iff_finiteType.mpr ftU, V.fg_iff_finiteType.mpr ftV,
      hW, chart_fraction_of_isFractionRing U Y, h₁, h₂,
      P, ρ, δ, hunit, hstab, constant_velocity Y t htr δ hδ, hf, hu,
      curve_residue Y U ρ hu hu', u, fun i ↦ (huv i).2.1, fun i ↦ ⟨v i, (huv i).2.2⟩,
      A, A', e, he, D, hD, hz, hp⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, M,
    ⟨inferInstance, inferInstance, inferInstance, t, htr, rfl, rfl⟩,
    M.spreads hc ha hb hab hw R fun l hl ↦
      parameter_denominator k T g hd htop hX hf ht hunit U hu hu' u l hl fun i ↦ (huv i).1⟩

/-- Recover moving evaluations only when they are requested. -/
theorem MarkedFrames.Normalized.points {E : Type} [Field E] [Algebra K E] [Algebra F E]
    [IsScalarTower K F E] [CharZero K] [IsAlgClosed K] {M : MarkedFrames K w Z E}
    (h : M.Normalized) : ∃ s : Set K, s.Finite ∧ ∀ x ∉ s, Nonempty (MovingPoint M.U M.t x) := by
  obtain ⟨_, _, _, t, ht, hu, he⟩ := h
  rw [hu, he]
  exact normalized_points M.T t ht

theorem MovingFrames.spreads {E : Type} [Field E] [Algebra K E] [Algebra F E]
    [IsScalarTower K F E] (M : MovingFrames K w Z E)
    (huv : ∀ L : Subalgebra K F, ChartModel L M.U.toSubring M.W.toSubring ∧
      ChartModel L M.V.toSubring M.W.toSubring)
    (ha : M.A.Compatible M.A (chart (⊤ : Subalgebra K F) M.U.toSubring))
    (hb : M.B.Compatible M.B (chart (⊤ : Subalgebra K F) M.V.toSubring))
    (hab : M.A.Compatible M.B (chart (⊤ : Subalgebra K F) M.W.toSubring))
    (hw : ∀ j, ∃ i, M.B.w j = M.A.w i)
    (R : Subalgebra K F)
    (hd : ∀ (l : I), M.ρ (M.u l) ≠ 0 → ∀ (q : Ideal R) [q.IsPrime],
      (∀ i, ∃ a : R, a ∉ q ∧ (a : F) * (M.ρ (M.u i) / M.ρ (M.u l)) ∈ R) →
      ∃ (d : M.P) (a : R), a ∉ q ∧ M.ρ d = (a : F) ∧ (d : E) ≠ 0 ∧
        (d : E) ∈ chart R M.U.toSubring ∧
        ∀ i, (d : E) * ((M.u i : E) / (M.u l : E)) ∈ chart R M.U.toSubring) :
    SpreadsAtGenerators R w M.Good :=
  M.marked.spreads huv ha hb hab hw R hd

theorem HasMarkedDirection.moving_frames {B : Type} [Field B] [CharZero B] [CharZero K]
    [IsAlgClosed K] [Algebra B K] [Algebra B F] [IsScalarTower B K F] [Fintype I]
    {L : IntermediateField B F} {x : K} (h : HasMarkedDirection L x w Z)
    (hd : L.LinearDisjoint K) (htop : IntermediateField.adjoin K (L : Set F) = ⊤)
    {X : Set F} (hX : X ⊆ L)
    [Algebra.FiniteType K (Algebra.adjoin K X)] [IsFractionRing (Algebra.adjoin K X) F] :
    let R := (integralClosure (Algebra.adjoin K X) F).restrictScalars K
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E) (_ : IsScalarTower K F E)
      (M : MovingFrames K w Z E), SpreadsAtGenerators R w M.Good := by
  obtain ⟨E, _, _, _, _, M, hn, hs⟩ := h.marked_frames hd htop hX
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, M.withPoints hn.points, hs⟩

end ParameterCurve
