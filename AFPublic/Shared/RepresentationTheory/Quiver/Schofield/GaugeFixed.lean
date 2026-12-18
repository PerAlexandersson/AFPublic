/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.VertexRational
public import AFPublic.Shared.RepresentationTheory.GL.AffineFixed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! # Choosing fixed points for products of vertex groups -/

public section

namespace Quiver.RepSpace

open Matrix TauCeti
open TauCeti.Matrix.GeneralLinearGroup

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Test the matrix coefficients of a representation against a separating
family of linear functionals. -/
theorem rational_of_separating {n : ℕ} (ρ : Representation ℂ (GL (Fin n) ℂ) W)
    {I : Type*} (e : I → Module.Dual ℂ W)
    (he : ∀ w, (∀ i, e i w = 0) → w = 0)
    (hr : ∀ i w, (fun g ↦ e i (ρ g w)) ∈ rationalFunctions ℂ n) :
    IsRationalRep ρ := by
  apply isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr
  intro f w
  let L : Module.Dual ℂ W →ₗ[ℂ] (GL (Fin n) ℂ → ℂ) :=
    { toFun := fun φ g ↦ φ (ρ g w)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S := (rationalFunctions ℂ n).toSubmodule.comap L
  have hz : S.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ he x fun i ↦ ?_
    exact (Submodule.mem_dualCoannihilator x).mp hx (e i) (hr i w)
  have ht : S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), hz,
      Submodule.dualAnnihilator_bot]
  exact show f ∈ S from ht.symm ▸ Submodule.mem_top

variable {Q : Type} [Finite Q] [DecidableEq Q] {b : Q → ℕ}

omit [FiniteDimensional ℂ W] in
private theorem fixed_of_vertices
    (ρ : Representation ℂ (GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) W) (w : W)
    (hw : ∀ i g, ρ (vertexGauge b i g) w = w)
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) : ρ g w = w := by
  let _ := Fintype.ofFinite Q
  obtain ⟨x, rfl⟩ := (Moduli.linearGaugeEquiv b).surjective g
  suffices ∀ s : Finset Q, ∀ y : Moduli.GaugePoints b ℂ,
      (∀ j, j ∉ s → y j = 1) → ρ (Moduli.linearGaugeEquiv b y) w = w from
    this Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    have h : y = 1 := funext fun j ↦ hy j (by simp)
    rw [h, map_one, map_one]
    rfl
  | @insert i s hi ih =>
    intro y hy
    let z := Function.update y i 1
    have hz : ∀ j, j ∉ s → z j = 1 := by
      intro j hj
      by_cases h : j = i
      · subst j; simp [z]
      · rw [show z j = y j from Function.update_of_ne h _ _]
        exact hy j (by simp [h, hj])
    have he : y = Pi.mulSingle i (y i) * z := by
      funext j
      by_cases h : j = i
      · subst j; simp [z]
      · simp [z, h]
    conv_lhs => rw [he, map_mul, map_mul, mul_apply_eq_comp]
    exact (congrArg (ρ (vertexGauge b i (y i))) (ih z hz)).trans (hw i _)

set_option maxHeartbeats 600000 in
-- Comparing dependent matrix gauge embeddings during the vertex induction is costly.
omit [FiniteDimensional ℂ W] in
/-- The affine span of each orbit contains a gauge-fixed point. -/
theorem exists_gauge_fixed_sub_mem
    (ρ : Representation ℂ (GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) W)
    (hr : ∀ i, IsRationalRep (ρ.comp (vertexGauge b i))) (v : W) :
    ∃ w : W, (∀ g, ρ g w = w) ∧
      w - v ∈ Submodule.span ℂ (Set.range fun g ↦ ρ g v - v) := by
  let _ := Fintype.ofFinite Q
  let S := Submodule.span ℂ (Set.range fun g ↦ ρ g v - v)
  have hs (g) (u : W) (hu : u ∈ S) : ρ g u ∈ S := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      rw [map_sub, ← mul_apply_eq_comp, ← map_mul,
        ← sub_sub_sub_cancel_right _ _ v]
      exact S.sub_mem (Submodule.subset_span ⟨g * h, rfl⟩) (Submodule.subset_span ⟨g, rfl⟩)
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact S.add_mem h k
    | smul c _ _ h => rw [map_smul]; exact S.smul_mem c h
  have step (s : Finset Q) :
      ∃ w, (∀ i ∈ s, ∀ g, ρ (vertexGauge b i g) w = w) ∧ w - v ∈ S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨w, hw, hS⟩ := ih
      obtain ⟨z, hz, hzw⟩ := (hr i).exists_fixed_sub_mem w
      refine ⟨z, ?_, ?_⟩
      · intro j hj u
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hz u
        let r := ρ (vertexGauge b j u)
        have hmem : z - w ∈ LinearMap.ker (r - LinearMap.id) := by
          refine Submodule.span_le.mpr ?_ hzw
          rintro _ ⟨g, rfl⟩
          have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
          have hc : Commute (vertexGauge b j u) (vertexGauge b i g) :=
            (Pi.mulSingle_commute (f := fun x ↦ GL (Fin (b x)) ℂ) hji u g).map
              (Moduli.linearGaugeEquiv b)
          change ρ (vertexGauge b j u) (ρ (vertexGauge b i g) w - w) -
            (ρ (vertexGauge b i g) w - w) = 0
          rw [map_sub, ← mul_apply_eq_comp, ← map_mul, hc.eq, map_mul,
            mul_apply_eq_comp, hw j hj, sub_self]
        change ρ (vertexGauge b j u) (z - w) - (z - w) = 0 at hmem
        rwa [map_sub, hw j hj, sub_eq_zero, sub_left_inj] at hmem
      · have hm : z - w ∈ S := by
          refine Submodule.span_le.mpr ?_ hzw
          rintro _ ⟨g, rfl⟩
          let r := vertexGauge b i g
          have hv : ρ r v - v ∈ S := Submodule.subset_span ⟨r, rfl⟩
          have hu := S.sub_mem (S.add_mem (hs r _ hS) hv) hS
          rwa [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at hu
        simpa only [sub_add_sub_cancel] using S.add_mem hm hS
  obtain ⟨w, hw, h⟩ := step Finset.univ
  exact ⟨w, fixed_of_vertices ρ w (fun i ↦ hw i (Finset.mem_univ _)), h⟩

end Quiver.RepSpace
