/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.FiberModule
public import AFPublic.Shared.RingTheory.CurveSections.SectionSpace
public import AFPublic.Shared.RingTheory.CurveSections.LaurentBounds
public import Mathlib.Algebra.Module.Projective
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import AFPublic.Shared.RingTheory.CurveSections.FrameProjective
import AFPublic.Shared.RingTheory.CurveSections.ReductionBasis
import AFPublic.Shared.RingTheory.CurveSections.SectionSpecialization
import AFPublic.Shared.RingTheory.CurveSections.TwistEvaluation
import AFPublic.Shared.RingTheory.Derivation.EvaluatedProducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Module

/-! # A common basis for evaluations at fixed points -/

public section

namespace Derivation.LineFrame

open ParameterCurve

/-- A local basis of the full section module spans the generic sections and
specializes to a basis of the fiber. Its dual coordinates specialize entrywise,
and every first generator belongs to the fiber. -/
theorem fixed_basis {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    {B : Subalgebra K F} [IsFractionRing B F] {U V W : Subalgebra K E} {t : E}
    {A C G H D L : LineFrame E} {y : B →ₐ[K] K} {f : chart B W.toSubring →+* E}
    (h : ReciprocalBounds U V W t)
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
    (g₀ : D.Compatible D U.toSubring) (e : Fin D.n ≃ Fin A.n) (d : Fin L.n ≃ Fin C.n)
    (hmat : ∀ i j, D.z i * D.w j = f ⟨_, chart_mono le_rfl h.first (g.1 (e i) (e j))⟩)
    (hmat' : ∀ i j, L.z i * L.w j = f ⟨_, chart_mono le_rfl h.second (k.1 (d i) (d j))⟩)
    (hcross : ∀ j i, L.z j * D.w i = f ⟨_, c.2 (d j) (e i)⟩)
    (N : ℕ) (hN : N = Module.finrank F (Submodule.span F (genericSections K F G
      (H.scale (t ^ m) (pow_ne_zero m h.ne)) U.toSubring V.toSubring))) :
    let I := A.frameModule B U.toSubring ⊓
      (C.scale (t ^ m) (pow_ne_zero m h.ne)).frameModule B V.toSubring
    let P := D.fiberModule U ⊓ (L.scale (t ^ m) (pow_ne_zero m h.ne)).fiberModule V
    ∃ (b s : Fin N → E) (hb : ∀ l, b l ∈ I),
      Submodule.span F (Set.range b) = Submodule.span F (genericSections K F G
        (H.scale (t ^ m) (pow_ne_zero m h.ne)) U.toSubring V.toSubring) ∧
      LinearIndependent K s ∧ Submodule.span K (Set.range s) = P ∧
      (∀ j, D.w j ∈ P) ∧ ∀ l i,
        D.z i * s l = f ⟨_, chart_mono le_rfl h.first (mem_frameModule.mp (hb l).1 (e i))⟩ := by
  intro I P
  let ht := pow_ne_zero m h.ne
  let C' := C.scale (t ^ m) ht
  let L' := L.scale (t ^ m) ht
  obtain ⟨k', c', hw', hs, hp, hfin⟩ := hsections
  let : Module.Projective B I := hp
  let : Module.Finite B I := hfin
  have hAA (i l) : A.z i * A.w l ∈ chart B W.toSubring := chart_mono le_rfl h.first (g.1 i l)
  let : Module.Projective B (A.frameModule B W.toSubring) :=
    frame_projective B W T hd hw ⟨hAA, hAA⟩
  have hinv : (t ^ m)⁻¹ ∈ W := by
    rw [← inv_pow]
    exact h.second (V.pow_mem h.reciprocal m)
  obtain ⟨hmat₁, hcross₁⟩ := twist_evaluation hf h.second ht hinv k c k' c' e d hmat' hcross
  obtain ⟨S, hred, hS⟩ :=
    section_specialization (G := D) (C := C') (H := L') hf h.first h.second g k' c' e
      (show Fin L'.n ≃ Fin C'.n from d) hmat hmat₁ hcross₁ hs
  have hy : Function.Surjective y.toRingHom := fun z ↦ ⟨algebraMap K B z, y.commutes z⟩
  have : IsLocalRing B := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ ?_
    by_cases hz : y z = 0
    · exact Or.inr (hl _ (by rw [map_sub, map_one, hz, sub_zero]; exact one_ne_zero))
    · exact Or.inl (hl _ hz)
  let : Module.Free B I := Module.free_of_flat_of_isLocalRing
  have hsize : N = Module.finrank B I := by
    rw [hN]
    unfold genericSections
    rw [hg.frame_eq, (hh.scale_both ht).frame_eq, ← section_span B A C' _ _,
      Submodule.finrank_span_eq_finrank_of_linearIndepOn I
        (fun _ _ h' ↦ (LinearIndependent.iff_fractionRing B F).mp h')]
  subst hsize
  let b := Module.finBasis B I
  obtain ⟨s, hs⟩ := hred.basis hy b
  refine ⟨I.subtype ∘ b, P.subtype ∘ s, fun l ↦ (b l).property, ?_,
    s.linearIndependent.map' P.subtype P.ker_subtype, ?_, ?_, ?_⟩
  · have hb : Submodule.span B (Set.range (I.subtype ∘ b)) = I := by
      rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    unfold genericSections
    rw [hg.frame_eq, (hh.scale_both ht).frame_eq, ← section_span B A C' _ _,
      ← Submodule.span_span_of_tower B F (Set.range (I.subtype ∘ b)), hb]
  · rw [Set.range_comp, Submodule.span_image, s.span_eq, Submodule.map_subtype_top]
  · intro j
    refine ⟨mem_fiberModule.mpr (fun i ↦ g₀.1 i j), mem_fiberModule.mpr fun i ↦ ?_⟩
    erw [hcross₁ i j]
    exact hf.mem h.second (mem_frameModule.mp (hw' (e j)) (d i))
  · intro l i
    change D.z i * (s l : E) = _
    rw [hs l]
    exact hS _ (b l).property.1 i

end Derivation.LineFrame
