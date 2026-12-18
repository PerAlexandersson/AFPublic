/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveJets.BaseJet
public import AFPublic.Shared.RingTheory.CurveJets.Logarithmic

public import AFPublic.Shared.RingTheory.Derivation.CommutingSquareZeroJets

/-! # Naturality of curve jets and their logarithmic values -/

public section

namespace ParameterCurve.BaseJet

open Derivation.LineFrame
open SquareZeroJet (coefficientMap coefficientMap_fst coefficientMap_snd)

variable {K F R E D : Type} [Field K] [Field F] [Field R] [Field E] [Field D]
  [Algebra K F] [Algebra K R] [Algebra K E] [Algebra K D] [Algebra F E] [Algebra R D]
  {U : Subalgebra K E} {V : Subalgebra K D}
  {p : U →ₐ[K] DualNumber K} {q : V →ₐ[K] DualNumber K}

/-- Compatible embeddings preserve the jet of a chart element, with the two jet
coordinates mapped by the coefficient embedding. -/
theorem map_jet (j : BaseJet F p) (j' : BaseJet R q) (e : F →ₐ[K] R) (f : E →ₐ[K] D)
    (he : ∀ a, f (algebraMap F E a) = algebraMap R D (e a))
    (hf : ∀ u : U, ∃ v : V, f (u : E) = (v : D) ∧ q v = p u)
    (a : chart (⊤ : Subalgebra K F) U.toSubring) :
    ∃ b : chart (⊤ : Subalgebra K R) V.toSubring,
      (b : D) = f a ∧ j'.J b = coefficientMap e (j.J a) := by
  let C := chart (⊤ : Subalgebra K F) U.toSubring
  let C' := chart (⊤ : Subalgebra K R) V.toSubring
  have hC : C ≤ C'.comap f.toRingHom := by
    refine Subring.closure_le.mpr ?_
    rintro z (⟨x, _, rfl⟩ | hz)
    · change f (algebraMap F E x) ∈ C'
      rw [he]
      exact Subring.subset_closure (Or.inl ⟨e x, Algebra.mem_top, rfl⟩)
    · obtain ⟨v, hv, _⟩ := hf ⟨z, hz⟩
      change f z ∈ C'
      rw [show f z = (v : D) from hv]
      exact Subring.subset_closure (Or.inr v.property)
  let g : C →+* C' := (f.toRingHom.comp C.subtype).codRestrict C' fun z ↦ hC z.property
  have hJ : j'.J.comp g = (coefficientMap e).toRingHom.comp j.J := by
    apply chart_hom_ext (⊤ : Subalgebra K F)
    · intro x z hz
      have hx : (g z : D) = algebraMap R D (e x) := by
        change f (z : E) = _
        rw [hz, he]
      change j'.J (g z) = coefficientMap e (j.J z)
      rw [j'.scalar _ _ hx, j.scalar _ _ hz]
      change (⟨e (x : F), 0⟩ : DualNumber R) = ⟨e (x : F), e 0⟩
      rw [map_zero]
    · intro u z hz
      obtain ⟨v, hv, hq⟩ := hf u
      have hgv : (g z : D) = (v : D) := by
        change f (z : E) = _
        rw [hz, hv]
      change j'.J (g z) = coefficientMap e (j.J z)
      rw [j'.curve _ _ hgv, j.curve _ _ hz, hq]
      apply TrivSqZeroExt.ext
      · exact (e.commutes (p u).fst).symm
      · exact (e.commutes (p u).snd).symm
  exact ⟨g a, rfl, DFunLike.congr_fun hJ a⟩

/-- Logarithmic values commute with compatible embeddings of coefficient and curve fields. -/
theorem map_log (j : BaseJet F p) (j' : BaseJet R q) (e : F →ₐ[K] R) (f : E →ₐ[K] D)
    (he : ∀ a, f (algebraMap F E a) = algebraMap R D (e a))
    (hf : ∀ u : U, ∃ v : V, f (u : E) = (v : D) ∧ q v = p u)
    {x : E} {r : F} (h : HasLog j.J x r) : HasLog j'.J (f x) (e r) := by
  obtain ⟨a, b, hab, ha, hb, hr⟩ := h
  obtain ⟨a', ha', hJa⟩ := map_jet j j' e f he hf a
  obtain ⟨b', hb', hJb⟩ := map_jet j j' e f he hf b
  refine ⟨a', b', ?_, ?_, ?_, ?_⟩
  · rw [ha', hb', hab, map_mul]
  · rw [hJa, coefficientMap_fst]
    exact (map_ne_zero e).mpr ha
  · rw [hJb, coefficientMap_fst]
    exact (map_ne_zero e).mpr hb
  · simp only [hJa, hJb, coefficientMap_fst, coefficientMap_snd]
    simpa only [map_sub, map_div₀] using congrArg e hr

end ParameterCurve.BaseJet
