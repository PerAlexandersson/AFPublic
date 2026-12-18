/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MovingPointExistence
public import AFPublic.Shared.RingTheory.InverseParameter
import AFPublic.Shared.RingTheory.Derivation.EmbeddedChart
import AFPublic.Shared.RingTheory.CurveNormalization
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Moving evaluations on the first normalized chart -/

public section

namespace ParameterCurve

open Derivation.LineFrame

variable {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field E] [Algebra K E]

/-- Every coordinate outside a finite set admits the required local evaluation
in the fixed ambient field of the marked family. -/
theorem normalized_points (T : IntermediateField K E) [Algebra (RatFunc K) T]
    [IsScalarTower K (RatFunc K) T] [Module.Finite (RatFunc K) T]
    (t : T) (ht : Transcendental K t) :
    let U := ((integralClosure (Algebra.adjoin K {t}) T).restrictScalars K).map T.val
    ∃ s : Set K, s.Finite ∧ ∀ x ∉ s, Nonempty (MovingPoint U (t : E) x) := by
  let P := Algebra.adjoin K ({t} : Set T)
  let A := (integralClosure P T).restrictScalars K
  let U := A.map T.val
  have hf := (exists_parameter (k := K) (T := T)).1
  obtain ⟨hd, ha, hr⟩ := normalization hf t ht
  obtain ⟨hd', ha', _⟩ := embedded_chart T A
  have hP : P ≤ A := fun z hz ↦ (integralClosure P T).algebraMap_mem ⟨z, hz⟩
  let e : A ≃ₐ[K] U := A.equivMapOfInjective T.val T.val.injective
  let z : A := ⟨t, hP (Algebra.subset_adjoin (Set.mem_singleton t))⟩
  let u := e z
  have hu : Transcendental K u := by
    intro h
    apply ht
    have h' := (h.algHom e.symm.toAlgHom).algHom A.val
    change IsAlgebraic K (A.val (e.symm (e z))) at h'
    rw [e.symm_apply_apply] at h'
    exact h'
  let Q := Algebra.adjoin K ({u} : Set U)
  have he : P.map (T.val) = Q.map U.val := by
    unfold P Q
    rw [AlgHom.map_adjoin, AlgHom.map_adjoin, Set.image_singleton, Set.image_singleton]
    rfl
  let g : P →ₐ[K] U := e.toAlgHom.comp (Subalgebra.inclusion hP)
  have hg (b : P) : g b ∈ Q := by
    have hb : T.val b ∈ Q.map U.val := he ▸ (show T.val b ∈ P.map T.val from
      ⟨b, b.property, rfl⟩)
    obtain ⟨a, ha, heq⟩ := hb
    exact (show a = g b from Subtype.ext heq) ▸ ha
  let φ := g.codRestrict Q hg
  have hint : Algebra.IsIntegral Q U := by
    constructor
    intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    have h : IsIntegral P (show integralClosure P T from a) := Algebra.IsIntegral.isIntegral _
    let f : integralClosure P T →+* U := e.toAlgHom.toRingHom
    exact IsIntegral.map_of_comp_eq φ.toRingHom f (RingHom.ext fun _ ↦ rfl) h
  exact moving_points U u hu

/-- We can choose all local rings simultaneously once the small field contains
the exceptional values. No additional genericity condition on the tuple is needed. -/
theorem normalized_independent_points (T : IntermediateField K E) [Algebra (RatFunc K) T]
    [IsScalarTower K (RatFunc K) T] [Module.Finite (RatFunc K) T]
    (t : T) (ht : Transcendental K t) :
    let U := ((integralClosure (Algebra.adjoin K {t}) T).restrictScalars K).map T.val
    ∃ s : Set K, s.Finite ∧ ∀ (k : Type) [Field k] [Algebra k K],
      s ⊆ Set.range (algebraMap k K) → ∀ (I : Type) (x : I → K), AlgebraicIndependent k x →
        Nonempty (∀ i, MovingPoint U (t : E) (x i)) := by
  obtain ⟨s, hs, h⟩ := normalized_points T t ht
  refine ⟨s, hs, ?_⟩
  intro k _ _ hk I x hx
  refine ⟨fun i ↦ Classical.choice (h (x i) ?_)⟩
  intro hi
  obtain ⟨a, ha⟩ := hk hi
  exact hx.transcendental i (ha ▸ isAlgebraic_algebraMap a)

end ParameterCurve
