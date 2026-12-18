/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MovingPoint
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.FiniteType
import AFPublic.Shared.RingTheory.LocalEvaluation
import AFPublic.Shared.RingTheory.Derivation.GoodFibers
import AFPublic.Shared.RingTheory.Derivation.NonzeroCoordinate
import AFPublic.Shared.RingTheory.Derivation.LocalCoordinate
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Algebraic.Basic

/-! # Moving points outside a finite set of coordinates -/

public section

namespace Derivation.LineFrame

variable {K E : Type} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
  (U : Subalgebra K E) [Algebra.FiniteType K U] [IsDedekindDomain U]

/-- At a closed point where the derivative of the coordinate does not vanish,
its difference from its value generates the maximal ideal of the local ring. -/
theorem moving_point_at (t : U) (x : K) (m : Ideal U) (hm : m.IsMaximal)
    (ht : t - algebraMap K U x ∈ m) (D : Derivation K U U) (hd : D t ∉ m) :
    Nonempty (MovingPoint U (t : E) x) := by
  let : m.IsMaximal := hm
  let : m.IsPrime := hm.isPrime
  obtain ⟨R, ρ, hU, hfrac, hunit, hzero⟩ := CechCube.local_evaluation U m hm
  let : Algebra U R := (Subalgebra.inclusion hU).toRingHom.toAlgebra
  have he (z : U) : ((algebraMap U R z : R) : E) = (z : E) := rfl
  have hb (b : U) (h : b ∉ m) : IsUnit (algebraMap U R b) := by
    apply hunit
    intro hz
    refine h ((hzero b).mpr ?_)
    intro z hzb
    rwa [show z = algebraMap U R b from Subtype.ext hzb]
  have hloc : IsLocalization m.primeCompl R := by
    refine (isLocalization_iff m.primeCompl R).mpr ⟨fun b ↦ hb b b.property, ?_, ?_⟩
    · intro z
      obtain ⟨b, hbm, h⟩ := hfrac z
      exact ⟨(⟨_, h⟩, ⟨b, hbm⟩), Subtype.ext (mul_comm (z : E) (b : E))⟩
    · intro a b hab
      have h : a = b := Subtype.ext (congrArg (fun z : R ↦ (z : E)) hab)
      exact ⟨1, by rw [h]⟩
  let : IsLocalization.AtPrime R m := hloc
  have hD : D (t - algebraMap K U x) ∉ m := by
    rwa [map_sub, D.map_algebraMap, sub_zero]
  have hm0 : m ≠ ⊥ := by
    intro h
    have hz : t - algebraMap K U x = 0 := Ideal.mem_bot.mp (h ▸ ht)
    exact hD (by rw [hz, map_zero]; exact m.zero_mem)
  refine ⟨⟨R, IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain U hm0 R,
    hU, ?_, ρ, hunit, algebraMap U R (t - algebraMap K U x),
    ParameterCurve.local_coordinate m D _ ht hD, (hzero _).mp ht _ (he _), rfl⟩⟩
  intro z hz
  obtain ⟨b, hbm, h⟩ := hfrac ⟨z, hz⟩
  obtain ⟨u, hu⟩ := hb b hbm
  let v : Eˣ := Units.map R.val.toRingHom.toMonoidHom u
  have hv : (v : E) = (b : E) := congrArg Subtype.val hu
  have hi : (((u⁻¹ : Rˣ) : R) : E) = (v : E)⁻¹ := Units.val_inv_eq_inv_val v
  refine ⟨b, b.property, hv ▸ v.ne_zero, ?_, h⟩
  rw [← hv, ← hi]
  exact (↑(u⁻¹) : R).property

/-- A single finite exceptional set suffices for all the moving evaluations. -/
theorem moving_points [CharZero K] (t : U) (ht : Transcendental K t)
    [Algebra.IsIntegral (Algebra.adjoin K {t}) U] :
    ∃ s : Set K, s.Finite ∧ ∀ x ∉ s, Nonempty (MovingPoint U (t : E) x) := by
  obtain ⟨D, hd⟩ := nonzero_coordinate t ht
  obtain ⟨s, hs, h⟩ := ParameterCurve.good_fibers t ht (D t) hd
  refine ⟨s, hs, fun x hx ↦ ?_⟩
  obtain ⟨m, hm, ha, hb⟩ := h x hx
  exact moving_point_at U t x m hm ha D hb

end Derivation.LineFrame
