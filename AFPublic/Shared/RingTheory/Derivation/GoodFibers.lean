/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Polynomial.Roots

/-! # Closed fibers avoiding a prescribed nonzero element -/

public section

namespace ParameterCurve

open Polynomial

/-- Away from finitely many base points, every closed fiber of an integral extension of
the polynomial ring contains a maximal ideal avoiding a prescribed nonzero element. -/
theorem good_fibers {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (t : A) (ht : Transcendental K t) [Algebra.IsIntegral (Algebra.adjoin K {t}) A]
    (d : A) (hd : d ≠ 0) :
    ∃ s : Set K, s.Finite ∧ ∀ x ∉ s, ∃ m : Ideal A,
      m.IsMaximal ∧ t - algebraMap K A x ∈ m ∧ d ∉ m := by
  let R := Algebra.adjoin K ({t} : Set A)
  let e : K[X] ≃ₐ[K] R := Polynomial.algEquivOfTranscendental K t ht
  let I : Ideal A := Ideal.span {d}
  have hI : I.under R ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem (I := I) hd
    (Ideal.mem_span_singleton_self d) (Algebra.IsIntegral.isIntegral (R := R) d)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hI
  let f := e.symm a
  have hf : f ≠ 0 := fun h ↦ ha0 (e.symm.injective (h.trans e.symm.map_zero.symm))
  refine ⟨{x | f.IsRoot x}, Polynomial.finite_setOfPred_isRoot hf, ?_⟩
  intro x hx
  let p : R →ₐ[K] K := (aeval x).comp e.symm.toAlgHom
  let P := RingHom.ker p.toRingHom
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective p.toRingHom
    (fun z ↦ ⟨algebraMap K R z, p.commutes z⟩)
  have hinj : Function.Injective (algebraMap R A) := Subtype.val_injective
  obtain ⟨m, hm, hmP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  have hmap (z : R) : algebraMap R A z ∈ m ↔ p z = 0 := by
    change z ∈ m.under R ↔ p z = 0
    rw [hmP]
    exact RingHom.mem_ker
  refine ⟨m, hm, ?_, ?_⟩
  · have hbase : p (e (X - C x)) = 0 := by
      change (aeval x) (e.symm (e (X - C x))) = 0
      rw [e.symm_apply_apply, map_sub, aeval_X, aeval_C]
      exact sub_self x
    have hmem := (hmap _).mpr hbase
    have htX : (e (X : K[X]) : A) = t :=
      congrArg Subtype.val (Polynomial.algEquivOfTranscendental_apply_X t ht)
    have hxC : (e (C x) : A) = algebraMap K A x := congrArg Subtype.val (e.commutes x)
    change (↑(e (X - C x)) : A) ∈ m at hmem
    simpa only [map_sub, Subalgebra.coe_sub, htX, hxC] using hmem
  · intro hmD
    have hIm : I ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmD)
    have hzero := (hmap a).mp (hIm ((Ideal.mem_under R I).mp ha))
    apply hx
    change (aeval x) f = 0 at hzero
    rw [coe_aeval_eq_eval] at hzero
    exact hzero

end ParameterCurve
