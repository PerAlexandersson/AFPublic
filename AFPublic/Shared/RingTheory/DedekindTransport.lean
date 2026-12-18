/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Unramified.Dedekind

/-! # Transporting the Dedekind property across an isomorphism -/

public section

theorem RingEquiv.dedekindDomain {A B : Type} [CommRing A] [CommRing B]
    [IsDedekindDomain A] (e : A ≃+* B) : IsDedekindDomain B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  have : IsDomain B := e.symm.toMulEquiv.isDomain
  have : Module.Finite A B :=
    Module.Finite.of_surjective (Algebra.linearMap A B) e.surjective
  have : Algebra.FormallyUnramified A B :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId A B) e.surjective
  exact IsDedekindDomain.of_formallyUnramified A B
