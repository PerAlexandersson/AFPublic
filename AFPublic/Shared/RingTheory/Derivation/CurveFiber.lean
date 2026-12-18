/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.DedekindFiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Flat.Basic
import AFPublic.Shared.RingTheory.DedekindTransport
import AFPublic.Shared.RingTheory.FlatFiber
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Fibers of constant curve charts -/

public section

open scoped TensorProduct

namespace Derivation.LineFrame

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- In a flat algebra the extended prime is the kernel of the map to the fiber.
Clearing a scalar denominator there suffices for comparison at any point above the prime. -/
theorem comparableFibers_of_flat [Module.Flat R S]
    (hd : ∀ p : Ideal R, ∀ _ : p.IsPrime, IsDedekindDomain (p.Fiber S)) :
    ComparableFibers R S := by
  refine comparableFibers_of_dedekind fun m hm ↦ ?_
  let p := m.under R
  let f := (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom
  refine ⟨p.Fiber S, inferInstance, hd p inferInstance, f,
    Ideal.Fiber.ker_includeRight_of_flat p, ?_⟩
  intro z
  obtain ⟨r, hr, s, hs⟩ := Ideal.Fiber.exists_smul_eq_one_tmul p z
  refine ⟨algebraMap R S r, hr, s, ?_⟩
  change Algebra.TensorProduct.includeRight s =
    (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) (algebraMap R S r) * z
  rw [AlgHom.commutes, ← Algebra.smul_def]
  exact hs.symm

/-- After extension of constants, the fiber at a prime of the coefficient ring is
the original algebra with constants extended to the residue field. -/
theorem comparableFibers_of_tensor {k U : Type} [Field k] [CommRing U] [Algebra k U]
    [Algebra k R] (e : (R ⊗[k] U) ≃ₐ[R] S)
    (hd : ∀ (K : Type) [Field K] [Algebra k K], IsDedekindDomain (U ⊗[k] K)) :
    ComparableFibers R S := by
  have : Module.Flat R S := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  refine comparableFibers_of_flat fun p hp ↦ ?_
  let K := p.ResidueField
  let : Algebra k K := ((algebraMap R K).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := hd K
  let e₁ := (Algebra.TensorProduct.comm k U K).toRingEquiv
  let e₂ := (Algebra.TensorProduct.cancelBaseChange k R K K U).symm.toRingEquiv
  let e₃ := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[R] K) e).toRingEquiv
  exact ((e₁.trans e₂).trans e₃).dedekindDomain

end Derivation.LineFrame
