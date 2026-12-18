/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # The kernel of a flat algebra's fiber map -/

public section

open scoped TensorProduct

namespace Ideal.Fiber

/-- Flatness makes the tensor of the residue-field embedding injective.
Thus the fiber map has the same kernel as reduction modulo the extended prime. -/
theorem ker_includeRight_of_flat {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (p : Ideal R) [p.IsPrime] :
    RingHom.ker (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S).toRingHom =
      Ideal.map (algebraMap R S) p := by
  let ρ := IsScalarTower.toAlgHom R (R ⧸ p) p.ResidueField
  let g : (R ⧸ p) ⊗[R] S →ₐ[R] p.Fiber S :=
    Algebra.TensorProduct.map ρ (AlgHom.id R S)
  have hg : Function.Injective g := by
    change Function.Injective (ρ.toLinearMap.rTensor S)
    exact Module.Flat.rTensor_preserves_injective_linearMap ρ.toLinearMap
      p.injective_algebraMap_quotient_residueField
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S p
  have he (s : S) : g (e (Ideal.Quotient.mk _ s)) =
      (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) s := by
    simp only [e, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, g,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply]
  ext s
  rw [RingHom.mem_ker]
  change (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) s = 0 ↔
    s ∈ Ideal.map (algebraMap R S) p
  rw [← he s, map_eq_zero_iff g hg, map_eq_zero_iff e e.injective,
    Ideal.Quotient.eq_zero_iff_mem]

end Ideal.Fiber
