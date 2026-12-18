/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Detection by independent coefficient functionals

Equation (2) of `simp-P73/IDEAS.md`: retaining independent coefficient spaces is
essential. A sum of elementary tensors vanishes exactly when all pairs of
coefficient functionals kill its contraction. The dimension obstruction is
stated for arbitrary generating families of a subspace and a dual subspace.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TensorProduct

variable {k S T ι : Type*} [Field k] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T] [Fintype ι]

/-- Independent coefficient functionals detect every finite tensor contraction. -/
theorem sum_tmul_eq_zero_iff (a : ι → S) (b : ι → T) :
    (∑ i, a i ⊗ₜ[k] b i) = 0 ↔
      ∀ (ℓ : Module.Dual k S) (m : Module.Dual k T), ∑ i, ℓ (a i) * m (b i) = 0 := by
  constructor
  · intro h ℓ m
    have he := congrArg
      ((TensorProduct.rid k k).toLinearMap.comp (TensorProduct.map ℓ m)) h
    simpa [mul_comm] using he
  · intro h
    let B := Module.Free.chooseBasis k S
    let C := Module.Free.chooseBasis k T
    apply (B.tensorProduct C).repr.injective
    ext ⟨i, j⟩
    simpa [Module.Basis.tensorProduct_repr_tmul_apply, mul_comm] using
      h (B.coord i) (C.coord j)

/-- A nonzero scalar contraction certifies a nonzero independent tensor. -/
theorem sum_tmul_ne_zero_of_contraction (a : ι → S) (b : ι → T)
    (ℓ : Module.Dual k S) (m : Module.Dual k T)
    (h : ∑ i, ℓ (a i) * m (b i) ≠ 0) : (∑ i, a i ⊗ₜ[k] b i) ≠ 0 := by
  exact fun hz => h ((sum_tmul_eq_zero_iff a b).mp hz ℓ m)

end TensorProduct

namespace Submodule

variable {k V ι κ : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

set_option backward.isDefEq.respectTransparency false in
/-- If the two coefficient spans exceed the ambient dimension, some two original
generators pair nontrivially. No averaging or generic point is needed. -/
theorem exists_pairing_ne_zero_of_finrank_lt
    (a : ι → Module.Dual k V) (b : κ → V)
    (h : Module.finrank k V < Module.finrank k (span k (Set.range a)) +
      Module.finrank k (span k (Set.range b))) :
    ∃ i j, a i (b j) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hle : span k (Set.range b) ≤ (span k (Set.range a)).dualCoannihilator := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply (mem_dualCoannihilator (Φ := span k (Set.range a)) (b j)).mpr
    intro f hf
    induction hf using span_induction with
    | mem f hf => obtain ⟨i, rfl⟩ := hf; exact hn i j
    | zero => simp
    | add f g _ _ hf hg => simp [hf, hg]
    | smul c f _ hf => simp [hf]
  have hdim := finrank_mono hle
  have hann := Subspace.finrank_add_finrank_dualCoannihilator_eq (span k (Set.range a))
  lia

end Submodule
