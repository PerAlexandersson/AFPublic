/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.SupIndep
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Field.Defs

/-!
# Selecting a character from a span of homogeneous generators

## Main declarations

* `characterSpace_iSupIndep`: distinct scalar characters have independent eigenvector spaces.
* `independent_inf_iSup_eq`: select a component inside an independent family of subspaces.
* `characterSpace_inf_span_iUnion`: select the prescribed character in a generator expansion.

This is the character-selection step used after an FFT expansion in worksheet A3.
The operators need not form a representation: linearity and the prescribed eigencharacters
suffice. The proof uses Mathlib's Dedekind character independence theorem
`linearIndependent_monoidHom` (Stacks project, Tag 0CKL), followed by the modular law.
No reductivity, FFT input, or quiver spanning statement is assumed. The actual quiver
coordinate identification and the characters of its contractions remain separate steps.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {k G M : Type*} [Field k] [Monoid G] [AddCommGroup M] [Module k M]

/-- Simultaneous eigenvectors for a scalar-valued monoid character. -/
def characterSpace (T : G → M →ₗ[k] M) (χ : G →* k) : Submodule k M where
  carrier := {x | ∀ g, T g x = χ g • x}
  zero_mem' := by simp
  add_mem' hx hy g := by simp only [map_add, hx g, hy g, smul_add]
  smul_mem' c x hx g := by simp only [map_smul, hx g, smul_comm c]

/-- Distinct character spaces are independent, by Dedekind character independence. -/
theorem characterSpace_iSupIndep (T : G → M →ₗ[k] M) :
    iSupIndep (characterSpace T) := by
  classical
  apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr
  intro s v hv hs χ hχ
  have hz (g : G) : ∑ ψ ∈ s, ψ g • v ψ = 0 := by
    calc
      ∑ ψ ∈ s, ψ g • v ψ = ∑ ψ ∈ s, T g (v ψ) := by
        exact Finset.sum_congr rfl fun ψ hψ ↦ (hv ψ hψ g).symm
      _ = T g (∑ ψ ∈ s, v ψ) := (map_sum _ _ _).symm
      _ = 0 := by rw [hs, map_zero]
  let b := Module.Free.chooseBasis k M
  apply b.repr.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  have he : (∑ ψ ∈ s, b.repr (v ψ) i • (ψ : G → k)) = 0 := by
    ext g
    simpa only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_zero,
      Finsupp.zero_apply, mul_comm] using congrArg (fun x : M ↦ b.repr x i) (hz g)
  exact (linearIndependent_iff'.mp (linearIndependent_monoidHom G k) s _ he) χ hχ

/-- A subspace in one independent component is selected by intersection. -/
theorem independent_inf_iSup_eq {ι : Type*} (W U : ι → Submodule k M)
    (hW : iSupIndep W) (hU : ∀ i, U i ≤ W i) (i : ι) :
    W i ⊓ (⨆ j, U j) = U i := by
  classical
  have hs : (⨆ j, U j) = U i ⊔ ⨆ j, ⨆ (_ : j ≠ i), U j := by
    apply le_antisymm
    · refine iSup_le fun j ↦ ?_
      by_cases hj : j = i
      · subst j
        exact le_sup_left
      · have hj' : U j ≤ ⨆ j, ⨆ (_ : j ≠ i), U j := by
          exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
        exact hj'.trans le_sup_right
    · exact sup_le (le_iSup U i) (iSup₂_le fun j _ ↦ le_iSup U j)
  have hd : Disjoint (⨆ j, ⨆ (_ : j ≠ i), U j) (W i) :=
    ((iSupIndep_def.mp hW) i).symm.mono_left (iSup₂_mono fun j _ ↦ hU j)
  rw [inf_comm, hs, sup_inf_assoc_of_le _ (hU i), hd.eq_bot, sup_bot_eq]

/-- Projecting a span of character-homogeneous generators selects the prescribed character. -/
theorem characterSpace_inf_span_iUnion (T : G → M →ₗ[k] M)
    (S : (G →* k) → Set M) (hS : ∀ χ, S χ ⊆ characterSpace T χ) (χ : G →* k) :
    characterSpace T χ ⊓ Submodule.span k (⋃ ψ, S ψ) = Submodule.span k (S χ) := by
  rw [Submodule.span_iUnion]
  exact independent_inf_iSup_eq (characterSpace T) (fun ψ ↦ Submodule.span k (S ψ))
    (characterSpace_iSupIndep T) (fun ψ ↦ Submodule.span_le.mpr (hS ψ)) χ

end Quiver.RepSpace.Spanning
