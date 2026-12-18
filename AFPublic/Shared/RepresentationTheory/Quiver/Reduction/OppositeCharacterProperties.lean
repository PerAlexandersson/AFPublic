/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedFactor
import Mathlib.Tactic

/-! # Gcd and squarefree properties under actual arrow transposition -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Infinite k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Prime divisors of a complete space are preserved in both directions. -/
theorem characterGcdOne_opposite_iff (b : Q → ℕ) (θ : Q → ℤ) :
    (∀ f : MvPolynomial (RepVar (fun i : Qᵒᵖ ↦ b i.unop)) k, Irreducible f →
      ∃ s ∈ semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop), ¬ f ∣ s) ↔
    (∀ f : MvPolynomial (RepVar b) k, Irreducible f →
      ∃ s ∈ semiInvariants k b θ, ¬ f ∣ s) := by
  let e := MvPolynomial.renameEquiv k (oppositeRepVarEquiv b)
  constructor
  · intro h f hf
    obtain ⟨s, hs, hnot⟩ := h (e f) ((MulEquiv.irreducible_iff e).mpr hf)
    refine ⟨e.symm s, rename_symm_mem_semiInvariants_opposite hs, ?_⟩
    intro hd
    exact hnot (by simpa only [e.apply_symm_apply] using map_dvd e hd)
  · intro h f hf
    obtain ⟨s, hs, hnot⟩ := h (e.symm f) ((MulEquiv.irreducible_iff e.symm).mpr hf)
    refine ⟨e s, rename_mem_semiInvariants_opposite hs, ?_⟩
    intro hd
    exact hnot (by simpa only [e.symm_apply_apply] using map_dvd e.symm hd)

/-- Squarefreeness is a property of the actual polynomial under this ring equivalence. -/
theorem characterSquarefree_opposite_iff (b : Q → ℕ) (θ : Q → ℤ) :
    (∀ s ∈ semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop),
      s ≠ 0 → Squarefree s) ↔
    (∀ s ∈ semiInvariants k b θ, s ≠ 0 → Squarefree s) := by
  let e := MvPolynomial.renameEquiv k (oppositeRepVarEquiv b)
  constructor
  · intro h s hs hs0 p hp
    have he0 : e s ≠ 0 := by
      intro hz
      exact hs0 (e.injective (hz.trans (map_zero e).symm))
    have hh := h (e s) (rename_mem_semiInvariants_opposite hs) he0
    have hu := hh (e p) (by simpa only [map_mul] using map_dvd e hp)
    exact (isUnit_map_iff e p).mp hu
  · intro h s hs hs0 p hp
    have he0 : e.symm s ≠ 0 := by
      intro hz
      exact hs0 (e.symm.injective (hz.trans (map_zero e.symm).symm))
    have hh := h (e.symm s) (rename_symm_mem_semiInvariants_opposite hs) he0
    have hu := hh (e.symm p) (by simpa only [map_mul] using map_dvd e.symm hp)
    exact (isUnit_map_iff e.symm p).mp hu

end Quiver.RepSpace.Reduction
