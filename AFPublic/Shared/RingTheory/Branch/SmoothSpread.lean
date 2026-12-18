/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.PrincipalModel
public import AFPublic.Shared.RingTheory.Branch.SpreadChart
import Mathlib.Tactic.Choose

/-! # Spreading finite chart conditions to a smooth principal open -/

public section

namespace Subalgebra

/-- Finitely many coefficient conditions at a branch hold on a smooth principal open
whose denominator stays outside the branch prime. -/
theorem Spreads.smooth {K F : Type} [Field K] [Field F] [Algebra K F]
    {A L : Subalgebra K F} [IsFractionRing A F] [Algebra.FiniteType K A]
    {P : Subalgebra K F → Prop} (h : L.Spreads P) (q : Ideal A) [q.IsPrime]
    (hclear : ∀ z ∈ L, ∃ d : A, d ∉ q ∧ (d : F) * z ∈ A)
    (s : A) (hs : s ∉ q) (hsm : Algebra.Smooth K (Localization.Away s)) :
    ∃ t : A, t ∉ q ∧ ∃ B : Subalgebra K F, A ≤ B ∧ Algebra.FiniteType K B ∧
      Algebra.FormallySmooth K B ∧ IsFractionRing B F ∧
      (∀ z ∈ B, ∃ n : ℕ, (t : F) ^ n * z ∈ A) ∧ P B := by
  classical
  obtain ⟨S, hS, hSL, hP⟩ := h
  let : Fintype S := hS.fintype
  choose d hd hdz using fun z : S ↦ hclear (z : F) (hSL z.property)
  let D : A := ∏ z : S, d z
  have hD : D ∉ q := q.primeCompl.prod_mem fun z _ ↦ hd z
  have ht : s * D ∉ q := q.primeCompl.mul_mem hs hD
  have htn : s * D ≠ 0 := fun hzero ↦ ht (hzero.symm ▸ q.zero_mem)
  have htn' : ((s * D : A) : F) ≠ 0 := fun hzero ↦ htn (Subtype.ext hzero)
  obtain ⟨B, hAB, hFT, hSmooth, hFrac, hinv, hpow⟩ := principal_model A s D htn hsm
  refine ⟨s * D, ht, B, hAB, hFT, hSmooth, hFrac, hpow, hP B ?_⟩
  intro z hz
  let i : S := ⟨z, hz⟩
  let a : A := s * ∏ j ∈ Finset.univ.erase i, d j
  have ha : a * d i = s * D := by
    change (s * ∏ j ∈ Finset.univ.erase i, d j) * d i = s * D
    rw [mul_assoc, Finset.prod_erase_mul _ d (Finset.mem_univ i)]
  have ha' : (a : F) * (d i : F) = ((s * D : A) : F) := congrArg Subtype.val ha
  have he : ((s * D : A) : F)⁻¹ * ((a : F) * ((d i : F) * z)) = z := by
    rw [← mul_assoc (a : F), ha', ← mul_assoc, inv_mul_cancel₀ htn', one_mul]
  exact he ▸ B.mul_mem hinv (B.mul_mem (hAB a.property) (hAB (hdz i)))

end Subalgebra
