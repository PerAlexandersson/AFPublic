/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Finiteness.Defs
import AFPublic.Shared.RingTheory.HomogeneousReduction
import AFPublic.Shared.RingTheory.SaturatedPiece
import AFPublic.Shared.RingTheory.ValuationContraction
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Basic

/-! # Lifting homogeneous generators over a valuation ring -/

public section

namespace MvPolynomial

open IsLocalRing

/-- Apply Nakayama in each degree. The reduced ideal is finitely generated, and
saturation makes the kernel of reduction on the ideal precisely the scalar multiples
from the maximal ideal. -/
theorem fg_of_homogeneous_saturated {R σ : Type} [CommRing R] [IsDomain R]
    [ValuationRing R] [Finite σ] (I : Ideal (MvPolynomial σ R))
    (hs : ∀ a : R, a ≠ 0 → ∀ f, a • f ∈ I → f ∈ I)
    (hi : ∀ n f, f ∈ I → homogeneousComponent n f ∈ I) : I.FG := by
  obtain ⟨J, hfg, hj, hjh, hred⟩ := exists_fg_homogeneous_reduction I hi
  have hpiece (n : ℕ) :
      (I.restrictScalars R).comap (homogeneousSubmodule σ R n).subtype ≤
      (J.restrictScalars R).comap (homogeneousSubmodule σ R n).subtype := by
    let H := homogeneousSubmodule σ R n
    let N := (I.restrictScalars R).comap H.subtype
    let L := (J.restrictScalars R).comap H.subtype
    have : Module.Finite R H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ R n)
    have hN : N.FG :=
      N.fg_of_saturated_valuation fun a ha x hx ↦ hs a ha x.val hx
    apply Submodule.le_of_le_smul_of_le_jacobson hN
      (le_of_eq (ringJacobson_eq_maximalIdeal (R := R)).symm)
    intro x hx
    have hx' : x.val ∈ I := hx
    obtain ⟨g, hg, he⟩ := hred x.val hx'
    have hz : x.val - g ∈ RingHom.ker (map (σ := σ) (residue R)) := by
      rw [RingHom.mem_ker, map_sub, he, sub_self]
    rw [ker_map] at hz
    obtain ⟨a, ha, q, hq⟩ := ValuationRing.exists_smul_of_mem_map
      (S := MvPolynomial σ R) (RingHom.ker (residue R)) hz
    have hzero : (homogeneousComponent n) x.val = x.val :=
      homogeneousComponent_eq_self x.property
    let y : H := ⟨homogeneousComponent n g, homogeneousComponent_mem n g⟩
    have hy : y ∈ L := hjh n g hg
    refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel _ _⟩
    have heq : x - y = a • (⟨homogeneousComponent n q, homogeneousComponent_mem n q⟩ : H) := by
      apply Subtype.ext
      change x.val - homogeneousComponent n g = a • homogeneousComponent n q
      simpa only [map_sub, hzero, map_smul] using congrArg (homogeneousComponent n) hq
    rw [heq]
    by_cases h : a = 0
    · rw [h, zero_smul]
      exact Submodule.zero_mem _
    have hqi : q ∈ I := hs a h q (hq ▸ I.sub_mem hx' (hj hg))
    exact Submodule.smul_mem_smul ((residue_eq_zero_iff a).mp ha)
      (show (⟨_, homogeneousComponent_mem n q⟩ : H) ∈ N from hi n q hqi)
  suffices I ≤ J by rwa [le_antisymm this hj]
  intro f hf
  rw [← sum_homogeneousComponent f]
  exact Ideal.sum_mem _ fun n _ ↦ hpiece n
    (show (⟨_, homogeneousComponent_mem n f⟩ : homogeneousSubmodule σ R n) ∈
      (I.restrictScalars R).comap (homogeneousSubmodule σ R n).subtype from hi n f hf)

end MvPolynomial
