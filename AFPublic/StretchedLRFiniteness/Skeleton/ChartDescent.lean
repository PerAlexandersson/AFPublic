/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.SolutionCover
public import AFPublic.StretchedLRFiniteness.Skeleton.CriticalBranch
public import AFPublic.Shared.RingTheory.MvPolynomial.IntermediatePole
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartEuler
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Subrepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Detecting intermediate solution fields on the critical divisor

We use the Euler weights in the arrow variables for the transitivity
step of `factors-proposition-3`.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace IntermediateField

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "R₀" => MvPolynomial (ChartVar s t) ℂ
local notation "L" => SolutionField s t
local notation "η" => algebraMap R₀ L
local notation "P" => chartPoly s t ℂ

theorem chartPoly_generic_image :
    η ∘ P = chartMap (solutionPoint s t) := by
  have he : (aeval (R := ℂ) (solutionPoint s t)).toRingHom = η := by
    apply ringHom_ext
    · intro a
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      exact IsScalarTower.algebraMap_apply ℂ R₀ L a
    · simp [solutionPoint]
  funext j
  rw [Function.comp_apply, ← he]
  exact aeval_chartPoly _ _

theorem independent_chartPoly (hp : IsPositivePair s t) :
    AlgebraicIndependent ℂ P := by
  have he := genericHom_sub_genericExt s t ℂ
  rw [hp.1, hp.2] at he
  apply algebraicIndependent_chartPoly_of_generalSubrep
  exact (generalSubrep_iff_genericExt_eq_zero s t ℂ).mpr (by lia)

private theorem transfer_pole {D J u : R₀} (h : Associated J D) (hn : ¬ J ∣ u)
    {E : IntermediateField ℂ L} (hm : η u / η J ∈ E) :
    ∃ v : R₀, ¬ D ∣ v ∧ η v / η D ∈ E := by
  obtain ⟨r, hr⟩ := h
  refine ⟨u * r, ?_, ?_⟩
  · rw [← hr]
    exact fun hd ↦ hn ((mul_dvd_mul_iff_right r.ne_zero).mp hd)
  · have hne : η r ≠ 0 := (map_ne_zero_iff η (IsFractionRing.injective R₀ L)).mpr r.ne_zero
    rw [← hr, map_mul, map_mul, mul_div_mul_right _ _ hne]
    exact hm

/-- Any intermediate field strictly larger than the ambient field has
an element with a simple pole along the unique critical prime. -/
theorem exists_critical_pole (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (E : IntermediateField ℂ L)
    (hlt : adjoin ℂ (Set.range (chartMap (solutionPoint s t))) < E) :
    ∃ u : R₀, ¬ criticalEquation ι ∣ u ∧ η u / η (criticalEquation ι) ∈ E := by
  classical
  let e := (Fintype.equivOfCardEq (card_chartVar_eq ι)).symm
  have hj : polynomialJacobianMinor P e ≠ 0 := (irreducible_chartJacobian ι e hir).ne_zero
  have hD : Associated (polynomialJacobianMinor P e) (criticalEquation ι) := by
    rw [criticalEquation_eq]
    exact chartJacobian_associated ι e
  have hfin : FiniteDimensional (adjoin ℂ (Set.range (η ∘ P))) L := by
    rw [chartPoly_generic_image]
    exact (solutionField_degree hp.1.1).1
  rw [← chartPoly_generic_image] at hlt
  obtain ⟨u, hu, hm⟩ :=
    exists_jacobian_pole P _ e hj (chartPoly_euler s t ℂ) (independent_chartPoly hp.1.1) E hlt
  exact transfer_pole hD hu hm

end StretchedLRFiniteness.Skeleton
