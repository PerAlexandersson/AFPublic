/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphMotion
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
import AFPublic.Shared.RingTheory.MvPolynomial.FlatCoprimeSections

/-!
# Triangular section polynomials at the free graph point

Extending the diagonal coefficient field preserves the total degree of each restriction.
The full graph chart stays flat under the coefficient extension, so a system with gcd one
also has gcd one after restriction.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem flat_coefficient_map {K L σ : Type} [Field K] [Field L] (j : K →+* L) :
    (MvPolynomial.map (σ := σ) j).Flat := by
  let _ := j.toAlgebra
  exact RingHom.Flat.isStableUnderBaseChange K L (MvPolynomial σ K) (MvPolynomial σ L)
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

end

variable {k Q ε : Type} [Field k] [Quiver.{0} Q]
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] {b c : Q → ℕ}

local notation "A" => MvPolynomial (FreeGraphVar ε b c) k
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx c b) F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "I" => MvPolynomial (ChartDiagonalVar b c) k
local notation "R" => ChartDiagonalField k b c
local notation "M" => MvPolynomial (ChartMovingVar b c) R
local notation "T" => MvPolynomial (ChartMovingVar b c) F
local notation "S" => MvPolynomial (RepVar (b + c)) k

set_option maxHeartbeats 700000 in
-- The chart maps reduce through the polynomial rearrangement and fraction-field embeddings.
variable (ε) in
/-- Restrictions of sections to the free graph chart have gcd one and retain their
triangular total degrees. -/
theorem freeGraphSections_with_map [Infinite k] (θ : Q → ℤ) (hext : genericExt b c k = 0)
    (hV : semiInvariants k (b + c) θ ≠ ⊥)
    (hgcd : ∀ p : S, Irreducible p → ∃ f ∈ semiInvariants k (b + c) θ, ¬ p ∣ f) :
    ∃ W : S →+* P,
      (∀ g ∈ semiInvariants k (b + c) θ,
        ρ (W g) = aeval (chartMap (freeGraphPoint k ε b c)) g) ∧
      (∀ d : P, (∀ f ∈ semiInvariants k (b + c) θ, d ∣ W f) → IsUnit d) ∧
      (∀ g, (W g).totalDegree = (chartExtensionRestriction k b c g).totalDegree) ∧
      ∃ j : R →+* F, ∀ g, W g = MvPolynomial.map j (chartExtensionRestriction k b c g) := by
  let e (i : ChartDiagonalVar b c) : FreeGraphVar ε b c := .inr (.inr i)
  have hei : Function.Injective e := Sum.inr_injective.comp Sum.inr_injective
  let j₀ : I →ₐ[k] F := (IsScalarTower.toAlgHom k A F).comp (rename e)
  have hj₀ : Function.Injective j₀ :=
    (IsFractionRing.injective A F).comp (rename_injective e hei)
  let j : R →ₐ[k] F := IsFractionRing.liftAlgHom hj₀
  have hj (f : I) : j (algebraMap I R f) = algebraMap A F (rename e f) :=
    IsFractionRing.lift_algebraMap hj₀ f
  let W : S →+* P := (MvPolynomial.map j.toRingHom).comp (chartExtensionRestriction k b c)
  let up : P →+* T := (rename Sum.inr).toRingHom
  let down : T →+* P := eval₂Hom C
    (Sum.elim (fun t ↦ C (algebraMap A F (X (.inr (.inl t))))) X)
  have hret (d : P) : down (up d) = d := by
    change eval₂Hom C (Sum.elim (fun t : VIdx b c ↦
      C (algebraMap A F (X (.inr (.inl t))))) X) (rename Sum.inr d) = d
    rw [eval₂Hom_rename, Sum.elim_comp_inr]
    exact eval₂_eta d
  have hW (g : S) (hg : g ∈ semiInvariants k (b + c) θ) :
      MvPolynomial.map j.toRingHom (chartGenericMap k (eval₂Hom C (chartPoly b c k) g)) =
        up (W g) := by
    rw [chartGenericMap_semiInvariant hg, map_rename]
    rfl
  let ψ : M →+* Ω := (RingHom.comp ρ down).comp (MvPolynomial.map j.toRingHom)
  have hc (z : k) : ρ (C (j (algebraMap I R (C z)))) = algebraMap k Ω z := by
    rw [show (C z : I) = algebraMap k I z from rfl, ← IsScalarTower.algebraMap_apply k I R,
      AlgHom.commutes, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k F P,
      ← IsScalarTower.algebraMap_apply k P Ω]
  have hchart : ψ.comp (chartGenericMap k) = (aeval (freeGraphPoint k ε b c)).toRingHom := by
    apply ringHom_ext
    · intro z
      simp [ψ, down, chartGenericMap, chartCoefficientEquiv, hc]
    · rintro (t | (t | (t | t))) <;>
        simp [ψ, down, chartGenericMap, chartCoefficientEquiv, chartVariableEquiv,
          freeGraphPoint, hj, e]
  have hfull : (ψ.comp (chartGenericMap k)).comp (eval₂Hom C (chartPoly b c k)) =
      (aeval (chartMap (freeGraphPoint k ε b c))).toRingHom := by
    rw [hchart]
    apply ringHom_ext
    · simp
    · simp [aeval_chartPoly]
  refine ⟨W, ?_, ?_, ?_, j.toRingHom, fun _ ↦ rfl⟩
  · intro g hg
    have he := DFunLike.congr_fun hfull g
    change ρ (down (MvPolynomial.map j.toRingHom
      (chartGenericMap k (eval₂Hom C (chartPoly b c k) g)))) = _ at he
    rwa [hW g hg, hret] at he
  · intro d hd
    let m : S →+* T := (MvPolynomial.map j.toRingHom).comp
      ((chartGenericMap k).comp (eval₂Hom C (chartPoly b c k)))
    let _ := m.toAlgebra
    let _ : Module.Flat S T :=
      (chartGenericMap_flat_of_surjective_diagonal k
        (chartDiagonal_surjective_of_genericExt_eq_zero hext)).comp
          (flat_coefficient_map j.toRingHom)
    have hu : IsUnit (up d) :=
      common_divisor_isUnit_of_flat (semiInvariants k (b + c) θ) hV hgcd (up d) fun g hg ↦ by
        change up d ∣ MvPolynomial.map j.toRingHom
          (chartGenericMap k (eval₂Hom C (chartPoly b c k) g))
        rw [hW g hg]
        exact map_dvd up (hd g hg)
    simpa only [hret] using hu.map down
  · intro g
    simp only [W, RingHom.comp_apply, totalDegree, support_map_of_injective _ j.toRingHom.injective]

variable (ε) in
/-- Restrictions of sections to the free graph chart have gcd one and retain their
triangular total degrees. -/
theorem freeGraphSections [Infinite k] (θ : Q → ℤ) (hext : genericExt b c k = 0)
    (hV : semiInvariants k (b + c) θ ≠ ⊥)
    (hgcd : ∀ p : S, Irreducible p → ∃ f ∈ semiInvariants k (b + c) θ, ¬ p ∣ f) :
    ∃ W : S →+* P,
      (∀ g ∈ semiInvariants k (b + c) θ,
        ρ (W g) = aeval (chartMap (freeGraphPoint k ε b c)) g) ∧
      (∀ d : P, (∀ f ∈ semiInvariants k (b + c) θ, d ∣ W f) → IsUnit d) ∧
      (∀ g, (W g).totalDegree = (chartExtensionRestriction k b c g).totalDegree) := by
  obtain ⟨W, hw, hg, ht, _⟩ := freeGraphSections_with_map ε θ hext hV hgcd
  exact ⟨W, hw, hg, ht⟩

end Quiver.RepSpace
