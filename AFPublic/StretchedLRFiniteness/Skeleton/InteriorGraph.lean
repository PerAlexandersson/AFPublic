/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphMotion
public import AFPublic.Shared.RingTheory.Derivation.CommonConstants
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDerivation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDimension
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
import AFPublic.Shared.RingTheory.Derivation.ConstantFieldRank
import AFPublic.Shared.LinearAlgebra.Matrix.KernelProjection
import Mathlib.Tactic

/-!
# Constants of the target graph motions

The kernel of the diagonal differential parametrizes the graph velocities.
A selection of graph coordinates, together with all extra coordinates,
accounts for the whole relative transcendence degree over the target.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {b c : Q.Vertex → ℕ} {ε : Type}

local notation "A" => MvPolynomial (FreeGraphVar ε b c) ℂ
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx c b) F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "ι" => (fun i : FreeGraphVar ε b c ↦ algebraMap A F (X i))
local notation "I" => MvPolynomial (ChartDiagonalVar b c) ℂ
local notation "R" => ChartDiagonalField ℂ b c
local notation "p" => freeGraphPoint ℂ ε b c
local notation "y" => chartMap p

private theorem graph_directions (he : genericExt b c ℂ = 0) :
    ∃ (n : ℕ) (j : Fin n → VIdx b c), Fintype.card (AIdx b c) + n = Fintype.card (VIdx b c) ∧
      ∀ u : Fin n → R, ∃ h : VIdx b c → R,
        matrixDifferential b c R ((chartDiagonalPoint ℂ).map (algebraMap I R)).A
          ((chartDiagonalPoint ℂ).map (algebraMap I R)).B h = 0 ∧ ∀ i, h (j i) = u i :=
  LinearMap.exists_kernel_projection _ (chartDiagonal_surjective_of_genericExt_eq_zero he)

private theorem free_motion (v : ε → F) (h : VIdx b c → R)
    (hh : matrixDifferential b c R ((chartDiagonalPoint ℂ).map (algebraMap I R)).A
      ((chartDiagonalPoint ℂ).map (algebraMap I R)).B h = 0) :
    ∃ D : Derivation ℂ Ω Ω,
      (∀ r : F, ∃ q : P, q.totalDegree ≤ 1 ∧ D (ρ (C r)) = ρ q) ∧
      (∀ i : AIdx c b, D (ρ (X i)) = 0) ∧ (∀ t, D (y t) = 0) ∧
      (∀ i : ε, D (ρ (C (ι (.inl i)))) = ρ (C (v i))) ∧
      ∀ i : VIdx b c, ∀ z : ℕ, h i = z → D (p (.inl i)) = z := by
  let e (i : ChartDiagonalVar b c) : FreeGraphVar ε b c := .inr (.inr i)
  have hei : Function.Injective e := Sum.inr_injective.comp Sum.inr_injective
  let j₀ : I →ₐ[ℂ] F := (IsScalarTower.toAlgHom ℂ A F).comp (rename e)
  have hj₀ : Function.Injective j₀ := (IsFractionRing.injective A F).comp (rename_injective e hei)
  let j : R →ₐ[ℂ] F := IsFractionRing.liftAlgHom hj₀
  let φ : R →+* Ω := (ρ).comp (C.comp j.toRingHom)
  have hφ (i : ChartDiagonalVar b c) : φ (algebraMap I R (X i)) = ρ (C (ι (e i))) := by
    change ρ (C (j (algebraMap I R (X i)))) = _
    have hj : j (algebraMap I R (X i)) = algebraMap A F (rename e (X i)) :=
      IsFractionRing.lift_algebraMap hj₀ _
    rw [hj, rename_X]
  let m := fun i r s ↦ j (h ⟨i, r, s⟩)
  obtain ⟨D, hl, hz, hv, hg, ha, hb, hx⟩ := exists_free_graph_motion v m
  refine ⟨D, hl, hz, ?_, hv, ?_⟩
  · apply derivation_chartMap_eq_zero D p _ hg ha hb hx
    intro i l a
    ext r s
    have hu := sub_eq_zero.mp (show
        (∑ t, algebraMap I R (X (.inr ⟨⟨i, l, a⟩, r, t⟩)) * h ⟨i, t, s⟩) -
        ∑ t, h ⟨l, r, t⟩ * algebraMap I R (X (.inl ⟨⟨i, l, a⟩, t, s⟩)) = 0
      from congrFun hh ⟨⟨i, l, a⟩, r, s⟩)
    have hu' := congrArg φ hu.symm
    simp only [map_sum, map_mul, hφ] at hu'
    exact hu'
  · rintro ⟨i, r, s⟩ z hq
    have ht : D (p (.inl ⟨i, r, s⟩)) = φ (h ⟨i, r, s⟩) :=
      congrFun (congrFun (hg i) r) s
    rw [ht, hq, map_natCast]

/-- Joint independence descends to independence over the constants of
derivations with at most linear growth in the target extension variables. -/
theorem interior_graph_derivations [Finite ε] {σ : Type} (x : σ → Ω)
    (he : genericExt b c ℂ = 0) (hxy : AlgebraicIndependent ℂ (Sum.elim x y)) :
    ∃ (δ : Type) (D : δ → Derivation ℂ Ω Ω),
      (∀ t (r : F), ∃ q : P, q.totalDegree ≤ 1 ∧ D t (ρ (C r)) = ρ q) ∧
      (∀ t (i : AIdx c b), D t (ρ (X i)) = 0) ∧ (∀ t i, D t (y i) = 0) ∧
      AlgebraicIndependent (Derivation.commonConstants D) x := by
  classical
  let _ := Fintype.ofFinite ε
  obtain ⟨n, j, hcard, hu⟩ := graph_directions he
  let δ := ε ⊕ Fin n
  let z : δ → Ω := Sum.elim (fun t ↦ ρ (C (ι (.inl t)))) (fun i ↦ p (.inl (j i)))
  let u (t : δ) (i : Fin n) : R := if .inr i = t then 1 else 0
  let v (t : δ) (i : ε) : F := if .inl i = t then 1 else 0
  choose h hh hj using fun t ↦ hu (u t)
  choose D hl hz hfix hv hg using fun t ↦ free_motion (v t) (h t) (hh t)
  have hval (t : δ) : (fun i ↦ D t (z i)) = Pi.basisFun Ω δ t := by
    funext i
    rw [Pi.basisFun_apply, Pi.single_apply]
    rcases i with i | i
    · change D t (ρ (C (ι (.inl i)))) = _
      rw [hv]
      by_cases ht : Sum.inl i = t <;> simp [v, ht]
    · change D t (p (.inl (j i))) = _
      split
      · exact_mod_cast hg t (j i) 1 (by simp [u, *])
      · exact_mod_cast hg t (j i) 0 (by simp [u, *])
  refine ⟨δ, D, hl, hz, hfix, Derivation.algebraicIndependent_over_commonConstants
    D x y z hxy hfix ?_ (trdeg_free_graph hcard)⟩
  intro r
  rw [funext hval, Module.Basis.span_eq]
  exact Submodule.mem_top

end StretchedLRFiniteness.Skeleton
