/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ChartForms
import all AFPublic.StretchedLRFiniteness.Skeleton.GeometricForms
import Mathlib.Tactic

/-!
# Reduction to forms on the two individual Grassmannians

For `local-theorem-1` we only require forms at one point of each generic
flag fiber. We deduce the rank estimates and all permutation conditions.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Derivation Module

/-- For each flag chart, recover the degree up to the dimension of the
linear system, using independent regular closed forms over the fixed outputs. -/
def FlagFormRecovery : Prop :=
  ∀ (p : Pair), TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff →
    HasLRSubpairRealizations p →
    ∀ a b c, InteriorRank p a b c →
    ∀ (N k : Type) [Field N] [Algebra ℂ N] [Field k] [CharZero k] [Algebra k N]
      [Algebra.EssFiniteType k N] [Fact (algebraicClosure k N = ⊥)]
      (z : ChartVar a b → N) (w : ChartVar b c → N),
      FlagDirections (relative k N) z w →
      ChartRecovery k z p.sourceDegree (p.coeff - 1) ∧
        ChartRecovery k w p.targetDegree (p.coeff - 1)

variable {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ} {N : Type} [Field N]

local notation "S₀" => (a + b)
local notation "T₀" => (b + c)
local notation "L" => SolutionField (a + b) (b + c)
local notation "F" => AmbientField (a + b) (b + c)

set_option maxHeartbeats 800000 in
-- We compare the ambient, complex and marked scalar structures on N.
theorem FlagFormRecovery.at_pair (h : FlagFormRecovery)
    [Algebra F N] [FiniteDimensional F N] [IsGalois F N]
    (hterm : TerminalPresentation ⟨Q, S₀, T₀⟩)
    (hp : Pair.IsReduced ⟨Q, S₀, T₀⟩) (hk : 4 ≤ Pair.coeff ⟨Q, S₀, T₀⟩)
    (hLR : HasLRSubpairRealizations ⟨Q, S₀, T₀⟩)
    (hr : InteriorRank ⟨Q, S₀, T₀⟩ a b c)
    (x : L →ₐ[F] N) {n : ℕ} (e : Fin n ≃ {i : L →ₐ[F] N // i ≠ x}) (j : Fin n) :
    HasGeometricForms ⟨Q, S₀, T₀⟩ a b c x e j := by
  let _ : Algebra ℂ N := (x.toRingHom.comp (algebraMap ℂ L)).toAlgebra
  let _ : CharZero N := charZero_of_injective_algebraMap (algebraMap ℂ N).injective
  let B := partnerGround x
  let _ : CharZero B := inferInstance
  let _ : Fact (algebraicClosure B N = ⊥) := ⟨algebraicClosure.algebraicClosure_eq_bot _ _⟩
  let _ : Algebra.EssFiniteType B N := partner_essFiniteType x
  let _ : FiniteDimensional N (relative B N) := finite_partner_relative x
  obtain ⟨π, ρ, p, hi, hf, _, _, hfix⟩ := exists_ordered_fixed hp hr x (e j).val (e j).property
  have hd := first_mark_directions x π ρ p hi hf
  obtain ⟨hz, hw⟩ := h _ hterm hp hk hLR _ _ _ hr N B _ _ hd
  obtain ⟨I, _, A, ha, hA, ht, h₁⟩ := hz.extend hp hLR x e j
    (fun g hx hy ↦ (hfix g.toAlgHom.toRingHom hx hy).1)
  obtain ⟨U, _, C, hc, hC, hu, h₂⟩ := hw.extend hp hLR x e j
    (fun g hx hy ↦ (hfix g.toAlgHom.toRingHom hx hy).2)
  obtain ⟨r, s, hR, hS, hsum⟩ := hd.ranks (formKernel_le B A {j}) (formKernel_le B C {j}) hA hC
  exact ⟨I, U, inferInstance, inferInstance, A, C, r, s, ha, hc, ht r hR, hu s hS,
    hsum.1, hsum.2.1, hsum.2.2, h₁, h₂⟩

private theorem specialize_cover (p : Pair) (hp : p.IsReduced)
    (a b c : p.quiver.Vertex → ℕ)
    (h : ∀ {K : Type} [Field K] [Algebra (AmbientField p.source p.target) K]
      [FiniteDimensional (AmbientField p.source p.target) K]
      [IsGalois (AmbientField p.source p.target) K]
      (x : SolutionField p.source p.target →ₐ[AmbientField p.source p.target] K)
      {n : ℕ} (e : Fin n ≃ {i : SolutionField p.source p.target →ₐ[
        AmbientField p.source p.target] K // i ≠ x}) (j : Fin n), HasGeometricForms p a b c x e j) :
    ∀ (x : SolutionLabels p) (n : ℕ) (e : Fin n ≃ Partner p x) (j : Fin n),
      HasGeometricForms p a b c x e j := by
  let E := AmbientField p.source p.target
  let _ : FiniteDimensional E (SolutionField p.source p.target) := (solutionField_degree hp.1.1).1
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  intro x n e j
  exact h x e j

theorem FlagFormRecovery.geometric (h : FlagFormRecovery) : GeometricFormRecovery := by
  rintro ⟨Q, s, t⟩ hterm hp hk hLR a b c hr
  change Q.Vertex → ℕ at a b c
  apply specialize_cover _ hp
  have hs : s = a + b := hr.source
  have ht : t = b + c := hr.target
  subst s t
  intro K _ _ _ _ x n e j
  exact h.at_pair hterm hp hk hLR hr x e j

end StretchedLRFiniteness.Skeleton
