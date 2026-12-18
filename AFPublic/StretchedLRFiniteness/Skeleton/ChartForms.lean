/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedDirections
public import AFPublic.StretchedLRFiniteness.Skeleton.GeometricForms
import AFPublic.StretchedLRFiniteness.Skeleton.PartnerOrbit
import AFPublic.Shared.RingTheory.Derivation.TransportForm
import all AFPublic.StretchedLRFiniteness.Skeleton.EquivariantForms
import Mathlib.Tactic

/-! # Forms from one chart of a quiver Grassmannian -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Derivation Module

variable {Q : FiniteAcyclicQuiver} {s t a b c : Q.Vertex → ℕ} {N : Type} [Field N]
  {I J R : Type}

local notation "Ω" => Module.Dual N (Derivation ℤ N N)

/-- A family of regular closed forms from one flag. Its evaluation is
unchanged by automorphisms fixing the flag, and it kills every direction
in which the flag is constant. -/
structure ChartForms (k : Type) [Field k] [Algebra k N] (z : I → N)
    [Fintype R] (α : R → Ω) : Prop where
  regular : ∀ r, RegularForm k (α r)
  closed : ∀ r, IsClosedFormOn (relative k N) (α r)
  independent : ∀ c : R → k, c ≠ 0 → ∃ X ∈ relative k N,
    (∑ r, algebraMap k N (c r) • α r) X ≠ 0
  vanish : ∀ X ∈ relative k N, (∀ i, X (z i) = 0) → ∀ r, α r X = 0
  natural : ∀ (g : N ≃ₐ[k] N), (∀ i, g (z i) = z i) →
    ∀ r X, X ∈ relative k N → α r (conjDeriv g X) = g (α r X)

/-- The form count needed in `local-theorem-1` after bounding the
projective determinant image by the dimension of the linear system. -/
def ChartRecovery (k : Type) [Field k] [Algebra k N] (z : I → N) (d v : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (α : R → Ω), ChartForms k z α ∧ d ≤ v + Fintype.card R

local notation "L" => SolutionField s t
local notation "F" => AmbientField s t

variable [Algebra (AmbientField s t) N] [FiniteDimensional (AmbientField s t) N]
  [IsGalois (AmbientField s t) N]

theorem ChartRecovery.extend
    (hp : Pair.IsReduced ⟨Q, s, t⟩) (hLR : HasLRSubpairRealizations ⟨Q, s, t⟩)
    (x : L →ₐ[F] N) (e : J ≃ {i : L →ₐ[F] N // i ≠ x}) (j : J) {z : I → N}
    (hfix : ∀ g : N ≃ₐ[partnerGround x] N, (∀ a, g (x a) = x a) →
      (∀ a, g ((e j).val a) = (e j).val a) → ∀ i, g (z i) = z i)
    {d v : ℕ} (h : ChartRecovery (partnerGround x) z d v) :
    let B := partnerGround x
    ∃ (R : Type) (_ : Fintype R) (A : J → R → Ω), PartnerNatural x e A ∧
      (∀ X ∈ relative B N, (∀ i, X (z i) = 0) → X ∈ formKernel B A {j}) ∧
      (∀ t, finrank N (formKernel B A {j}) + t = finrank N (relative B N) →
        ProjectionForms B A j t) ∧ d ≤ v + Fintype.card R := by
  classical
  intro B
  obtain ⟨R, _, α, ha, hd⟩ := h
  obtain ⟨A, hA, he⟩ := exists_partner_natural hp hLR x e j α
    (fun g hx hy ↦ ha.natural g (hfix g hx hy))
  refine ⟨R, inferInstance, A, hA, ?_, ?_, hd⟩
  · intro X hx hz
    refine (mem_formKernel B A {j} X).mpr ⟨hx, ?_⟩
    intro i hi
    rw [Finset.mem_singleton.mp hi, he]
    exact ha.vanish X hx hz
  · intro t ht
    have him (i : J) : ∃ g : N ≃ₐ[B] N,
        ∀ r X, X ∈ relative B N → A i r (conjDeriv g X) = g (α r X) := by
      obtain ⟨g, hx, hg⟩ := lift_partners hp hLR x e (Equiv.swap j i)
      have hy := hg j
      rw [Equiv.swap_apply_left] at hy
      exact ⟨g, he ▸ hA g j i hx hy⟩
    refine ⟨ht, ?_, ?_, ?_⟩
    · intro c hc
      simpa only [groundFormCombination, he] using ha.independent c hc
    · intro i r
      obtain ⟨g, hg⟩ := him i
      exact (ha.regular r).transport g (hg r)
    · intro i r
      obtain ⟨g, hg⟩ := him i
      exact (ha.closed r).transport g (hg r)

end StretchedLRFiniteness.Skeleton
