/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerChart
public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerFixed
public import AFPublic.StretchedLRFiniteness.Skeleton.EquivariantForms
public import AFPublic.Shared.RingTheory.Derivation.RationalTrace
import all AFPublic.StretchedLRFiniteness.Skeleton.EquivariantForms
import all AFPublic.Shared.RingTheory.Derivation.InvariantTrace
import all AFPublic.Shared.RingTheory.Derivation.RationalTrace
import AFPublic.Shared.FieldTheory.EmbeddingPerm

/-! # The rational quotient of the partner action -/

public section

namespace StretchedLRFiniteness.Skeleton

open Derivation IsGalois

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}
variable {N J ρ σ : Type} [Field N] [Algebra (AmbientField s t) N]

local notation "L" => SolutionField s t
local notation "F" => AmbientField s t

/-- Automorphisms over the relative constants fixing the marked embedding. -/
def markedGroup (x : L →ₐ[F] N) : Set (N ≃ₐ[partnerGround x] N) :=
  {g | ∀ a, g (x a) = x a}

theorem rationalQuotient_of_fixed [FiniteDimensional F N] (x : L →ₐ[F] N)
    (h : ∀ a : N, (∀ g : N ≃ₐ[partnerGround x] N, (∀ b, g (x b) = x b) → g a = a) →
      a ∈ Set.range x) : RationalQuotient (markedGroup x) := by
  obtain ⟨I, hI, z, hz, hz', hgen, hfin⟩ := partner_chart x
  refine ⟨I, hI, z, hz, hfin, ?_, fun a ha ↦ hgen (h a ha)⟩
  intro g hg j
  obtain ⟨a, he⟩ := hz' (Set.mem_range_self j)
  rw [← he]
  exact hg a

variable {x : SolutionField s t →ₐ[AmbientField s t] N}
  {e : J ≃ {i : SolutionField s t →ₐ[AmbientField s t] N // i ≠ x}}
  {A : J → ρ → Module.Dual N (Derivation ℤ N N)}
  {B : J → σ → Module.Dual N (Derivation ℤ N N)}

/-- Every automorphism of the cover fixing the mark acts by a permutation of the partners. -/
theorem PartnerNatural.permuted (hA : PartnerNatural x e A) :
    PermutedForms (markedGroup x) A := by
  intro g hg
  have hx : ∀ a, g (x a) = x a := hg
  let g' : Gal(N/F) := { g.toRingEquiv with
    commutes' := fun a ↦ by
      change g (algebraMap F N a) = algebraMap F N a
      rw [← x.commutes, hx] }
  let τ := embeddingPerm F L N g'
  have hτ : τ x = x := AlgHom.ext hx
  let π := τ.subtypePerm (p := fun y ↦ y ≠ x) fun y ↦
    ⟨fun h hy ↦ h (by rw [hy, hτ]), fun h he ↦ h (τ.injective (he.trans hτ.symm))⟩
  let σ' := (e.trans π).trans e.symm
  refine ⟨σ', fun j ↦ hA g j (σ' j) hx ?_⟩
  intro a
  rw [show e (σ' j) = π (e j) by simp [σ']]
  rfl

theorem PartnerNatural.sum (hA : PartnerNatural x e A) (hB : PartnerNatural x e B) :
    PartnerNatural x e (fun j ↦ Sum.elim (A j) (B j)) := by
  intro g i j hx he r
  cases r with
  | inl a => exact hA g i j hx he a
  | inr b => exact hB g i j hx he b

end StretchedLRFiniteness.Skeleton
