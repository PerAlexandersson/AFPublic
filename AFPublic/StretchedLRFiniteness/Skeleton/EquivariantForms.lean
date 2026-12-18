/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerTangent
public import AFPublic.StretchedLRFiniteness.Skeleton.FormRecovery
import AFPublic.Shared.RingTheory.Derivation.Conjugate
public import AFPublic.Shared.RingTheory.Derivation.FormKernels
public import AFPublic.Shared.RingTheory.Derivation.GroundMixed
public import AFPublic.Shared.LinearAlgebra.LabelKernels
import AFPublic.Shared.RingTheory.Derivation.PermutedKernels
import Mathlib.Tactic

/-!
# Symmetry of the relative evaluation maps

We deduce the permutation conditions of `albanese-theorem-1` from the
action of the geometric stabilizer on the partner labels.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Derivation Quiver.RepSpace Module Submodule

variable {K k ρ σ J : Type} [Field K] [Field k] [Algebra k K]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- Every permutation of the partners acts simultaneously on both families. -/
def JointAction (k : Type) [Field k] [Algebra k K] (α : J → ρ → Ω) (β : J → σ → Ω) : Prop :=
  ∀ π : Equiv.Perm J, ∃ g : K ≃ₐ[k] K,
    (∀ j r X, X ∈ relative k K → α (π j) r (conjDeriv g X) = g (α j r X)) ∧
    ∀ j s X, X ∈ relative k K → β (π j) s (conjDeriv g X) = g (β j s X)

variable {α : J → ρ → Module.Dual K (Derivation ℤ K K)}
  {β : J → σ → Module.Dual K (Derivation ℤ K K)}

theorem JointAction.symm (h : JointAction k α β) : JointAction k β α := by
  intro π
  obtain ⟨g, ha, hb⟩ := h π
  exact ⟨g, hb, ha⟩

theorem JointAction.permutation [Fintype ρ] [Fintype J] (h : JointAction k α β)
    (s : σ) (c : ρ → k) (d : J → k)
    (hz : ∀ X ∈ groundFormKernel α c, ∑ j, algebraMap k K (d j) * β j s X = 0)
    (π : Equiv.Perm J) (X : D) (hx : X ∈ groundFormKernel α c) :
    ∑ j, algebraMap k K (d j) * β (π j) s X = 0 := by
  obtain ⟨g, ha, hb⟩ := h π
  obtain ⟨Y, rfl⟩ := (conjDeriv g).surjective X
  have hy := (conjDeriv_mem_relative g Y).mp hx.1
  have hy' : Y ∈ groundFormKernel α c := by
    refine ⟨hy, (mem_iInf _).mpr fun j ↦ LinearMap.mem_ker.mpr ?_⟩
    have hh := LinearMap.mem_ker.mp ((mem_iInf _).mp hx.2 (π j))
    apply g.injective
    simp only [groundFormCombination, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_zero, map_sum, map_mul, g.commutes, fun r ↦ ha j r Y hy] at hh ⊢
    exact hh
  have he := congrArg g (hz Y hy')
  simpa only [map_zero, map_sum, map_mul, g.commutes, fun j ↦ hb j s Y hy] using he

section

variable [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem JointAction.symmetric (h : JointAction k α β)
    (S U : Finset J) (hSU : S.card = U.card) :
    finrank K (formKernel k α S) = finrank K (formKernel k α U) := by
  apply formKernel_symmetric α _ S U hSU
  intro π
  obtain ⟨g, ha, _⟩ := h π
  exact ⟨g, conjDeriv g, conjDeriv_mem_relative g, ha⟩

theorem JointAction.labels (h : JointAction k α β)
    (S : Finset J) {m : ℕ} (e : Fin m ≃ ↥(Sᶜ : Finset J)) (U V : Finset (Fin m))
    (hUV : U.card = V.card) :
    finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) U) =
      finrank K (labelSum (fun i ↦ formKernel k α (insert (e i).val S)) V) := by
  apply formKernel_labels α _ S e U V hUV
  intro π
  obtain ⟨g, ha, _⟩ := h π
  exact ⟨g, conjDeriv g, conjDeriv_mem_relative g, ha⟩

end

section Partners

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "L" => SolutionField s t
local notation "F" => AmbientField s t

variable {N : Type} [Field N] [Algebra (AmbientField s t) N]

/-- Each permutation of the unmarked labels can be realized over the relative constants. -/
theorem lift_partners [FiniteDimensional F N] [IsGalois F N]
    (hp : Pair.IsReduced ⟨Q, s, t⟩) (hLR : HasLRSubpairRealizations ⟨Q, s, t⟩)
    (x : L →ₐ[F] N) (e : J ≃ {i : L →ₐ[F] N // i ≠ x}) (π : Equiv.Perm J) :
    ∃ g : N ≃ₐ[partnerGround x] N, (∀ a, g (x a) = x a) ∧
      ∀ j a, g ((e j).val a) = (e (π j)).val a := by
  let τ := (e.symm.trans π).trans e
  obtain ⟨g, hc, hx, hg⟩ := geometric_partner_permutations hp hLR x τ
  let g' : N ≃ₐ[partnerGround x] N :=
    { g.toRingEquiv with
      commutes' := fun a ↦ hc a (mem_algebraicClosure_iff.mp a.property) }
  refine ⟨g', fun a ↦ DFunLike.congr_fun hx a, fun j a ↦ ?_⟩
  have he : τ (e j) = e (π j) := by simp [τ]
  have h := hg (e j)
  rw [he] at h
  exact DFunLike.congr_fun h a

/-- Evaluation at a partner is natural in the two marked embeddings. -/
def PartnerNatural (x : L →ₐ[F] N) (e : J ≃ {i : L →ₐ[F] N // i ≠ x})
    (ω : J → ρ → Module.Dual N (Derivation ℤ N N)) : Prop :=
  ∀ (g : N ≃ₐ[partnerGround x] N) (i j : J),
    (∀ a, g (x a) = x a) → (∀ a, g ((e i).val a) = (e j).val a) →
    ∀ r X, X ∈ relative (partnerGround x) N → ω j r (conjDeriv g X) = g (ω i r X)

theorem jointAction_of_partners [FiniteDimensional F N] [IsGalois F N]
    (hp : Pair.IsReduced ⟨Q, s, t⟩) (hLR : HasLRSubpairRealizations ⟨Q, s, t⟩)
    {x : L →ₐ[F] N} {e : J ≃ {i : L →ₐ[F] N // i ≠ x}}
    {A : J → ρ → Module.Dual N (Derivation ℤ N N)}
    {B : J → σ → Module.Dual N (Derivation ℤ N N)}
    (hA : PartnerNatural x e A) (hB : PartnerNatural x e B) :
    JointAction (partnerGround x) A B := by
  intro π
  obtain ⟨g, hx, hg⟩ := lift_partners hp hLR x e π
  exact ⟨g, fun j ↦ hA g j (π j) hx (hg j), fun j ↦ hB g j (π j) hx (hg j)⟩

end Partners

end StretchedLRFiniteness.Skeleton
