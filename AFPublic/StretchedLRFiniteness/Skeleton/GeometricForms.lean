/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.PartnerTrace
public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedForms
public import AFPublic.Shared.RingTheory.Derivation.RegularForm
import all AFPublic.StretchedLRFiniteness.Skeleton.FormRecovery
import Mathlib.Tactic

/-!
# Geometric input on the normal closure

In `albanese-theorem-1` we measure both ranks and independence at a single
partner. The marked solution determines the ground field.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Derivation Module Quiver.RepSpace

variable {K k ρ σ J : Type} [Field K] [Field k] [Algebra k K]

local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- The single projection data at a distinguished partner, with the
relative differential identities on the cover. -/
structure ProjectionForms (k : Type) [Field k] [Algebra k K] [Fintype ρ]
    (α : J → ρ → Ω) (j : J) (t : ℕ) : Prop where
  single : finrank K (formKernel k α {j}) + t = finrank K (relative k K)
  independent : ∀ c : ρ → k, c ≠ 0 →
    ∃ X ∈ relative k K, groundFormCombination α c j X ≠ 0
  regular : ∀ i r, RegularForm k (α i r)
  closed : ∀ i r, IsClosedFormOn (relative k K) (α i r)

variable [Fintype J] {α : J → ρ → Module.Dual K (Derivation ℤ K K)}
  {β : J → σ → Module.Dual K (Derivation ℤ K K)} {j : J} {t u : ℕ}

variable [CharZero k] {G : Set (K ≃ₐ[k] K)}

theorem ProjectionForms.ordered [DecidableEq J] [Fintype ρ]
    (h : ProjectionForms k α j t) (ha : JointAction k α β) (hr : JointRegular k α β)
    (hG : RationalQuotient G) (hp : PermutedForms G α) :
    OrderedForms k α t where
  single i := by
    rw [ha.symmetric {i} {j} (by simp)]
    exact h.single
  symmetric := ha.symmetric
  labels := ha.labels
  regular := hr.regular
  wedge := hG.wedge hp h.regular

theorem ProjectionForms.mixed [Fintype ρ] [Fintype σ]
    (h : ProjectionForms k α j t) (h' : ProjectionForms k β j u)
    (ha : JointAction k α β) (hr : JointRegular k α β)
    (hG : RationalQuotient G) (hp : PermutedForms G α) (hq : PermutedForms G β)
    (hm : PermutedForms G (fun j ↦ Sum.elim (α j) (β j))) :
    MixedForms k α β where
  closed := h.closed
  independent c hc := by
    obtain ⟨X, hx, hn⟩ := h.independent c hc
    exact ⟨X, hx, j, hn⟩
  trace := hG.trace hp h.regular
  closed_right := h'.closed
  trace_right := hG.trace hq h'.regular
  mixed := hG.mixed hm h.regular h'.regular
  noExact s c _ := hr.noExact s c
  permutation s c _ := ha.permutation s c

/-- The projections at one partner and the estimates of `local-theorem-1`. -/
def HasGeometricForms (p : Pair) (a b c : p.quiver.Vertex → ℕ)
    {N : Type} [Field N] [Algebra (AmbientField p.source p.target) N]
    (x : SolutionField p.source p.target →ₐ[AmbientField p.source p.target] N)
    {n : ℕ} (e : Fin n ≃ {i : SolutionField p.source p.target →ₐ[
      AmbientField p.source p.target] N // i ≠ x}) (j : Fin n) : Prop :=
    let B := partnerGround x
    ∃ (I U : Type) (_ : Fintype I) (_ : Fintype U)
      (A : Fin n → I → Module.Dual N (Derivation ℤ N N))
      (C : Fin n → U → Module.Dual N (Derivation ℤ N N)) (r s : ℕ),
      PartnerNatural x e A ∧ PartnerNatural x e C ∧
      ProjectionForms B A j r ∧ ProjectionForms B C j s ∧
      finrank N (formKernel B A {j} ⊓ formKernel B C {j} : Submodule N (Derivation ℤ N N))
        + r + s = finrank N (relative B N) ∧
      r ≤ genericHom a b ℂ ∧ s ≤ genericHom b c ℂ ∧
      p.sourceDegree ≤ p.coeff - 1 + Fintype.card I ∧
      p.targetDegree ≤ p.coeff - 1 + Fintype.card U

/-- The outstanding construction uses the actual solution cover. -/
def GeometricFormRecovery : Prop :=
  ∀ (p : Pair), TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff →
    HasLRSubpairRealizations p →
    ∀ a b c, InteriorRank p a b c → ∀ (x : SolutionLabels p)
      (n : ℕ) (e : Fin n ≃ Partner p x) (j : Fin n), HasGeometricForms p a b c x e j

theorem HasGeometricForms.residual {p : Pair} {a b c : p.quiver.Vertex → ℕ}
    {N : Type} [Field N] [Algebra (AmbientField p.source p.target) N]
    [FiniteDimensional (AmbientField p.source p.target) N]
    [IsGalois (AmbientField p.source p.target) N]
    {x : SolutionField p.source p.target →ₐ[AmbientField p.source p.target] N}
    {n : ℕ} {e : Fin n ≃ {i : SolutionField p.source p.target →ₐ[
      AmbientField p.source p.target] N // i ≠ x}} {j : Fin n}
    (h : HasGeometricForms p a b c x e j) (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p)
    (hG : RationalQuotient (markedGroup x)) :
    HasResidualForms p a b c n := by
  let F := AmbientField p.source p.target
  let B := partnerGround x
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let _ : CharZero N := charZero_of_injective_algebraMap (algebraMap F N).injective
  let _ : CharZero B := inferInstance
  let _ : Fact (algebraicClosure B N = ⊥) := ⟨algebraicClosure.algebraicClosure_eq_bot _ _⟩
  obtain ⟨I, U, _, _, A, C, r, s, hA, hC, h₁, h₂, hd⟩ := h
  have ha := jointAction_of_partners hp hLR hA hC
  let _ : Algebra.EssFiniteType B N := partner_essFiniteType x
  have hr := jointRegular_of_regular h₁.regular h₂.regular
  exact ⟨B, N, I, U, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, finite_partner_relative x, inferInstance, inferInstance,
    A, C, r, s, j, h₁.ordered ha hr hG hA.permuted, h₂.ordered ha.symm hr.symm hG hC.permuted,
    h₁.mixed h₂ ha hr hG hA.permuted hC.permuted (hA.sum hC).permuted,
    h₂.mixed h₁ ha.symm hr.symm hG hC.permuted hA.permuted (hC.sum hA).permuted, hd⟩

set_option maxHeartbeats 800000 in
-- We compare the inherited scalar structures on the normal closure.
/-- The geometric families automatically have the required symmetry over
the relative algebraic closure of the diagonal field. -/
theorem GeometricFormRecovery.residual (h : GeometricFormRecovery) : ResidualFormRecovery := by
  classical
  intro p hterm hp hk hLR a b c habc x hx
  let F := AmbientField p.source p.target
  let E := SolutionField p.source p.target
  let _ : FiniteDimensional F E := (solutionField_degree hp.1.1).1
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let _ : Finite (Partner p x) :=
    Finite.of_injective (fun y : Partner p x ↦ y.val) Subtype.val_injective
  let e := (Finite.equivFin (Partner p x)).symm
  let j := e.symm hx.some
  exact (h p hterm hp hk hLR a b c habc x _ e j).residual hp hLR
    (rationalQuotient_of_fixed x (mem_range_of_partner_fixed p hp hLR x))

end StretchedLRFiniteness.Skeleton
