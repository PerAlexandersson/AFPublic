/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.EquivariantForms
public import AFPublic.Shared.RingTheory.Derivation.Conjugate
import all AFPublic.StretchedLRFiniteness.Skeleton.EquivariantForms
import Mathlib.Tactic.Choose

/-! # Transport of differential forms between partners -/

namespace StretchedLRFiniteness.Skeleton

open Derivation

private noncomputable def transportForm {k N : Type} [Field k] [Field N] [Algebra k N]
    (g : N ≃ₐ[k] N) (α : Module.Dual N (Derivation ℤ N N)) :
    Module.Dual N (Derivation ℤ N N) where
  toFun X := g (α (conjDeriv g.symm X))
  map_add' X Y := by simp only [_root_.map_add]
  map_smul' c X := by
    rw [(conjDeriv g.symm).map_smulₛₗ]
    change g (α (g.symm c • conjDeriv g.symm X)) = c • g (α (conjDeriv g.symm X))
    simp only [_root_.map_smul, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "L" => SolutionField s t
local notation "F" => AmbientField s t

variable {N J ρ : Type} [Field N] [Algebra (AmbientField s t) N]

/-- Invariance under the stabilizer of one partner extends a form to a natural
family over all partners, with its original value at that partner. -/
public theorem exists_partner_natural [FiniteDimensional F N] [IsGalois F N]
    (hp : Pair.IsReduced ⟨Q, s, t⟩) (hLR : HasLRSubpairRealizations ⟨Q, s, t⟩)
    (x : L →ₐ[F] N) (e : J ≃ {i : L →ₐ[F] N // i ≠ x})
    (j : J) (α : ρ → Module.Dual N (Derivation ℤ N N))
    (hα : ∀ (g : N ≃ₐ[partnerGround x] N), (∀ a, g (x a) = x a) →
      (∀ a, g ((e j).val a) = (e j).val a) →
      ∀ r X, X ∈ relative (partnerGround x) N → α r (conjDeriv g X) = g (α r X)) :
    ∃ A, PartnerNatural x e A ∧ A j = α := by
  classical
  have hlift (i : J) : ∃ g : N ≃ₐ[partnerGround x] N, (∀ a, g (x a) = x a) ∧
      (∀ a, g ((e j).val a) = (e i).val a) ∧ (i = j → g = AlgEquiv.refl) := by
    by_cases hij : i = j
    · subst i
      exact ⟨AlgEquiv.refl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    obtain ⟨g, hg, hge⟩ := lift_partners hp hLR x e (Equiv.swap j i)
    refine ⟨g, hg, ?_, fun h ↦ False.elim (hij h)⟩
    intro a
    rw [hge j a, Equiv.swap_apply_left]
  choose φ hx he hj using hlift
  let A (i : J) (r : ρ) := transportForm (φ i) (α r)
  refine ⟨A, ?_, ?_⟩
  · intro g i l hg hge r X hX
    let b := (φ i).trans (g.trans (φ l).symm)
    have hbx (a : L) : b (x a) = x a := by
      apply (φ l).injective
      change (φ l) ((φ l).symm (g (φ i (x a)))) = (φ l) (x a)
      rw [AlgEquiv.apply_symm_apply, hx i, hg, hx l]
    have hbe (a : L) : b ((e j).val a) = (e j).val a := by
      apply (φ l).injective
      change (φ l) ((φ l).symm (g (φ i ((e j).val a)))) = (φ l) ((e j).val a)
      rw [AlgEquiv.apply_symm_apply, he i, hge, he l]
    let Y := conjDeriv (φ i).symm X
    have hy : Y ∈ relative (partnerGround x) N := (conjDeriv_mem_relative _ _).mpr hX
    have hb : conjDeriv b Y = conjDeriv (φ l).symm (conjDeriv g X) := by
      ext a
      simp only [Y, b, conjDeriv_apply, AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply,
        AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
    have hval := congrArg (φ l) (hα b hbx hbe r Y hy)
    rw [hb] at hval
    change _ = (φ l) ((φ l).symm (g (φ i (α r Y)))) at hval
    change (φ l) (α r (conjDeriv (φ l).symm (conjDeriv g X))) = g ((φ i) (α r Y))
    simpa only [AlgEquiv.apply_symm_apply] using hval
  · funext r
    apply LinearMap.ext
    intro X
    have hid : conjDeriv (φ j).symm X = X := by
      ext a
      simp only [conjDeriv_apply, hj j rfl, AlgEquiv.refl_symm, AlgEquiv.coe_refl, id_eq]
    change (φ j) (α r (conjDeriv (φ j).symm X)) = α r X
    rw [hid]
    simp only [hj j rfl, AlgEquiv.coe_refl, id_eq]

end StretchedLRFiniteness.Skeleton
