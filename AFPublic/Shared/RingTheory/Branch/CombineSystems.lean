/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.CurveSystem
import AFPublic.Shared.RingTheory.Branch.MixedCorrections
import AFPublic.Shared.LinearAlgebra.CechCubeField
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Finite.Sigma
import Mathlib.Tactic.Choose

/-! # Combining the separate interpolation systems over the same product field -/

public section

namespace CechCube

open Matrix KaehlerDifferential

/-- Each curve comes with its own projected equations and one scalar correction.
We impose all the equations together and combine the corrections using the
coefficient velocities. -/
theorem curve_systems_cover {F H J P : Type} [Field F] [Algebra ℂ F] [Fintype H]
    [Finite J] [Nonempty J] {n d : ℕ} (S : P → Subring F) (z : P → Fin n → F)
    (A : J → Subalgebra ℂ F) [∀ j, Algebra.FiniteType ℂ (A j)]
    [∀ j, Algebra.FormallySmooth ℂ (A j)] [∀ j, IsFractionRing (A j) F]
    (h : J → Fin n → F)
    (ha : ∀ p, ∀ m : Ideal (S p), m.IsMaximal → ∃ j : J,
      (∀ a ∈ A j, ∃ b : S p, b ∉ m ∧ (b : F) * a ∈ S p) ∧
        ∀ i, ∃ b : S p, b ∉ m ∧ (b : F) * (z p i - h j i) ∈ S p)
    (basis : Module.Basis (Fin d) ℂ (regularClosed ℂ F))
    (v : H → J → F) (b : Fin n → H → ℂ)
    (hv : ∀ j i, h j i = ∑ a, algebraMap ℂ F (b i a) * v a j)
    (hc : ∀ a, ∀ (R : Type) [Field R] [Algebra ℂ R] (e : Fin n → F →ₐ[ℂ] R),
      CurveSystem A e (v a)) :
    HasLocalCover ℂ S z d := by
  classical
  obtain ⟨R, _, _, e, he, hfrac⟩ := product_fraction_field ℂ F n
  choose N m ω θ s hs hω hsys using fun a ↦ hc a R e
  let Ω (j : J) (l : Σ a, Fin (m a)) := ω l.1 j l.2
  have hfin : (⋃ a, s a).Countable := (Set.finite_iUnion hs).countable
  apply hasLocalCover_of_fixed_product S z A h ha Ω basis (fun l ↦ θ l.1 l.2)
    (fun j l ↦ hω l.1 j l.2) N _ hfin e he
  intro k _ _ _ _ _ hk x hx
  have hx' (a : Fin (d + 1)) (i : H) : AlgebraicIndependent k (x a i) := by
    exact hx.comp (fun r : Fin (N i) ↦ ⟨a, i, r⟩) (sigma_mk_injective.comp sigma_mk_injective)
  choose t ht using fun a i ↦
    hsys i k (Set.Subset.trans (Set.subset_iUnion s i) hk) (x a i) (hx' a i)
  refine ⟨fun a j ↦ ∑ i, algebraMap ℂ R (b j i) * t a i, ?_⟩
  intro u B ρ y hρ hy β hβ
  let : ∀ r, IsFractionRing ((A ∘ u) r) F :=
    fun r ↦ inferInstanceAs (IsFractionRing (A (u r)) F)
  let : IsFractionRing B R := hfrac (A ∘ u) B fun r a har ↦ by
    obtain ⟨c, heq, _⟩ := hy r ⟨a, har⟩
    exact (show (c : R) = e r a from heq) ▸ c.property
  choose φ hφ hf using fun a i ↦ ht a i u B ρ y hρ hy d β
    (fun X hX l ↦ hβ X hX ⟨i, l⟩)
  refine ⟨φ, hφ, ?_⟩
  intro a hinj
  choose M c hM hsol using fun i ↦ hf a i (hinj i)
  refine ⟨M, c, hM, ?_⟩
  intro w hw j
  simp only [hv]
  exact mixed_corrections e B (fun i r ↦ v i (u r)) (t a) (b j)
    (fun i ↦ hsol i (w i) (hw i))

end CechCube
