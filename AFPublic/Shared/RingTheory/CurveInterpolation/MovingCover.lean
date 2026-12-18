/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import AFPublic.Shared.RingTheory.Kaehler.BasisConstraints
public import AFPublic.Shared.LinearAlgebra.CechLocalCover
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.IndependentPoints
import AFPublic.Shared.FieldTheory.SmallConstants
import AFPublic.Shared.LinearAlgebra.CechCubeField
import AFPublic.Shared.LinearAlgebra.CechCubePoints
import AFPublic.Shared.RingTheory.Branch.MixedCorrections
import AFPublic.Shared.RingTheory.Derivation.IndependentBlocks
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Finite.Sigma
import Mathlib.Tactic.Choose

/-! # The product cover from moving samples on the auxiliary curves -/

public section

namespace CechCube

open ParameterCurve KaehlerDifferential

/-- A sampling system for one curve with `r` moving samples besides the mark. The
scalar correction is chosen after the samples but before the chart and the product
point. It is regular wherever the velocities of the samples can be prescribed. -/
@[expose] def MovingSystem {F R J : Type} [Field F] [Algebra ℂ F] [Field R] [Algebra ℂ R]
    {n : ℕ} (A : J → Subalgebra ℂ F) (e : Fin n → F →ₐ[ℂ] R) (h : J → F) : Prop :=
  ∃ (r m : ℕ) (ω : ∀ j, Fin m → KaehlerDifferential ℤ (A j))
    (θ : Fin m → regularClosed ℂ F) (s : Set ℂ),
    s.Finite ∧
    (∀ i l, KaehlerDifferential.map ℂ ℂ (A i) F
      (KaehlerDifferential.map ℤ ℂ (A i) (A i) (ω i l)) = (θ l).val) ∧
    ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ], s ⊆ Set.range (algebraMap k ℂ) →
    ∀ x : Fin r → ℂ, ∃ t : R,
    ∀ (u : Fin n → J) (B : Subalgebra ℂ R) [IsFractionRing B R] (ρ : B →ₐ[ℂ] ℂ)
      (y : ∀ i, A (u i) →ₐ[ℂ] ℂ), (∀ b, ρ b ≠ 0 → IsUnit b) →
      (∀ i (a : A (u i)), ∃ b : B, (b : R) = e i a ∧ ρ b = y i a) →
      ∀ (d : ℕ) (β : Derivation k ℂ ℂ →ₗ[ℂ] (Fin d → ℂ)),
        (∀ X : Derivation k ℂ ℂ, β X = 0 →
          ∀ l, (∑ i, pointEvaluation k (y i) (ω (u i) l) X) = 0) →
        (∀ v : Fin r → ℂ, ∃ X : Derivation k ℂ ℂ, β X = 0 ∧ ∀ l, X (x l) = v l) →
        t - ∑ i, e i (h (u i)) ∈ B

/-- A single block of samples moves freely on all curves at the given product point.
The resulting corrections supply the cover used by the cube obstruction. -/
theorem moving_systems_cover {F H J P : Type} [Field F] [Algebra ℂ F] [Fintype H]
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
      MovingSystem A e (v a)) :
    HasLocalCover ℂ S z d := by
  classical
  obtain ⟨R, _, _, e, he, hfrac⟩ := product_fraction_field ℂ F n
  choose r m ω θ s hs hω hsys using fun i ↦ hc i R e
  let Ω (j : J) (l : Σ i, Fin (m i)) := ω l.1 j l.2
  obtain ⟨w, hw, hβ⟩ := basis_constraints (fun i ↦ ↥(A i)) basis Ω (fun l ↦ θ l.1 l.2)
    (fun j l ↦ hω l.1 j l.2)
  have hfin : (⋃ i, s i).Countable := (Set.finite_iUnion hs).countable
  obtain ⟨k, _, _, hk⟩ := IntermediateField.small_constants ((⋃ i, s i) ∪ w)
    (hfin.union hw.countable)
  have hk₁ (i) : s i ⊆ Set.range (algebraMap k ℂ) :=
    fun a ha ↦ ⟨⟨a, hk (.inl (Set.mem_iUnion.mpr ⟨i, ha⟩))⟩, rfl⟩
  have hk₂ : w ⊆ Set.range (algebraMap k ℂ) := fun a ha ↦ ⟨⟨a, hk (.inr ha)⟩, rfl⟩
  let T := Σ i, Fin (r i)
  obtain ⟨x, hx⟩ := independent_points k (Σ _ : Fin (d + 1), T)
  choose t ht using fun a i ↦ hsys i k (hk₁ i) (fun l ↦ x ⟨a, i, l⟩)
  refine ⟨J, inferInstance, inferInstance, A, h, ha, R, inferInstance, inferInstance, e, he,
    fun a j ↦ ∑ i, algebraMap ℂ R (b j i) * t a i, ?_⟩
  intro u m hm
  let : ∀ i, Algebra.FiniteType ℂ ((A ∘ u) i) :=
    fun i ↦ inferInstanceAs (Algebra.FiniteType ℂ (A (u i)))
  let : ∀ i, IsFractionRing ((A ∘ u) i) F :=
    fun i ↦ inferInstanceAs (IsFractionRing (A (u i)) F)
  obtain ⟨B, ρ, y, hB, hρ, hy⟩ := product_point e (A ∘ u) m hm
  let : IsFractionRing B R := hfrac (A ∘ u) B fun i a har ↦ by
    obtain ⟨c, heq, _⟩ := hy i ⟨a, har⟩
    exact (show (c : R) = e i a from heq) ▸ c.property
  obtain ⟨β, hβ'⟩ := hβ k hk₂ n u y
  obtain ⟨a, ha'⟩ := Derivation.independent_blocks (ι := fun _ ↦ T)
    (fun a l ↦ x ⟨a, l⟩) hx β
  have hreg (i) : t a i - ∑ l, e l (v i (u l)) ∈ B := by
    refine ht a i u B ρ y hρ hy d β (fun X hX l ↦ hβ' X hX ⟨i, l⟩) fun w ↦ ?_
    let f : Fin (r i) → T := fun l ↦ ⟨i, l⟩
    have hf : Function.Injective f := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨D, hD, hval⟩ := ha' (Function.extend f w 0)
    exact ⟨D, hD, fun l ↦ (hval (f l)).trans (hf.extend_apply _ _ _)⟩
  refine ⟨a, fun j ↦ hB ⟨_, ?_⟩⟩
  simp only [hv]
  exact mixed_corrections e B (fun i l ↦ v i (u l)) (t a) (b j) hreg

end CechCube
