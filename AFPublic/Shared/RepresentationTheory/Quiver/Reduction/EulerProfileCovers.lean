/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerLevelCover
import Mathlib.Tactic

/-!
# Covering all Euler systems with prescribed Hilbert functions

For the projection steps of `models-proposition-1` we retain covering
information for every balanced dimension pair. We test the Hilbert
function only in positive degrees.
-/

public section

namespace Quiver.RepSpace.Reduction

variable (k : Type) [Field k] (Q : Type) [Fintype Q] [Quiver.{0} Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- A fixed level covers the ray whenever its dimensions satisfy the predicate. -/
@[expose] def ProfileCover {Q : Type} [Fintype Q] [Quiver.{0} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (P : (ℕ → ℕ) → Prop) (m : ℕ)
    (b : Q → ℕ) (θ : Q → ℤ) : Prop :=
  ∀ F : ℕ → ℕ, P F →
    (∀ n : ℕ, 0 < n → Module.finrank k (semiInvariants k b (n • θ)) = F n) →
    ∀ I : Ideal (MvPolynomial (RepVar b) k), I.IsPrime →
      ∀ n : ℕ, 0 < n → ∀ f ∈ semiInvariants k b (n • θ), f ∉ I →
        ∃ g ∈ semiInvariants k b (m • θ), g ∉ I

/-- Covering property on the entire quiver, in both orientations. -/
@[expose] def EulerProfileCovers (P : (ℕ → ℕ) → Prop) (m : ℕ) : Prop :=
  ∀ a b : Q → ℕ, eulerForm Q (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) = 0 →
    ProfileCover k P m a (eulerWeightRight b) ∧ ProfileCover k P m b (coordLeftEulerWeight a)

variable {k Q} {Q' : Type} [Fintype Q'] [Quiver.{0} Q'] [∀ i j : Q', Fintype (i ⟶ j)]

/-- Descent along a polynomial substitution identifying all homogeneous pieces. -/
theorem ProfileCover.of_map {R : (ℕ → ℕ) → Prop} {m : ℕ} {a : Q → ℕ} {b : Q' → ℕ}
    {θ : Q → ℤ} {χ : Q' → ℤ} (h : ProfileCover k R m a θ)
    (φ : MvPolynomial (RepVar a) k →ₐ[k] MvPolynomial (RepVar b) k)
    (he : ∀ n : ℕ, (semiInvariants k a (n • θ)).map φ.toLinearMap =
      semiInvariants k b (n • χ))
    (hi : ∀ n : ℕ, Function.Injective
      (φ.toLinearMap.domRestrict (semiInvariants k a (n • θ)))) :
    ProfileCover k R m b χ := by
  intro F hF hl I hI n hn f hf hne
  have hd (j : ℕ) (hj : 0 < j) : Module.finrank k (semiInvariants k a (j • θ)) = F j := by
    let L := φ.toLinearMap
    let S := semiInvariants k a (j • θ)
    let e := (LinearEquiv.ofInjective (L.domRestrict S) (hi j)).trans
      (LinearEquiv.ofEq _ _ ((LinearMap.range_domRestrict S L).trans (he j)))
    exact e.finrank_eq.trans (hl j hj)
  rw [← he n] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨s, hs, hsi⟩ := h F hF hd (I.comap φ.toRingHom) (Ideal.IsPrime.comap _) n hn g hg hne
  rw [← he m]
  exact ⟨φ s, ⟨s, hs, rfl⟩, hsi⟩

end Quiver.RepSpace.Reduction
