/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DivisorTransfer
public import AFPublic.Shared.RingTheory.Derivation.LogCover
public import AFPublic.Shared.RingTheory.Derivation.ConstantDisjoint
import all AFPublic.StretchedLRFiniteness.Skeleton.DivisorTransfer
import Mathlib.Tactic

/-!
# A product cover suffices for the bound on the determinant divisor

The remaining construction for `local-theorem-1` concerns scalar entries
on a fixed hypersurface. No stability or representation data are required
in this sufficient condition.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace Derivation

/-- On a fixed hypersurface over the common constants, take the branchwise
generators of the fractional ideal of a finite vector. For any list of
velocities, cover their logarithmic derivatives on the product by one
more local choice than the number of independent forms produced. -/
@[expose] def FixedHypersurfaceCovers : Prop :=
  ∀ (σ : Type) [Finite σ] (f : MvPolynomial σ ℂ), Irreducible f →
    ∀ (F : Type) [Field F] [Algebra ℂ F] (φ : MvPolynomial σ ℂ →+* F),
      (∀ a : ℂ, φ (C a) = algebraMap ℂ F a) →
      (∀ r, φ r = 0 ↔ f ∣ r) → (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
      ∀ (P : Type) (R : P → Subring F),
        (∀ p, ∃ J : Ideal (MvPolynomial σ ℂ), J.IsPrime ∧ J.height ≤ 2 ∧ f ∈ J ∧
          ∀ x, x ∈ R p ↔ ∃ u ∉ J, ∃ y, φ u * x = φ y) →
        ∀ (I : Type) [Fintype I] (w : I → F) (c : P → F), w ≠ 0 →
          (∀ p, c p ≠ 0 ∧ (∀ i, IsIntegral (R p) (c p * w i)) ∧
            ∃ r : I → F, (∀ i, IsIntegral (R p) (r i)) ∧ ∑ i, r i * (c p * w i) = 1) →
          ∀ (D : IntermediateField ℚ ℂ), IsAlgClosed D →
            let X₀ := Set.range fun i ↦ φ (X i)
            let L := IntermediateField.adjoin D X₀
            L.FG → L.LinearDisjoint ℂ → IntermediateField.adjoin ℂ X₀ = ⊤ →
            ∀ (n : ℕ) (δ : Fin n → Derivation ℤ F F),
              (∀ j, ∀ x ∈ L, δ j x = 0) →
              (∀ j, ∃ d : Derivation ℤ ℂ ℂ, ∀ x,
                δ j (algebraMap ℂ F x) = algebraMap ℂ F (d x)) →
              ∃ (d : ℕ) (ω : Fin d → KaehlerDifferential ℂ F),
                LinearIndependent ℂ ω ∧
                (∀ i, KaehlerDifferential.ValuativelyRegular (ω i) ∧
                  KaehlerDifferential.TensorClosed (ω i)) ∧
                CechCube.HasLocalCover ℂ (fun p ↦ (integralClosure (R p) F).toSubring)
                  (fun p j ↦ δ j (c p) / c p) d

/-- The selected list of velocities tests the whole rank. The product
obstruction implies the bound for every fixed-source determinant. -/
theorem FixedHypersurfaceCovers.divisor (h : FixedHypersurfaceCovers) (p : Pair) :
    DivisorLogBound p := by
  classical
  intro τ U _ _ A hf F _ _ φ hC hker hφ B j c hj hc E _ _ _ δ hδ D hD _ S L hfg hd hz ht
  obtain ⟨v, hv⟩ :=
    exists_log_cover_test ℂ ColumnPlace.R (ColumnPlace.constants hC) c δ
  obtain ⟨d, ω, hi, hω, hl⟩ :=
    h _ A.det hf F φ hC hker hφ _ ColumnPlace.R
      (fun p ↦ ⟨p.P, p.prime, p.height, p.mem, p.local_eq⟩) _ _ c hj hc
      D hD hfg hd ht _ (fun j ↦ δ (v j)) (fun j ↦ hz (v j)) (fun j ↦ (hδ (v j)).2)
  exact ⟨d, ω, hv d hl, hi, hω⟩

/-- In particular the cover estimate suffices on both orientations. -/
theorem FixedHypersurfaceCovers.terminal (h : FixedHypersurfaceCovers) :
    TerminalDivisorBounds := by
  intro Q a b c p _ _ _ _ _
  exact ⟨h.divisor _, h.divisor _⟩

end StretchedLRFiniteness.Skeleton
