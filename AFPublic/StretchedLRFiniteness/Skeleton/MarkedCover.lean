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
public import AFPublic.Shared.RingTheory.Derivation.MarkedDirections
public import AFPublic.Shared.RingTheory.Kaehler.RegularClosed
import AFPublic.Shared.LinearAlgebra.BoundedBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The product cover in the presence of marked coefficient directions -/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace Derivation ParameterCurve

/-- For `local-theorem-1` we need a cover only if the regular closed forms already
have a finite basis of size smaller than the number of tested velocities. Every
velocity on the column is given by the same family of marked curves. -/
@[expose] def MarkedHypersurfaceCovers : Prop :=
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
            ∀ (n : ℕ) (δ : Fin n → Derivation ℤ F F) (b : Fin n → Derivation ℤ ℂ ℂ),
              (∀ j, ∀ x ∈ L, δ j x = 0) →
              (∀ j x, δ j (algebraMap ℂ F x) = algebraMap ℂ F (b j x)) →
              ∀ (s : Set ℂ) [Fintype s] (Z : s → Derivation ℤ F F),
                AlgebraicIndependent D (Subtype.val : s → ℂ) →
                (∀ i, HasMarkedDirection L i.val w (Z i)) →
                (∀ i, ∀ x ∈ L, Z i x = 0) →
                (∀ i, ∃ d : Derivation ℤ ℂ ℂ, ∀ a,
                  Z i (algebraMap ℂ F a) = algebraMap ℂ F (d a)) →
                (∀ j l, δ j (w l) = ∑ i : s, algebraMap ℂ F (b j i.val) * Z i (w l)) →
                ∀ d : ℕ, d < n →
                  Module.Basis (Fin d) ℂ (KaehlerDifferential.regularClosed ℂ F) →
                  CechCube.HasLocalCover ℂ (fun p ↦ (integralClosure (R p) F).toSubring)
                    (fun p j ↦ δ j (c p) / c p) d

/-- If the forms do not already give the desired rank, a cover on the product
contradicts the independence of the selected logarithmic classes. -/
theorem MarkedHypersurfaceCovers.divisor (h : MarkedHypersurfaceCovers) (p : Pair) :
    DivisorLogBound p := by
  classical
  intro τ U _ _ A hf F _ _ φ hC hker hφ B j c hj hc E _ _ _ δ hδ D hD _ S L hfg hd hz ht
  let κ := (logClass ℂ ColumnPlace.R (ColumnPlace.constants hC) c).comp δ
  let n := Module.finrank ℂ (LinearMap.range κ)
  rcases (KaehlerDifferential.regularClosed ℂ F).independent_or_small_basis n with
    ⟨ω, hi, hω⟩ | ⟨d, hdlt, ⟨basis⟩⟩
  · exact ⟨n, ω, le_rfl, hi, hω⟩
  obtain ⟨v, hv⟩ :=
    exists_log_cover_test ℂ ColumnPlace.R (ColumnPlace.constants hC) c δ
  choose b hb using fun l ↦ (hδ (v l)).2
  have htL : IntermediateField.adjoin ℂ (L : Set F) = ⊤ := by
    apply top_unique
    rw [← ht]
    exact IntermediateField.adjoin.mono _ _ _ (IntermediateField.subset_adjoin D S)
  obtain ⟨s, hs, Z, hi, hm, hz', hb', hw⟩ :=
    marked_directions L hd htL (fun i ↦ B i j) hj
  apply (hdlt.not_ge (hv d ?_)).elim
  exact h _ A.det hf F φ hC hker hφ _ ColumnPlace.R
    (fun p ↦ ⟨p.P, p.prime, p.height, p.mem, p.local_eq⟩) _ _ c hj hc D hD hfg hd ht
    n (fun l ↦ δ (v l)) b (fun l ↦ hz (v l)) hb s Z hi hm hz' hb'
    (fun l ↦ hw _ _ (hz (v l)) (hb l)) d hdlt basis

/-- This covers both orientations of every terminal pair. -/
theorem MarkedHypersurfaceCovers.terminal (h : MarkedHypersurfaceCovers) :
    TerminalDivisorBounds := by
  intro Q a b c p _ _ _ _ _
  exact ⟨h.divisor _, h.divisor _⟩

end StretchedLRFiniteness.Skeleton
