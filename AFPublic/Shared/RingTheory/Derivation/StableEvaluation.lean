/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Adjoin.FG

/-! # Derivations preserving a finitely generated chart and its evaluation -/

public section

namespace Derivation

/-- A derivation compatible with the coefficient derivation preserves a generated algebra
if it kills the chosen generators. -/
theorem stable_algebra {K E : Type} [Field K] [Field E] [Algebra K E]
    (U : Subalgebra K E) (hu : U.FG) :
    ∃ S : Set E, S.Finite ∧ S ⊆ U ∧
      ∀ (k : Type) [Field k] [Algebra k K] (X : Derivation k K K) (Y : Derivation ℤ E E),
        (∀ z, Y (algebraMap K E z) = algebraMap K E (X z)) →
        (∀ z ∈ S, Y z = 0) → ∀ z ∈ U, Y z ∈ U := by
  obtain ⟨S, hS, hU⟩ := Subalgebra.fg_def.mp hu
  have hsub : S ⊆ U := hU ▸ Algebra.subset_adjoin
  refine ⟨S, hS, hsub, ?_⟩
  intro k _ _ X Y he hY z hz
  rw [← hU] at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz => rw [hY z hz]; exact U.zero_mem
  | algebraMap a => rw [he]; exact U.algebraMap_mem (X a)
  | add x y _ _ hx hy => rw [Y.map_add]; exact U.add_mem hx hy
  | mul x y hx hy hx' hy' =>
    simp only [Y.leibniz, smul_eq_mul]
    exact U.add_mem (U.mul_mem (hU ▸ hx) hy') (U.mul_mem (hU ▸ hy) hx')

/-- A derivation compatible with the coefficient derivation commutes with an evaluation
if it kills generators whose values the coefficient derivation kills. -/
theorem commute_of_generators {K D k : Type} [Field K] [Field D] [Field k]
    [Algebra K D] [Algebra k K] (W : Subalgebra K D) (G : Set D) (hW : Algebra.adjoin K G = W)
    (q : W →ₐ[K] K) (X : Derivation k K K) (Z : Derivation ℤ D D)
    (hs : ∀ z, Z (algebraMap K D z) = algebraMap K D (X z)) (hG : ∀ z ∈ G, Z z = 0)
    (hq : ∀ z (hz : z ∈ G), X (q ⟨z, hW ▸ Algebra.subset_adjoin hz⟩) = 0) :
    ∀ u : W, ∃ v : W, (v : D) = Z u ∧ q v = X (q u) := by
  have hstable (u : D) (hu : u ∈ Algebra.adjoin K G) :
      ∃ v : W, (v : D) = Z u ∧ q v = X (q ⟨u, hW ▸ hu⟩) := by
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      exact ⟨0, (hG u hu).symm, by rw [map_zero, hq u hu]⟩
    | algebraMap a =>
      refine ⟨algebraMap K W (X a), (hs a).symm, ?_⟩
      change q (algebraMap K W (X a)) = X (q (algebraMap K W a))
      exact (q.commutes (X a)).trans (congrArg X (q.commutes a)).symm
    | add x y hx hy hx' hy' =>
      obtain ⟨v, hv, heval⟩ := hx'
      obtain ⟨w, hw, hweval⟩ := hy'
      refine ⟨v + w, ?_, ?_⟩
      · change (v : D) + (w : D) = Z (x + y)
        rw [hv, hw, Z.map_add]
      · change q (v + w) = X (q ((⟨x, hW ▸ hx⟩ : W) + ⟨y, hW ▸ hy⟩))
        simp only [map_add, heval, hweval]
    | mul x y hx hy hx' hy' =>
      obtain ⟨v, hv, heval⟩ := hx'
      obtain ⟨w, hw, hweval⟩ := hy'
      let a : W := ⟨x, hW ▸ hx⟩
      let b : W := ⟨y, hW ▸ hy⟩
      refine ⟨a * w + b * v, ?_, ?_⟩
      · change x * (w : D) + y * (v : D) = Z (x * y)
        rw [hv, hw]
        simp only [Z.leibniz, smul_eq_mul]
      · change q (a * w + b * v) = X (q (a * b))
        change q v = X (q a) at heval
        change q w = X (q b) at hweval
        simp only [map_add, map_mul, X.leibniz, smul_eq_mul, heval, hweval]
  exact fun u ↦ hstable u (hW.symm ▸ u.property)

/-- Compatibility of derivations with evaluation can be checked on the coefficients and
the images of finitely many generators. -/
theorem stable_evaluation {K E : Type} [Field K] [Field E] [Algebra K E]
    (U : Subalgebra K E) (hu : U.FG) (p : U →ₐ[K] K) :
    ∃ (S : Set E) (s : Set K), S.Finite ∧ S ⊆ U ∧ s.Finite ∧
      ∀ (k : Type) [Field k] [Algebra k K] (X : Derivation k K K) (Y : Derivation ℤ E E),
        (∀ z, Y (algebraMap K E z) = algebraMap K E (X z)) →
        (∀ z ∈ S, Y z = 0) → (∀ z ∈ s, X z = 0) →
        ∀ u : U, ∃ v : U, (v : E) = Y (u : E) ∧ p v = X (p u) := by
  obtain ⟨S, hS, hU⟩ := Subalgebra.fg_def.mp hu
  let eval (z : S) : K := p ⟨z.val, hU ▸ Algebra.subset_adjoin z.property⟩
  let : Finite S := hS.to_subtype
  refine ⟨S, Set.range eval, hS, hU ▸ Algebra.subset_adjoin, Set.finite_range eval, ?_⟩
  intro k _ _ X Y he hY hX
  exact commute_of_generators U S hU p X Y he hY fun z hz ↦ hX _ ⟨⟨z, hz⟩, rfl⟩

end Derivation
