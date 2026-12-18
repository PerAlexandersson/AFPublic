/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.CechCubeProjection
import AFPublic.Shared.LinearAlgebra.CechPlaceComparison
import Mathlib.Tactic

/-! # A bound for the number of independent classes from local corrections -/

public section

namespace CechCube

variable {n d : ℕ} (k : Type) {P F : Type} [Field k] [Field F] [Algebra k F]

/-- At each branch the chart representatives agree with the given entries
up to a regular function. On the product of `n` copies, one of `d+1` fixed
vectors corrects the sums locally at every point. -/
@[expose] def HasLocalCover (S : P → Subring F) (u : P → Fin n → F) (d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (A : I → Subalgebra k F) (h : I → Fin n → F),
    (∀ p, ∀ m : Ideal (S p), m.IsMaximal → ∃ i : I,
      (∀ z ∈ A i, ∃ b : S p, b ∉ m ∧ (b : F) * z ∈ S p) ∧
        ∀ j, ∃ b : S p, b ∉ m ∧ (b : F) * (u p j - h i j) ∈ S p) ∧
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (e : Fin n → F →ₐ[k] K)
      (_ : Function.Injective (tensorMap e)) (t : Fin (d + 1) → Fin n → K),
      ∀ y : Fin n → I, ∀ m : Ideal (productChart e (A ∘ y)), m.IsMaximal →
        ∃ a : Fin (d + 1), ∀ j, ∃ b : productChart e (A ∘ y), b ∉ m ∧
          (b : K) * (t a j - ∑ i, e i (h (y i) j)) ∈ productChart e (A ∘ y)

/-- A family with a local cover using `d+1` choices has at most `d`
independent members modulo common and branch-regular adjustments. -/
theorem HasLocalCover.bound [CharZero k] {S : P → Subring F} {u : P → Fin n → F}
    (hc : HasLocalCover k S u d) (hs : ∀ p c, algebraMap k F c ∈ S p)
    (hi : ∀ c : Fin n → k, (∃ t : F, ∀ p, (∑ j, c j • u p j) - t ∈ S p) → c = 0) :
    n ≤ d := by
  classical
  by_contra! hlt
  obtain ⟨I, _, _, A, h, ha, K, _, _, e, he, t, ht⟩ := hc
  have hh (c : Fin n → k) (hreg : ∃ t : F, ∀ i, (∑ j, c j • h i j) - t ∈ A i) : c = 0 := by
    obtain ⟨v, hv⟩ := hreg
    exact hi c ⟨v, fun p ↦ place_correction A h (S p) (hs p) (u p) (ha p) c v hv⟩
  let f : Fin (d + 1) → Fin n := Fin.castLE hlt
  have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)
  apply no_local_cover e he A h hh (Function.extend f t 0)
  intro y m hm
  obtain ⟨a, h⟩ := ht y m hm
  exact ⟨f a, by rw [hf.extend_apply]; exact h⟩

end CechCube
