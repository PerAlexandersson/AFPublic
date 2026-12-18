/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.ProductJet
import Mathlib.Tactic

/-!
# Independent linear terms of two systems of tests

For the common base in `local-extension-blocks-and-residues`, we
only need three evaluations of the quadratic term. If it vanishes
on two directions and is nonzero on their sum, some pair of tests has
independent linear terms on the plane.
-/

public section

namespace MvPolynomial

variable {k σ : Type} [Field k] {F G S : Set (MvPolynomial σ k)}
  {p : MvPolynomial σ k}

/-- A nonzero quadratic term in a sum of products detects a summand
where both linear terms and the remaining factor are nonzero. -/
theorem exists_product_nonzero (x y : σ → k)
    (hf : ∀ f ∈ F, eval x f = 0) (hg : ∀ g ∈ G, eval x g = 0)
    (hp : p ∈ Submodule.span k S)
    (hs : ∀ q ∈ S, ∃ f ∈ F, ∃ g ∈ G, ∃ r, q = f * g * r)
    (hy : (lineAt x y p).coeff 2 ≠ 0) :
    ∃ f ∈ F, ∃ g ∈ G, ∃ r, f * g * r ∈ S ∧
      (lineAt x y f).coeff 1 * (lineAt x y g).coeff 1 ≠ 0 ∧ eval x r ≠ 0 := by
  by_contra hn
  apply hy
  clear hy
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨f, hF, g, hG, r, rfl⟩ := hs q hq
    rw [(lineAt_product_jet x y f g r (hf f hF) (hg g hG)).2.2]
    by_contra h
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h
    exact hn ⟨f, hF, g, hG, r, hq, ha, hb⟩
  | zero => simp
  | add q r _ _ hq hr => rw [map_add, Polynomial.coeff_add, hq, hr, add_zero]
  | smul a q _ hq => rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hq, mul_zero]

private theorem product_relation (x y z : σ → k)
    (hf : ∀ f ∈ F, eval x f = 0) (hg : ∀ g ∈ G, eval x g = 0)
    (hp : p ∈ Submodule.span k S)
    (hs : ∀ q ∈ S, ∃ f ∈ F, ∃ g ∈ G, ∃ r, q = f * g * r)
    (hc : ∀ f ∈ F, ∀ g ∈ G,
      (lineAt x y f).coeff 1 * (lineAt x z g).coeff 1 =
      (lineAt x z f).coeff 1 * (lineAt x y g).coeff 1)
    {a b : MvPolynomial σ k} (ha : a ∈ F) (hb : b ∈ G) :
    (lineAt x y p).coeff 2 * ((lineAt x z a).coeff 1 * (lineAt x z b).coeff 1) =
    (lineAt x z p).coeff 2 * ((lineAt x y a).coeff 1 * (lineAt x y b).coeff 1) := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨f, hF, g, hG, r, rfl⟩ := hs q hq
    rw [(lineAt_product_jet x y f g r (hf f hF) (hg g hG)).2.2,
      (lineAt_product_jet x z f g r (hf f hF) (hg g hG)).2.2]
    have hu := congrArg (· * (lineAt x z a).coeff 1 * (lineAt x y g).coeff 1 * eval x r)
      (hc f hF b hb)
    have hv := congrArg (· * (lineAt x z f).coeff 1 * (lineAt x y b).coeff 1 * eval x r)
      (hc a ha g hG)
    linear_combination hu - hv
  | zero => simp
  | add q r _ _ hq hr => simp only [map_add, Polynomial.coeff_add, add_mul, hq, hr]
  | smul c q _ hq =>
    simp only [map_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, mul_assoc, hq]

/-- A split quadratic with distinct factors on a plane forces
independent first variations in two based systems. -/
theorem exists_independent_product [Finite σ] (x y z : σ → k)
    (hf : ∀ f ∈ F, eval x f = 0) (hg : ∀ g ∈ G, eval x g = 0)
    (hp : p ∈ Submodule.span k S)
    (hs : ∀ q ∈ S, ∃ f ∈ F, ∃ g ∈ G, ∃ r, q = f * g * r)
    (hy : (lineAt x y p).coeff 2 = 0) (hz : (lineAt x z p).coeff 2 = 0)
    (hu : (lineAt x (y + z) p).coeff 2 ≠ 0) :
    ∃ f ∈ F, ∃ g ∈ G, (lineAt x y f).coeff 1 * (lineAt x z g).coeff 1 ≠
      (lineAt x z f).coeff 1 * (lineAt x y g).coeff 1 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, _, _, hab, _⟩ := exists_product_nonzero x (y + z) hf hg hp hs hu
  have h₁ := product_relation x y (y + z) hf hg hp hs (by
    intro f hF g hG
    rw [coeff_one_lineAt_add, coeff_one_lineAt_add, mul_add, add_mul, h f hF g hG]) ha hb
  have h₂ := product_relation x z (y + z) hf hg hp hs (by
    intro f hF g hG
    rw [coeff_one_lineAt_add, coeff_one_lineAt_add, mul_add, add_mul, h f hF g hG]) ha hb
  rw [hy, zero_mul] at h₁
  rw [hz, zero_mul] at h₂
  have hv := (mul_eq_zero.mp h₁.symm).resolve_left hu
  have hw := (mul_eq_zero.mp h₂.symm).resolve_left hu
  have he := h a ha b hb
  rw [coeff_one_lineAt_add, coeff_one_lineAt_add] at hab
  apply hab
  rcases mul_eq_zero.mp hv with h' | h' <;> rcases mul_eq_zero.mp hw with h'' | h''
  · rw [h', h'', zero_add, zero_mul]
  · rw [h', h'', zero_mul] at he
    rw [h', h'', zero_add, add_zero, ← he]
  · rw [h', h'', zero_mul] at he
    rw [h', h'', add_zero, zero_add, he]
  · rw [h', h'', zero_add, mul_zero]

end MvPolynomial
