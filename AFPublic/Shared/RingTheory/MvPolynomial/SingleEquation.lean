/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.PrincipalEvaluation
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.ByContra
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentCoprime

/-!
# Evaluation kernels with a single equation

A dependent point whose coordinates become independent upon removing one
index has a single irreducible equation. Conversely, an index appearing in
a nonzero defining equation may be removed to obtain independence.
-/

namespace MvPolynomial

private theorem exists_irreducible_equation {k K σ : Type} [Field k] [Field K] [Algebra k K]
    (x : σ → K) (hn : ¬ AlgebraicIndependent k x) :
    ∃ f : MvPolynomial σ k, Irreducible f ∧ aeval x f = 0 := by
  obtain ⟨g, hg, hg₀⟩ : ∃ g : MvPolynomial σ k, aeval x g = 0 ∧ g ≠ 0 := by
    by_contra! h
    exact hn (algebraicIndependent_iff.mpr h)
  revert hg hg₀
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun _ h ↦ (h rfl).elim
  | unit g h => exact fun hz _ ↦ ((h.map (aeval x)).ne_zero hz).elim
  | mul g f hg₀ hf ih =>
    intro hz _
    rw [map_mul, mul_eq_zero] at hz
    exact hz.elim (fun h ↦ ⟨f, hf, h⟩) (fun h ↦ ih h hg₀)

/-- An irreducible equation generates the evaluation kernel of a dependent
point with an independent complement to one coordinate. -/
public theorem exists_single_equation {k K σ : Type} [Field k] [Field K] [Algebra k K]
    (x : σ → K) (hn : ¬ AlgebraicIndependent k x)
    (hi : ∃ i : σ, AlgebraicIndependent k (fun j : {j : σ // j ≠ i} ↦ x j)) :
    ∃ f : MvPolynomial σ k, Irreducible f ∧ ∀ g, aeval x g = 0 ↔ f ∣ g := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨f, hf, hz⟩ := exists_irreducible_equation x hn
  refine ⟨f, hf, fun g ↦
    ⟨dvd_of_aeval_eq_zero_of_independent_complement x i hi hf hz, ?_⟩⟩
  rintro ⟨r, rfl⟩
  rw [map_mul, hz, zero_mul]

/-- A nonzero generator of the evaluation kernel gives dependence, with
independence upon removing an index occurring in the generator. -/
public theorem independent_complement_of_single_equation {k K σ : Type} [Field k] [Field K]
    [Algebra k K] (x : σ → K) {f : MvPolynomial σ k} (hf : f ≠ 0)
    (h : ∀ g, aeval x g = 0 ↔ f ∣ g) : ¬ AlgebraicIndependent k x ∧
      ∃ i : σ, AlgebraicIndependent k (fun j : {j : σ // j ≠ i} ↦ x j) := by
  have hz : aeval x f = 0 := (h f).mpr dvd_rfl
  refine ⟨fun hx ↦ hf (hx.eq_zero_of_aeval_eq_zero f hz), ?_⟩
  classical
  have hvars : f.vars.Nonempty := by
    by_contra hvars
    have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hvars)
    rw [he, aeval_C] at hz
    have hc := (algebraMap k K).injective (hz.trans (map_zero _).symm)
    exact hf (by rw [he, hc, map_zero])
  obtain ⟨i, hi⟩ := hvars
  refine ⟨i, algebraicIndependent_iff.mpr fun q hq ↦ ?_⟩
  by_contra hn
  let d : {j : σ // j ≠ i} → σ := Subtype.val
  have hq' : aeval x (rename d q) = 0 := (aeval_rename d x q).trans hq
  have hn' : rename d q ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).mpr hn
  have hd := vars_subset_of_dvd_nonzero hn' ((h _).mp hq')
  obtain ⟨j, _, hj⟩ := mem_vars_rename d q (hd hi)
  exact j.2 hj

/-- If the evaluation kernel has one irreducible generator, a dependent
subtuple already carries a defining equation for the full evaluation. -/
public theorem equation_on_dependent_subtuple {k K σ τ : Type} [Field k] [Field K]
    [Algebra k K] {x : σ → K} {f : MvPolynomial σ k} (hf : Irreducible f)
    (h : ∀ g, aeval x g = 0 ↔ f ∣ g) (j : τ → σ) (hj : Function.Injective j)
    (hn : ¬ AlgebraicIndependent k (x ∘ j)) :
    ∃ r : MvPolynomial τ k, aeval (x ∘ j) r = 0 ∧
      ∀ g, aeval x g = 0 → rename j r ∣ g := by
  obtain ⟨r, hr, hz⟩ := exists_irreducible_equation (x ∘ j) hn
  have hd : f ∣ rename j r := (h _).mp ((aeval_rename j x r).trans hz)
  have ha := hf.associated_of_dvd (irreducible_rename_of_injective j hj hr) hd
  exact ⟨r, hz, fun g hg ↦ ha.symm.dvd.trans ((h g).mp hg)⟩

/-- Agreement on a dependent subtuple preserves every relation of a point
whose evaluation kernel has one irreducible generator. -/
public theorem aeval_zero_of_agree_dependent_subtuple {k K σ τ : Type} [Field k] [Field K]
    [Algebra k K] {x : σ → K} {f : MvPolynomial σ k} (hf : Irreducible f)
    (h : ∀ g, aeval x g = 0 ↔ f ∣ g) (j : τ → σ) (hj : Function.Injective j)
    (hn : ¬ AlgebraicIndependent k (x ∘ j))
    (y : σ → K) (hy : y ∘ j = x ∘ j) {g : MvPolynomial σ k} (hg : aeval x g = 0) :
    aeval y g = 0 := by
  obtain ⟨r, hr, hd⟩ := equation_on_dependent_subtuple hf h j hj hn
  obtain ⟨q, rfl⟩ := hd g hg
  rw [map_mul, aeval_rename, hy, hr, zero_mul]

end MvPolynomial
