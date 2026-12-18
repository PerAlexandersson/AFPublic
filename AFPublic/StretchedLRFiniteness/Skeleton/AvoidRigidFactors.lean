/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.CountableAvoidance
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Logic.Encodable.Pi

/-!
# Avoiding source factors with one-dimensional weight space

Gcd one allows us to exclude each fixed irreducible factor. For a weight
space of dimension at most one, all its nonzero members are associated.
Thus there are only countably many factors to exclude.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

private theorem exists_source_zero_with_nonzero_target_section
    (τ : AIdx a b ≃ VIdx a b) (hg : unitGcdOne a b)
    (hspan : semiInvariants ℂ a (eulerWeightRight b) =
      Submodule.span ℂ (Set.range fun B : CoordRep ℂ Q.Vertex b ↦ schofieldPolyLeft τ B))
    (f : MvPolynomial (RepVar a) ℂ) (hf : Irreducible f) :
    ∃ A : CoordRep ℂ Q.Vertex a,
      eval (arrowCoords a a ℂ A) f = 0 ∧ schofieldPolyRight τ A ≠ 0 := by
  have hB : ∃ B : CoordRep ℂ Q.Vertex b, ¬ f ∣ schofieldPolyLeft τ B := by
    obtain ⟨s, hs, hfs⟩ := hg f hf
    by_contra hn
    push Not at hn
    rw [hspan] at hs
    exact hfs (dvd_of_mem_span_of_dvd f _ hn hs)
  obtain ⟨B, hB⟩ := hB
  have hx : ∃ x, eval x f = 0 ∧ eval x (schofieldPolyLeft τ B) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hB (dvd_of_forall_eval_eq_zero hf hn)
  obtain ⟨x, hx, hdet⟩ := hx
  obtain ⟨A, rfl⟩ := (arrowCoords a a ℂ).surjective x
  refine ⟨A, hx, fun hz ↦ hdet ?_⟩
  exact (eval_schofieldPolyLeft τ A B).trans
    ((eval_schofieldPolyRight τ A B).symm.trans (by rw [hz, map_zero]))

/-- A target can satisfy the prescribed generic condition, have algebraically
independent entries over the rationals, and avoid all rigid source factors. -/
theorem exists_avoiding_rigid_factors_independent (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hg : unitGcdOne a b)
    {P : (RepVar b → ℂ) → Prop} (hp : Generically ℂ P) :
    ∃ B : CoordRep ℂ Q.Vertex b, P (arrowCoords b b ℂ B) ∧
      Function.Injective (aeval (R := ℚ) (arrowCoords b b ℂ B)) ∧
      ∀ (f : MvPolynomial (RepVar a) ℂ), Irreducible f → f ∣ schofieldPolyLeft τ B →
        ∀ χ : Q.Vertex → ℤ, f ∈ semiInvariants ℂ a χ →
          2 ≤ Module.finrank ℂ (semiInvariants ℂ a χ) := by
  classical
  have hD := Spanning.determinantalSpanning_charZero_of_acyclic (k := ℂ) a Q.increasing
  have hspan := source_span_of_sincere_acyclic Q.increasing (fun i ↦ (ha i).ne') hD τ
  let I := {χ : Q.Vertex → ℤ // Module.finrank ℂ (semiInvariants ℂ a χ) ≤ 1 ∧
    ∃ f : MvPolynomial (RepVar a) ℂ, Irreducible f ∧ f ∈ semiInvariants ℂ a χ}
  let : Encodable Q.Vertex := Encodable.ofEquiv _ (Fintype.equivFin Q.Vertex)
  let : Countable I := Subtype.countable
  choose f hf hweight using (fun i : I ↦ i.property.2)
  choose A hzero hnonzero using fun i : I ↦
    exists_source_zero_with_nonzero_target_section τ hg hspan (f i) (hf i)
  let : Countable (MvPolynomial (RepVar b) ℚ) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  let J := {p : MvPolynomial (RepVar b) ℚ // p ≠ 0}
  let : Countable J := Subtype.countable
  let F : I ⊕ J → MvPolynomial (RepVar b) ℂ :=
    Sum.elim (fun i ↦ schofieldPolyRight τ (A i))
      (fun q ↦ MvPolynomial.map (algebraMap ℚ ℂ) q.val)
  have hF (i : I ⊕ J) : F i ≠ 0 := by
    rcases i with i | q
    · exact hnonzero i
    · intro hz
      apply q.property
      apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      change MvPolynomial.map (algebraMap ℚ ℂ) q.val = 0 at hz
      simpa only [map_zero] using hz
  obtain ⟨x, hx, havoid⟩ := hp.exists_avoiding_countably_many F hF
  obtain ⟨B, rfl⟩ := (arrowCoords b b ℂ).surjective x
  have hind : Function.Injective (aeval (R := ℚ) (arrowCoords b b ℂ B)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hz
    by_contra hn
    apply havoid (Sum.inr ⟨p, hn⟩)
    change eval (arrowCoords b b ℂ B) (MvPolynomial.map (algebraMap ℚ ℂ) p) = 0
    rwa [eval_map, ← aeval_def]
  refine ⟨B, hx, hind, ?_⟩
  intro g hgi hgd χ hχ
  by_contra hn
  have hdim : Module.finrank ℂ (semiInvariants ℂ a χ) ≤ 1 := by lia
  let i : I := ⟨χ, hdim, ⟨g, hgi, hχ⟩⟩
  let := hD.finiteDimensional χ
  have hassoc : Associated (f i) g := associated_of_mem_finrank_le_one
    (semiInvariants ℂ a χ) hdim (hweight i) hχ (hf i).ne_zero hgi.ne_zero
  have hdiv := map_dvd (eval (arrowCoords a a ℂ (A i))) (hassoc.dvd.trans hgd)
  rw [hzero i, zero_dvd_iff] at hdiv
  exact havoid (Sum.inl i) ((eval_schofieldPolyRight τ (A i) B).trans
    ((eval_schofieldPolyLeft τ (A i) B).symm.trans hdiv))

end StretchedLRFiniteness.Skeleton
