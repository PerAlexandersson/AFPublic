/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.ReducibleAssembly
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.ProductDimension
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Bounding the source determinant components -/

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

private theorem exists_irreducible_product {R : Type*} [CommMonoidWithZero R] [WfDvdMonoid R]
    (s : R) (hs : s ≠ 0) :
    ∃ (r : ℕ) (f : Fin r → R), (∀ i, Irreducible (f i)) ∧ Associated s (∏ i, f i) := by
  classical
  induction s using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs rfl).elim
  | unit u hu =>
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    simpa only [Fin.prod_univ_zero] using associated_one_iff_isUnit.mpr hu
  | mul s p hs0 hp ih =>
    obtain ⟨r, f, hf, hprod⟩ := ih hs0
    refine ⟨r + 1, Fin.cons p f, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.cons_zero] using hp
      · simpa only [Fin.cons_succ] using hf j
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      simpa only [Fin.cons_succ] using hprod.mul_left p

private theorem length_le_finrank_product {σ : Type*} {r : ℕ}
    (V : Fin r → Submodule ℂ (MvPolynomial σ ℂ))
    (hV : ∀ i, 2 ≤ Module.finrank ℂ (V i)) :
    r + 1 ≤ Module.finrank ℂ ↥(∏ i, V i) := by
  classical
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero, Submodule.one_eq_span]
    simp [finrank_span_singleton (one_ne_zero : (1 : MvPolynomial σ ℂ) ≠ 0)]
  | succ r ih =>
    let tail := ∏ i : Fin r, V i.succ
    have htail : r + 1 ≤ Module.finrank ℂ tail := ih (fun i ↦ V i.succ) (fun i ↦ hV i.succ)
    have hhead := hV 0
    let : FiniteDimensional ℂ tail := Module.finite_of_finrank_pos (by lia)
    let : FiniteDimensional ℂ (V 0) := Module.finite_of_finrank_pos (by lia)
    have htail₀ : tail ≠ ⊥ := by
      intro h
      have := Submodule.finrank_eq_zero.mpr h
      lia
    have hhead₀ : V 0 ≠ ⊥ := by
      intro h
      have := Submodule.finrank_eq_zero.mpr h
      lia
    have hadd := finrank_add_finrank_le_finrank_mul_add_one (V 0) tail hhead₀ htail₀
    rw [Fin.prod_univ_succ]
    change r.succ + 1 ≤ Module.finrank ℂ ↥(V 0 * tail)
    lia

/-- A source determinant with no factors in one-dimensional character spaces has
at most `circ ℂ a b - 1` factors, counted with multiplicity. -/
public theorem exists_few_source_components {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}
    (τ : AIdx a b ≃ VIdx a b) (ha : Sincere a) (B : CoordRep ℂ Q.Vertex b)
    (hn : schofieldPolyLeft τ B ≠ 0)
    (hfree : ∀ (f : MvPolynomial (RepVar a) ℂ), Irreducible f → f ∣ schofieldPolyLeft τ B →
      ∀ χ : Q.Vertex → ℤ, f ∈ semiInvariants ℂ a χ →
        2 ≤ Module.finrank ℂ (semiInvariants ℂ a χ)) :
    ∃ (r : ℕ) (f : Fin r → MvPolynomial (RepVar a) ℂ),
      r + 1 ≤ circ ℂ a b ∧ (∀ i, Irreducible (f i)) ∧
        ∀ U : CoordRep ℂ Q.Vertex a, schofieldDet τ U B = 0 ↔
          ∃ i, MvPolynomial.eval (arrowCoords a a ℂ U) (f i) = 0 := by
  classical
  let P := schofieldPolyLeft τ B
  obtain ⟨r, f, hf, hprod⟩ := exists_irreducible_product P hn
  have hs : P ∈ semiInvariants ℂ a (eulerWeightRight b) :=
    schofieldPolyLeft_mem_semiInvariants τ B
  have hdvd (i : Fin r) : f i ∣ P :=
    (Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans hprod.symm.dvd
  have hweights (i : Fin r) : ∃ χ, f i ∈ semiInvariants ℂ a χ :=
    exists_weight_of_irreducible_dvd hs hn (hf i) (hdvd i)
  choose χ hχ using hweights
  have hsum := sum_weights_eq_of_associated_prod ha hs hn f χ hχ hprod
  have hdim := length_le_finrank_product (fun i ↦ semiInvariants ℂ a (χ i))
    (fun i ↦ hfree (f i) (hf i) (hdvd i) (χ i) (hχ i))
  have hle := prod_semiInvariants_le (K := ℂ) (α := a) χ
  rw [hsum] at hle
  have hDS := Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input (k := ℂ)
    Spanning.algebraicallyClosedSincereSpanningInput a Q.increasing
  let := hDS.finiteDimensional (eulerWeightRight b)
  refine ⟨r, f, hdim.trans (Submodule.finrank_mono hle), hf, fun U ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated hprod
  rw [← eval_schofieldPolyLeft τ U B]
  change eval (arrowCoords a a ℂ U) P = 0 ↔ _
  rw [hc, map_mul, MvPolynomial.eval_C, map_prod, mul_eq_zero, or_iff_right (Units.ne_zero c),
    Finset.prod_eq_zero_iff]
  simp

end StretchedLRFiniteness.Skeleton
