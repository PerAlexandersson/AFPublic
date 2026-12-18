/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.FlatRelPrime
import Mathlib.Tactic

/-! # Testing generic polynomial residues over the complex numbers -/

public section

namespace MvPolynomial

open Cardinal

/-- The rational function field in finitely many variables over ℂ
embeds into ℂ as a field of characteristic zero. -/
theorem nonempty_fractionRing_to_complex (σ : Type) [Finite σ] :
    Nonempty (FractionRing (MvPolynomial σ ℂ) →+* ℂ) := by
  let K := FractionRing (MvPolynomial σ ℂ)
  let L := AlgebraicClosure K
  have hc : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hk : #K = #ℂ := by
    unfold K
    rw [Cardinal.mk_fractionRing]
    refine le_antisymm (cardinalMk_le_max.trans ?_) (mk_le_of_injective (C_injective σ ℂ))
    exact sup_le (sup_le le_rfl ((lt_aleph0_of_finite σ).trans hc).le) hc.le
  let e : L ≃ {x : L // IsAlgebraic K x} :=
    (Equiv.subtypeUnivEquiv (fun x : L => Algebra.IsAlgebraic.isAlgebraic (R := K) x)).symm
  have hl : #L = #ℂ := (mk_congr e).trans ((Algebraic.cardinalMk_of_infinite K L).trans hk)
  obtain ⟨φ⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hc (Cardinal.eq.mp hl.symm)
  exact ⟨φ.symm.toRingHom.comp (algebraMap K L)⟩

attribute [local instance] algebraMvPolynomial

variable {k K σ : Type} [Field k] [Field K]

private theorem map_faithfullyFlat (φ : k →+* K) :
    (map (σ := σ) φ).FaithfullyFlat := by
  let _ := φ.toAlgebra
  exact RingHom.FaithfullyFlat.isStableUnderBaseChange k K
    (MvPolynomial σ k) (MvPolynomial σ K) (RingHom.faithfullyFlat_algebraMap_iff.mpr
      inferInstance)

/-- Extension of coefficients preserves and reflects membership in the
ideal of two equations, including for nonalgebraic field extensions. -/
theorem map_mem_pair_iff (φ : k →+* K) (f g h : MvPolynomial σ k) :
    map φ h ∈ Ideal.span {map φ f, map φ g} ↔ h ∈ Ideal.span {f, g} := by
  let _ := φ.toAlgebra
  let _ : Module.FaithfullyFlat (MvPolynomial σ k) (MvPolynomial σ K) :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (map_faithfullyFlat φ)
  have he := (Ideal.span {f, g}).comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial σ K)
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at he
  exact Iff.of_eq (congrArg (fun I : Ideal (MvPolynomial σ k) => h ∈ I) he)

/-- A coprime pair with nonzero first entry stays coprime under field extension. -/
theorem isRelPrime_map_of_field (φ : k →+* K) {f g : MvPolynomial σ k}
    (hf : f ≠ 0) (hfg : IsRelPrime f g) : IsRelPrime (map φ f) (map φ g) := by
  let _ := φ.toAlgebra
  let _ : Module.Flat (MvPolynomial σ k) (MvPolynomial σ K) :=
    RingHom.flat_algebraMap_iff.mp (map_faithfullyFlat φ).flat
  exact hfg.map_of_flat (S := MvPolynomial σ K) hf

end MvPolynomial
