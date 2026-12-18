/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.MvPolynomial.Localization
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentHeight
import AFPublic.Shared.RingTheory.MvPolynomial.PrimeGenericPoint
import AFPublic.Shared.RingTheory.MvPolynomial.SimultaneousTargetEvaluation

/-! # Localizing a polynomial prime at its independent coordinates -/

public section

namespace MvPolynomial

open scoped nonZeroDivisors

private theorem exists_independent_coordinateSet {K E σ : Type} [Field K] [Field E]
    [Algebra K E] [Finite σ] (x : σ → E) :
    ∃ t : Set σ, AlgebraicIndepOn K x t ∧ ∀ j : (tᶜ : Set σ),
      IsAlgebraic (IntermediateField.adjoin K (Set.range fun i : t ↦ x i)) (x j) := by
  let S : Set (Set σ) := {t | AlgebraicIndepOn K x t}
  have hS : S.Nonempty := ⟨∅, algebraicIndependent_empty_type⟩
  obtain ⟨t, ht⟩ := S.toFinite.exists_maximal hS
  refine ⟨t, ht.1, fun j ↦ ?_⟩
  apply IntermediateField.isAlgebraic_adjoin_iff.mpr
  rw [← Set.image_eq_range]
  by_contra hn
  have hj : AlgebraicIndepOn K x (insert (j : σ) t) :=
    (AlgebraicIndepOn.insert_iff (R := K) (x := x) j.property).2 ⟨ht.1, hn⟩
  exact j.property (ht.2 hj (Set.subset_insert _ _) (Set.mem_insert _ _))

attribute [local instance] algebraMvPolynomial in
set_option backward.isDefEq.respectTransparency false in
/-- Localizing the independent coordinates leaves at least three algebraic coordinates
for a prime of height greater than two. -/
theorem exists_localized_prime {K σ : Type} [Field K] [Finite σ]
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] (hp : 2 < P.height) :
    ∃ (L β : Type) (_ : Field L) (_ : Fintype β)
      (φ : MvPolynomial σ K →+* MvPolynomial β L) (Q : Ideal (MvPolynomial β L)),
      Function.Injective φ ∧ Q.IsPrime ∧ Q.comap φ = P ∧ 3 ≤ Fintype.card β ∧
        (∀ i : β, ∃ f : Polynomial L, f ≠ 0 ∧ Polynomial.aeval (X i) f ∈ Q) ∧
        (∀ a : MvPolynomial β L, ∃ r s, s ∉ P ∧ φ r = φ s * a) := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let E := PrimeFunctionField P
  let ρ := primeGenericPointHom P
  let : Algebra K E := (ρ.comp C).toAlgebra
  let x : σ → E := primeGenericPoint P
  have hker : RingHom.ker (aeval (R := K) x).toRingHom = P := by
    ext r
    change (eval₂Hom (ρ.comp C) x r = 0) ↔ r ∈ P
    rw [eval₂_primeGenericPoint]
    exact primeGenericPoint_eq_zero_iff P r
  obtain ⟨t, hi, ha⟩ := exists_independent_coordinateSet (K := K) x
  let ι := ↥t
  let β := ↥(tᶜ : Set σ)
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype β := Fintype.ofFinite β
  let e : β ⊕ ι ≃ σ := (Equiv.sumComm β ι).trans (Equiv.Set.sumCompl t)
  have hcard : Fintype.card σ ≤ Fintype.card ι + Fintype.card β := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Nat.add_comm]
  have hheight := height_le_of_independent (x := x) (d := (Subtype.val : ι → σ)) hi hcard
  rw [hker] at hheight
  have hβ : 3 ≤ Fintype.card β := by exact_mod_cast hp.trans_le hheight
  let y : ι → E := fun i ↦ x i
  let u : β → E := fun i ↦ x i
  let R := MvPolynomial ι K
  let L := FractionRing R
  let F := IntermediateField.adjoin K (Set.range y)
  let g : L ≃ₐ[K] F := hi.aevalEquivField
  let : Algebra L E := (F.val.toRingHom.comp g.toRingHom).toAlgebra
  have hL : (algebraMap L E).comp (algebraMap R L) = eval₂Hom (algebraMap K E) y :=
    RingHom.ext fun r ↦ hi.aevalEquivField_algebraMap_apply_coe r
  let T := MvPolynomial β R
  let S := MvPolynomial β L
  let η : MvPolynomial σ K ≃+* T :=
    ((renameEquiv K e.symm).trans (sumAlgEquiv K β ι)).toRingEquiv
  let φ : MvPolynomial σ K →+* S := (map (algebraMap R L)).comp η.toRingHom
  let ψ : S →ₐ[L] E := aeval u
  have hcoords : Sum.elim u y ∘ e.symm = x := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    cases i <;> rfl
  have hψ (r : MvPolynomial σ K) : ψ (φ r) = ρ r := by
    change eval₂Hom (algebraMap L E) u
      (map (algebraMap R L) (sumAlgEquiv K β ι (rename e.symm r))) = _
    rw [eval₂Hom_map_hom, hL, ← eval₂_flatten, AlgEquiv.symm_apply_apply]
    change aeval (Sum.elim u y) (rename e.symm r) = ρ r
    rw [aeval_rename, hcoords]
    exact eval₂_primeGenericPoint P r
  let Q : Ideal S := RingHom.ker ψ.toRingHom
  have hQ : Q.comap φ = P := by
    ext r
    change ψ (φ r) = 0 ↔ r ∈ P
    rw [hψ]
    exact primeGenericPoint_eq_zero_iff P r
  have hφ : Function.Injective φ :=
    (map_injective _ (IsFractionRing.injective R L)).comp η.injective
  refine ⟨L, β, inferInstance, inferInstance, φ, Q, hφ, RingHom.ker_isPrime _, hQ, hβ, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf, hfi⟩ := ha i
    refine ⟨f.map g.symm.toRingHom,
      (Polynomial.map_ne_zero_iff g.symm.injective).mpr hf, ?_⟩
    have hg : (algebraMap L E).comp g.symm.toRingHom = algebraMap F E := RingHom.ext fun a ↦ by
      change ((g (g.symm a) : F) : E) = (a : E)
      rw [g.apply_symm_apply]
    change ψ (Polynomial.aeval (X i) (f.map g.symm.toRingHom)) = 0
    rw [← Polynomial.aeval_algHom_apply ψ, show ψ (X i) = u i from aeval_X u i,
      Polynomial.aeval_def, Polynomial.eval₂_map, hg, ← Polynomial.aeval_def]
    exact hfi
  · intro a
    let M := (R⁰).map (C (σ := β))
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (S := S) M a
    have he (v : T) : φ (η.symm v) = algebraMap T S v := by
      change map (algebraMap R L) (η (η.symm v)) = _
      rw [η.apply_symm_apply, algebraMap_def]
    refine ⟨η.symm r, η.symm (s : T), ?_, ?_⟩
    · have hunit := IsLocalization.map_units (S := S) s
      rw [← he] at hunit
      intro hs
      exact (hunit.map ψ.toRingHom).ne_zero
        ((hψ _).trans ((primeGenericPoint_eq_zero_iff P _).mpr hs))
    · rw [he, he, mul_comm, hrs]

end MvPolynomial
