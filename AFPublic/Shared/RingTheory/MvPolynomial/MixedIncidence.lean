/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.MovingIncidence
import all AFPublic.Shared.RingTheory.MvPolynomial.MovingIncidence
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentReduced
import AFPublic.Shared.RingTheory.MvPolynomial.ComplexEmbedding
import AFPublic.Shared.FieldTheory.Galois.SquarefreePolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! # Reduced moving incidence from simple mixed factors -/

public section

noncomputable section

namespace MvPolynomial

variable {σ τ k : Type} [Field k]

private theorem split_pure_source {L : Type} [Field L]
    [Algebra (FractionRing (MvPolynomial τ k)) L]
    [IsGalois (FractionRing (MvPolynomial τ k)) L]
    (P : MvPolynomial (σ ⊕ τ) k) (hn : P ≠ 0)
    (hs : ∀ q, Irreducible q → ¬ IsUnit (genericRight q) →
      ¬ IsUnit (genericRight (rename Sum.swap q)) → ¬ q * q ∣ P) :
    ∃ (d : MvPolynomial σ k) (Q : MvPolynomial (σ ⊕ τ) k), P = rename Sum.inl d * Q ∧
      Squarefree (map (algebraMap (FractionRing (MvPolynomial τ k)) L) (genericRight Q)) := by
  let φ := algebraMap (FractionRing (MvPolynomial τ k)) L
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit P hu =>
    exact ⟨1, P, by rw [map_one, one_mul], ((hu.map genericRight).map (map φ)).squarefree⟩
  | mul P q hp hq ih =>
    obtain ⟨d, Q, he, hQ⟩ := ih hp (fun f hf hl hr h =>
      hs f hf hl hr (h.trans (dvd_mul_left P q)))
    by_cases hsrc : IsUnit (genericRight (rename Sum.swap q))
    · obtain ⟨c, hc⟩ := exists_rename_inr_of_isUnit_genericRight hsrc
      have hqc : q = rename Sum.inl c := by
        have hh := congrArg (rename (R := k) Sum.swap) hc
        rwa [rename_rename, rename_rename, show (Sum.swap ∘ Sum.swap : σ ⊕ τ → σ ⊕ τ) = id by
          ext (_ | _) <;> rfl, rename_id] at hh
      exact ⟨c * d, Q, by rw [he, hqc, map_mul, mul_assoc], hQ⟩
    refine ⟨d, q * Q, by rw [he, mul_left_comm], ?_⟩
    rw [map_mul, map_mul, squarefree_mul_iff]
    by_cases hu : IsUnit (genericRight q)
    · exact ⟨(hu.map (map φ)).isRelPrime_left, (hu.map (map φ)).squarefree, hQ⟩
    have hi := irreducible_genericRight hq hu
    exact ⟨isRelPrime_map_of_field φ hi.ne_zero (isRelPrime_genericRight
      (hq.isRelPrime_iff_not_dvd.mpr fun hd ↦ hs q hq hu hsrc
        (mul_dvd_mul_left q (hd.trans (he.symm ▸ dvd_mul_left Q _))))),
      squarefree_map_of_irreducible_of_isGalois hi, hQ⟩

private theorem isUnit_genericOuter_map_C {d : MvPolynomial σ k} (hd : d ≠ 0) :
    IsUnit (genericOuter (map (C (σ := τ)) d)) := by
  let e := sumAlgEquiv k σ τ
  have he : e (rename Sum.inl d) = map C d :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl k σ τ) d
  rw [← he]
  change IsUnit (genericRight (rename Sum.swap (e.symm (e (rename Sum.inl d)))))
  rw [e.symm_apply_apply, rename_rename]
  change IsUnit (genericRight (rename Sum.inr d : MvPolynomial (τ ⊕ σ) k))
  rw [genericRight_rename_inr]
  exact ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd).isUnit.map C

/-- A common factor supported on the source disappears on passing to
the field of two generic sources. -/
theorem genericIncidence_map_C_mul (f : MvPolynomial σ (MvPolynomial τ k))
    {d : MvPolynomial σ k} (hd : d ≠ 0) :
    genericIncidence (map C d * f) = genericIncidence f := by
  let c : MvPolynomial σ (MvPolynomial τ k) := map C d
  let r : MvPolynomial (σ ⊕ σ) (MvPolynomial τ k) := rename Sum.inl c * rename Sum.inr c
  have hr : IsUnit (genericOuter r) := by
    unfold r c
    rw [map_mul, ← map_rename, ← map_rename]
    refine IsUnit.mul (isUnit_genericOuter_map_C ?_) (isUnit_genericOuter_map_C ?_)
    · simpa only [map_zero] using
        (rename_injective (Sum.inl (β := σ)) Sum.inl_injective).ne hd
    · simpa only [map_zero] using
        (rename_injective (Sum.inr (α := σ)) Sum.inr_injective).ne hd
  let φ := algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))
  unfold genericIncidence movingIncidence
  apply le_antisymm
  · refine Ideal.map_mono (Ideal.comap_mono ?_)
    simp only [incidenceIdeal, map_mul]
    apply Ideal.span_le.mpr
    rintro _ (rfl | h)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [Set.mem_singleton_iff] at h
      subst_vars
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  rw [Ideal.mem_comap]
  apply (Ideal.unit_mul_mem_iff_mem _ hr).mp
  rw [← map_mul]
  apply Ideal.mem_map_of_mem
  change map φ x ∈ incidenceIdeal (map φ f) (map φ f) at hx
  change map φ (r * x) ∈ incidenceIdeal (map φ (c * f)) (map φ (c * f))
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hx
  unfold incidenceIdeal r
  simp only [map_mul, map_rename, ← huv]
  exact Ideal.mem_span_pair.mpr
    ⟨u * rename Sum.inr (map φ c), v * rename Sum.inl (map φ c), by ring⟩

/-- Simple mixed factors suffice for radicality after both generic
specializations, even if the pure factors have arbitrary multiplicity. -/
theorem genericIncidence_isRadical_of_mixed [Finite σ] [CharZero k]
    (P : MvPolynomial (σ ⊕ τ) k) (hn : P ≠ 0)
    (hs : ∀ q, Irreducible q → ¬ IsUnit (genericRight q) →
      ¬ IsUnit (genericRight (rename Sum.swap q)) → ¬ q * q ∣ P) :
    (genericIncidence (sumAlgEquiv k σ τ P)).IsRadical := by
  let K := FractionRing (MvPolynomial τ k)
  let L := AlgebraicClosure K
  obtain ⟨d, Q, he, hQ⟩ := split_pure_source (L := L) P hn hs
  have hd : d ≠ 0 := fun hz ↦ hn (by rw [he, hz, map_zero, zero_mul])
  have heq : sumAlgEquiv k σ τ (rename Sum.inl d) = map C d :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl k σ τ) d
  rw [he, map_mul, heq, genericIncidence_map_C_mul _ hd]
  apply genericIncidence_isRadical
  let F := genericRight Q
  let ψ := algebraMap K L
  have hc : (incidenceIdeal (map ψ F) (map ψ F)).comap (map ψ) = incidenceIdeal F F := by
    ext x
    rw [Ideal.mem_comap]
    simp only [incidenceIdeal, ← map_rename]
    exact map_mem_pair_iff_of_field _ _ _
  have hr : (incidenceIdeal F F).IsRadical := by
    rw [← hc]
    exact (independent_squarefree_isRadical _ _ hQ hQ).comap _
  exact hr.comap (map (algebraMap (MvPolynomial τ k) K))

end MvPolynomial
