/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.SplitVelocities
import AFPublic.Shared.RingTheory.Derivation.StableEvaluation
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.Tactic.Choose
import TauCeti.RingTheory.Derivation.Algebraic

/-! # Velocities commuting with evaluation at moving points

The value of a generator at a point is integral over the value of the parameter.
A derivation of the constants killing that value therefore kills the values of all
generators, so the lifted velocity commutes with evaluation at the point. -/

public section

namespace Derivation.LineFrame

open Polynomial

/-- A monic polynomial with coefficients in `k[x]` has only roots killed by a
derivation killing `x`. -/
private theorem vanish_of_root {K k : Type} [Field K] [Field k] [CharZero k] [Algebra k K]
    (X : Derivation k K K) (x : K) (hx : X x = 0) (r : K[X]) (hr : r.Monic)
    (hc : ∀ n, r.coeff n ∈ Algebra.adjoin k {x}) {y : K} (hy : r.eval y = 0) : X y = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let B := Algebra.adjoin k {x}
  have hl : r ∈ Polynomial.lifts (algebraMap B K) :=
    (Polynomial.lifts_iff_coeff_lifts r).mpr fun n ↦ ⟨⟨r.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hr
  have hint : IsIntegral B y := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hy]⟩
  refine X.apply_eq_zero_of_isAlgebraic (B := B) (fun b hb ↦ ?_) hint.isAlgebraic
  refine Derivation.eqOn_adjoin (D1 := X) (D2 := 0) (s := {x}) (fun z hz ↦ ?_) hb
  rw [Set.mem_singleton_iff] at hz
  subst hz
  exact hx

/-- The integral equation of a chart element over the parameter, with its coefficients. -/
private theorem poly_data {K E : Type} [Field K] [Field E] [Algebra K E] (U : Subalgebra K E)
    {t : E} (ht : t ∈ U) (hint : ∀ z ∈ U, IsIntegral (Algebra.adjoin K {t}) z) {a : E}
    (ha : a ∈ U) :
    ∃ (p : K[X][X]) (s : Set K), s.Finite ∧
      (∀ n i, (p.coeff n).coeff i ≠ 0 → (p.coeff n).coeff i ∈ s) ∧
      (p.map (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom).Monic ∧
      (p.map (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom).eval ⟨a, ha⟩ = 0 := by
  let P := Algebra.adjoin K {t}
  have hPU : P ≤ U := Algebra.adjoin_le (by simpa using ht)
  let θ : K[X] →+* P := (aeval (R := K) (⟨t, Algebra.self_mem_adjoin_singleton K t⟩ : P)).toRingHom
  have hθE (g : K[X]) : ((θ g : P) : E) = aeval t g :=
    (aeval_algHom_apply P.val (⟨t, Algebra.self_mem_adjoin_singleton K t⟩ : P) g).symm
  have hφE (g : K[X]) : (((aeval (R := K) (⟨t, ht⟩ : U)).toRingHom g : U) : E) = aeval t g :=
    (aeval_algHom_apply U.val (⟨t, ht⟩ : U) g).symm
  have hθ : Function.Surjective θ := by
    intro c
    obtain ⟨g, hg⟩ := Algebra.adjoin_mem_exists_aeval K t c.2
    exact ⟨g, Subtype.ext ((hθE g).trans hg)⟩
  obtain ⟨p, hp, hz⟩ := hint a ha
  obtain ⟨p', rfl⟩ := Polynomial.map_surjective θ hθ p
  let ι : P →+* U := (Subalgebra.inclusion hPU).toRingHom
  have h1 : (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom = ι.comp θ :=
    RingHom.ext fun g ↦ Subtype.ext ((hφE g).trans (hθE g).symm)
  have h2 : U.val.toRingHom.comp (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom =
      (algebraMap P E).comp θ :=
    RingHom.ext fun g ↦ (hφE g).trans (hθE g).symm
  refine ⟨p', ⋃ n ∈ p'.support, (fun i ↦ (p'.coeff n).coeff i) '' ((p'.coeff n).support : Set ℕ),
    p'.support.finite_toSet.biUnion fun n _ ↦ (p'.coeff n).support.finite_toSet.image _,
    fun n i h ↦ ?_, ?_, ?_⟩
  · exact Set.mem_biUnion (x := n) (Polynomial.mem_support_iff.mpr fun h0 ↦ h (by rw [h0]; rfl))
      ⟨i, Polynomial.mem_support_iff.mpr h, rfl⟩
  · rw [h1, ← Polynomial.map_map]
    exact hp.map _
  · apply Subtype.val_injective
    change U.val.toRingHom _ = 0
    rw [← Polynomial.eval_map_apply, Polynomial.map_map, h2, ← Polynomial.map_map,
      Polynomial.eval_map]
    exact hz

/-- A generator takes a value killed by every derivation killing the parameter value. -/
private theorem vanish_at_generator {K E D k : Type} [Field K] [Field E] [Field D] [Field k]
    [CharZero k] [Algebra K E] [Algebra K D] [Algebra k K] (U : Subalgebra K E) (η : E →ₐ[K] D)
    (q : U.map η →ₐ[K] K) (X : Derivation k K K) {t a : E} (ht : t ∈ U) (ha : a ∈ U)
    (p : K[X][X]) (hm : (p.map (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom).Monic)
    (he : (p.map (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom).eval ⟨a, ha⟩ = 0)
    (hr : ∀ n i, (p.coeff n).coeff i ∈ Set.range (algebraMap k K))
    (hq : X (q ⟨η t, t, ht, rfl⟩) = 0) : X (q ⟨η a, a, ha, rfl⟩) = 0 := by
  let Ψ : U →ₐ[K] K := q.comp (η.subalgebraMap U)
  let x : K := q ⟨η t, t, ht, rfl⟩
  have hcomp : Ψ.toRingHom.comp (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom =
      (aeval (R := K) x).toRingHom := by
    exact congrArg AlgHom.toRingHom (Polynomial.aeval_algHom Ψ _).symm
  refine vanish_of_root X x hq (p.map (aeval (R := K) x).toRingHom) ?_ ?_
    (y := q ⟨η a, a, ha, rfl⟩) ?_
  · rw [← hcomp, ← Polynomial.map_map]
    exact hm.map _
  · intro n
    rw [Polynomial.coeff_map]
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts _).mp
      ((Polynomial.lifts_iff_coeff_lifts (p.coeff n)).mpr (hr n))
    rw [← hg]
    change aeval x (Polynomial.map (algebraMap k K) g) ∈ _
    rw [Polynomial.aeval_map_algebraMap, Algebra.adjoin_singleton_eq_range_aeval k x]
    exact ⟨g, rfl⟩
  · rw [← hcomp, ← Polynomial.map_map]
    have := Polynomial.eval_map_apply (p := p.map (aeval (R := K) (⟨t, ht⟩ : U)).toRingHom)
      (f := Ψ.toRingHom) (⟨a, ha⟩ : U)
    rw [he] at this
    exact this.trans (map_zero _)

/-- Kill the coefficients of the integral equations of the generators. Any extension
of the resulting velocity then commutes with evaluation at every point whose
parameter value is killed. -/
theorem moving_velocity {K E D : Type} [Field K] [Field E] [Field D]
    [Algebra K E] [Algebra K D] (U V : Subalgebra K E) (hU : U.FG) (hV : V.FG)
    (p : U →ₐ[K] K) (t : E) (ht : t ∈ U)
    (hint : ∀ z ∈ U, IsIntegral (Algebra.adjoin K {t}) z) (S : Set E) (hs : S.Finite)
    (η : E →ₐ[K] D) :
    ∃ s : Set K, s.Finite ∧ ∀ (k : Type) [Field k] [CharZero k] [Algebra k K],
      s ⊆ Set.range (algebraMap k K) → ∀ X : Derivation k K K,
        ∃ Y : Derivation ℤ E E, CurveVelocity U V p t X Y ∧ (∀ z ∈ S, Y z = 0) ∧
          ∀ Z : Derivation ℤ D D, (∀ a, Z (η a) = η (Y a)) →
            ∀ q : U.map η →ₐ[K] K, X (q ⟨η t, t, ht, rfl⟩) = 0 →
              ∀ u : U.map η, ∃ w : U.map η, (w : D) = Z u ∧ q w = X (q u) := by
  obtain ⟨A, hA, hAU⟩ := Subalgebra.fg_def.mp hU
  have hAsub : A ⊆ U := hAU ▸ Algebra.subset_adjoin
  choose! P c hc hcr hm he using fun (a : E) (ha : a ∈ U) ↦ poly_data U ht hint ha
  obtain ⟨s₂, hs₂, hl⟩ := curve_velocity U V hU hV p t (S ∪ A) (hs.union hA)
  refine ⟨(⋃ a ∈ A, c a) ∪ s₂, (hA.biUnion fun a ha ↦ hc a (hAsub ha)).union hs₂, ?_⟩
  intro k _ _ _ hk X
  obtain ⟨Y, hY, hYS⟩ := hl k (fun _ h ↦ hk (.inr h)) X
  refine ⟨Y, hY, fun z h ↦ hYS z (.inl h), fun Z hZ q hq0 ↦ ?_⟩
  have hW : Algebra.adjoin K (η '' A) = U.map η := by rw [← hAU, AlgHom.map_adjoin]
  refine Derivation.commute_of_generators (U.map η) (η '' A) hW q X Z (fun z ↦ ?_) ?_ ?_
  · rw [← η.commutes, hZ, hY.scalars, η.commutes]
  · rintro _ ⟨a, ha, rfl⟩
    rw [hZ, hYS a (.inr ha), map_zero]
  · rintro _ ⟨a, ha, rfl⟩
    refine vanish_at_generator U η q X ht (hAsub ha) (P a) (hm a (hAsub ha)) (he a (hAsub ha))
      (fun n i ↦ ?_) hq0
    by_cases h : (P a |>.coeff n).coeff i = 0
    · exact ⟨0, by rw [h, map_zero]⟩
    · exact hk (.inl (Set.mem_biUnion ha (hcr a (hAsub ha) n i h)))

end Derivation.LineFrame
