/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RingTheory.MvPolynomial.HeightIndependent
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentHeight
import Mathlib.Algebra.MvPolynomial.Funext
public import AFPublic.Shared.RingTheory.MvPolynomial.VerticalIndependence
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant
import Mathlib.Tactic

/-!
# Vertical components of a pair of equations

For `local-extension-blocks-and-residues`, consider two equations in
separate parameter blocks over the same base. A prime of height at most
two lying over a nonzero base prime contains the entire fiber, provided
neither system has a fixed divisor.
-/

public section

namespace MvPolynomial

variable {K k σ α β : Type} [Field K] [Field k] [Algebra K k] [Infinite k]

private theorem exists_slice (z : σ → MvPolynomial α k) :
    ∃ P : Ideal (MvPolynomial σ K), P.IsPrime ∧
      ∀ p, p ∈ P ↔ ∀ u : α → k, aeval (fun i ↦ eval u (z i)) p = 0 := by
  let φ := eval₂Hom (C.comp (algebraMap K k)) z
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime _, fun p ↦ ?_⟩
  have he (u : α → k) : (eval u).comp φ =
      (aeval (R := K) (fun i ↦ eval u (z i))).toRingHom :=
    ringHom_ext (fun a ↦ by simp [φ]) fun i ↦ by simp [φ]
  have heval (u : α → k) : aeval (fun i ↦ eval u (z i)) p = eval u (φ p) :=
    DFunLike.congr_fun (he u).symm p
  simp only [RingHom.mem_ker, heval]
  exact ⟨fun h _ ↦ by rw [h, map_zero], fun h ↦ MvPolynomial.funext fun u ↦
    (h u).trans (map_zero _).symm⟩

private theorem three_steps {R : Type} [CommRing R] [IsDomain R]
    {I J P : Ideal R} [I.IsPrime] [J.IsPrime] [P.IsPrime]
    (hi : I ≠ ⊥) (hij : I < J) (hjp : J < P) (hh : P.height ≤ 2) : False := by
  have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hi)
  have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime hij
  have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime hjp
  have he : (3 : ℕ∞) ≤ 2 := calc
    (3 : ℕ∞) = 1 + 1 + 1 := by norm_num
    _ ≤ I.height + 1 + 1 := by gcongr; exact le_trans le_add_self h₁
    _ ≤ J.height + 1 := by gcongr
    _ ≤ _ := h₃.trans hh
  norm_num at he

private theorem principal_of_short_slice {u : α → k} {x : σ → k}
    (hx : ¬ AlgebraicIndependent K x)
    (hh : (RingHom.ker (aeval (R := K) (Sum.elim u x)).toRingHom).height ≤ 2)
    (hn : ¬ ∀ p : MvPolynomial (α ⊕ σ) K, aeval (Sum.elim u x) p = 0 →
      ∀ v : α → k, aeval (Sum.elim v x) p = 0) :
    ∃ f : MvPolynomial σ K, Irreducible f ∧ aeval x f = 0 ∧
      ∀ p : MvPolynomial σ K, aeval x p = 0 → f ∣ p := by
  let P := RingHom.ker (aeval (R := K) (Sum.elim u x)).toRingHom
  have hp : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hq, hmem⟩ := exists_slice (K := K) (Sum.elim (X (R := k) (σ := α)) (C ∘ x))
  have hm (p) : p ∈ Q ↔ ∀ v : α → k, aeval (Sum.elim v x) p = 0 := by
    rw [hmem]
    refine forall_congr' fun v ↦ ?_
    have e : (fun i ↦ eval v (Sum.elim X (C ∘ x) i)) = Sum.elim v x := by
      ext (_ | _) <;> simp
    rw [e]
  have hqp : Q < P := by
    refine lt_of_le_not_ge (fun p h ↦ (hm p).mp h u) fun h ↦ ?_
    exact hn fun p he ↦ (hm p).mp (h he)
  let I := RingHom.ker (aeval (R := K) x).toRingHom
  have hi : I.IsPrime := RingHom.ker_isPrime _
  have hnI : I ≠ ⊥ := fun he ↦ hx <| by
    rw [algebraicIndependent_iff]
    intro p h
    have hm : p ∈ I := h
    rwa [he, Ideal.mem_bot] at hm
  obtain ⟨f, hf, hpf⟩ := hi.exists_mem_prime_of_ne_bot hnI
  refine ⟨f, hpf.irreducible, hf, fun p h ↦ ?_⟩
  let r := rename (Sum.inr : σ → α ⊕ σ) (R := K)
  have hr : Prime (r f) :=
    (irreducible_rename_of_injective _ Sum.inr_injective hpf.irreducible).prime
  let J := Ideal.span {r f}
  have hj : J.IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
  have hin (a) (ha : aeval x a = 0) : r a ∈ Q := by
    rw [hm]
    intro v
    rw [aeval_rename]
    exact ha
  have he : J = Q := by
    apply eq_of_le_of_not_lt ((Ideal.span_singleton_le_iff_mem _).mpr (hin f hf))
    intro hl
    exact three_steps (by simpa only [J, Ne, Ideal.span_singleton_eq_bot] using hr.ne_zero)
      hl hqp hh
  have hd : r f ∣ r p := Ideal.mem_span_singleton.mp (he.symm ▸ hin p h : r p ∈ J)
  let t : MvPolynomial (α ⊕ σ) K →ₐ[K] MvPolynomial σ K := aeval (Sum.elim 0 X)
  have ht (a) : t (r a) = a := by
    change aeval (Sum.elim 0 X) (rename Sum.inr a) = _
    rw [aeval_rename]
    exact DFunLike.congr_fun aeval_X_left a
  simpa only [ht] using map_dvd t hd

/-- If the joint point has codimension at most two and the base point
satisfies a nontrivial relation, both parameter blocks are free over
the base point. The last two hypotheses exclude a fixed divisor. -/
theorem independent_of_vertical_pair (x : σ → k) (u : α → k) (v : β → k)
    (hx : ¬ AlgebraicIndependent K x)
    (hh : (RingHom.ker (aeval (R := K)
      (Sum.elim (Sum.elim u v) x)).toRingHom).height ≤ 2)
    (p : MvPolynomial (α ⊕ σ) K) (q : MvPolynomial (β ⊕ σ) K)
    (hp : aeval (Sum.elim u x) p = 0) (hq : aeval (Sum.elim v x) q = 0)
    (hm : ∀ f : MvPolynomial σ K, Irreducible f →
      (∀ a : MvPolynomial σ K, aeval x a = 0 → f ∣ a) →
      (∃ u' : α → k, aeval (Sum.elim u' x) p ≠ 0) ∧
        ∃ v' : β → k, aeval (Sum.elim v' x) q ≠ 0) :
    AlgebraicIndependent (IntermediateField.adjoin K (Set.range x)) (Sum.elim u v) ∧
      (∀ a : α → k, aeval (Sum.elim a x) p = 0) ∧
      (∀ b : β → k, aeval (Sum.elim b x) q = 0) := by
  by_cases hn : ∀ a : MvPolynomial ((α ⊕ β) ⊕ σ) K,
      aeval (Sum.elim (Sum.elim u v) x) a = 0 →
      ∀ w : α ⊕ β → k, aeval (Sum.elim w x) a = 0
  · refine ⟨independent_of_vertical x _ hn, fun a ↦ ?_, fun b ↦ ?_⟩
    · have he (w : α → k) : aeval (Sum.elim (Sum.elim w v) x)
          (rename (Sum.map Sum.inl id) p) = aeval (Sum.elim w x) p := by
        rw [aeval_rename]
        congr 2
        ext (_ | _) <;> rfl
      rw [← he a]
      exact hn _ ((he u).trans hp) _
    · have he (w : β → k) : aeval (Sum.elim (Sum.elim u w) x)
          (rename (Sum.map Sum.inr id) q) = aeval (Sum.elim w x) q := by
        rw [aeval_rename]
        congr 2
        ext (_ | _) <;> rfl
      rw [← he b]
      exact hn _ ((he v).trans hq) _
  exfalso
  obtain ⟨f, hf, hz, hd⟩ := principal_of_short_slice hx hh hn
  obtain ⟨⟨u', hu⟩, ⟨v', hv⟩⟩ := hm f hf hd
  let P := RingHom.ker (aeval (R := K) (Sum.elim (Sum.elim u v) x)).toRingHom
  have hP : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨J, hJ, hmem⟩ := exists_slice (K := K)
    (Sum.elim (Sum.elim (C ∘ u) (X (σ := β))) (C ∘ x))
  have hj (a) : a ∈ J ↔ ∀ b : β → k, aeval (Sum.elim (Sum.elim u b) x) a = 0 := by
    rw [hmem]
    apply forall_congr'
    intro b
    have e : (fun i ↦ eval b (Sum.elim (Sum.elim (C ∘ u) X) (C ∘ x) i)) =
        Sum.elim (Sum.elim u b) x := by
      ext ((_ | _) | _) <;> simp
    rw [e]
  have hjp : J < P := by
    refine lt_of_le_not_ge (fun a h ↦ (hj a).mp h v) fun h ↦ ?_
    let r := rename (Sum.map (Sum.inr : β → α ⊕ β) (id : σ → σ)) q
    have hr : r ∈ P := by
      change aeval (Sum.elim (Sum.elim u v) x) r = 0
      rw [aeval_rename]
      convert hq using 3
      ext (_ | _) <;> rfl
    apply hv
    have he := (hj r).mp (h hr) v'
    rw [aeval_rename] at he
    convert he using 3
    ext (_ | _) <;> rfl
  let r := rename (Sum.inr : σ → (α ⊕ β) ⊕ σ) (R := K)
  have hr : Prime (r f) :=
    (irreducible_rename_of_injective _ Sum.inr_injective hf).prime
  let I := Ideal.span {r f}
  have hi : I.IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
  have hij : I < J := by
    refine lt_of_le_not_ge ((Ideal.span_singleton_le_iff_mem _).mpr ?_) fun h ↦ ?_
    · rw [hj]
      intro b
      rw [aeval_rename]
      exact hz
    let s := rename (Sum.map (Sum.inl : α → α ⊕ β) (id : σ → σ)) p
    have hs : s ∈ J := by
      rw [hj]
      intro b
      rw [aeval_rename]
      convert hp using 3
      ext (_ | _) <;> rfl
    have hd' := map_dvd (aeval (Sum.elim (Sum.elim u' v) x))
      (Ideal.mem_span_singleton.mp (h hs) : r f ∣ s)
    rw [aeval_rename, aeval_rename] at hd'
    have hz' : aeval (Sum.elim (Sum.elim u' v) x ∘ Sum.inr) f = 0 := hz
    rw [hz', zero_dvd_iff] at hd'
    apply hu
    convert hd' using 3
    ext (_ | _) <;> rfl
  exact three_steps (by simpa only [I, Ne, Ideal.span_singleton_eq_bot] using hr.ne_zero)
    hij hjp hh

omit [Infinite k] in
/-- Adjoining the independent parameters as variables preserves an upper
bound for the height of the evaluation kernel. -/
theorem height_le_of_independent_parameters {F : Type} [Field F] [Algebra K F]
    [Algebra F k] [IsScalarTower K F k] [Finite α] [Finite σ]
    {u : α → k} {x : σ → k} {n : ℕ} (hu : AlgebraicIndependent K u)
    (huF : Set.range u ⊆ Set.range (algebraMap F k))
    (hh : (RingHom.ker (aeval (R := F) x).toRingHom).height ≤ n) :
    (RingHom.ker (aeval (R := K) (Sum.elim u x)).toRingHom).height ≤ n := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite σ
  obtain ⟨ι, _, d, hd, hc⟩ := exists_independent_of_height_le hh
  have he : Sum.elim (x ∘ d) u = Sum.elim u x ∘
      (Sum.elim (Sum.inr ∘ d) Sum.inl : ι ⊕ α → α ⊕ σ) := by
    ext (_ | _) <;> rfl
  have hi := hu.sumElim_of_tower huF hd
  rw [he] at hi
  apply height_le_of_independent hi
  rw [Fintype.card_sum, Fintype.card_sum]
  lia

end MvPolynomial
