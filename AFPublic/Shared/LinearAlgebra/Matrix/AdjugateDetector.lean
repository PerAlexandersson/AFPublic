/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.AdjugatePairing
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

/-! # One trace pairing on a reduced determinant locus -/

public section

namespace Matrix

variable {K R I J : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def residueKernel (A : Matrix I I R) (B : Matrix J J R) (P : Ideal R) :
    Submodule R (Matrix J I R) where
  carrier := {G | ∀ i j, (B.adjugate * G * A.adjugate) i j ∈ P}
  zero_mem' := by simp
  add_mem' h h' i j := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    exact P.add_mem (h i j) (h' i j)
  smul_mem' c G h i j := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
    exact P.smul_mem c (h i j)

variable (A : Matrix I I R) (B : Matrix J J R) (L : Ideal R)
  (D : Submodule K (Matrix J I R))

/-- A single matrix from a linear system preserves every detectable
opposite residue, including when some components have no such residue. -/
theorem exists_simultaneous_adjugate_detector [IsNoetherianRing R] :
    ∃ G ∈ D, ∀ P ∈ L.minimalPrimes, (∃ G' ∈ D, ∃ i j, (B.adjugate * G' * A.adjugate) i j ∉ P) →
      ∃ i j, (B.adjugate * G * A.adjugate) i j ∉ P := by
  classical
  let S := {P ∈ L.minimalPrimes |
    ∃ G' ∈ D, ∃ i j, (B.adjugate * G' * A.adjugate) i j ∉ P}
  have hf : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing R L).subset
    (fun _ h => h.1)
  let _ := hf.fintype
  let bad (P : S) : Submodule K D :=
    ((residueKernel A B P.val).restrictScalars K).comap D.subtype
  have hn (P : S) : bad P ≠ ⊤ := by
    obtain ⟨G, hG, i, j, h⟩ := P.property.2
    intro he
    have hh : (⟨G, hG⟩ : D) ∈ bad P := by rw [he]; trivial
    exact h (hh i j)
  obtain ⟨G, hG⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hn
  refine ⟨G.val, G.property, fun P hp h ↦ ?_⟩
  by_contra! hz
  exact hG ⟨P, hp, h⟩ hz

omit [Infinite K] in
private theorem exists_opposite_residue (P : Ideal R) (hp : P.IsPrime)
    (hspan : ∀ i j, ∃ d ∉ P, d • single i j 1 ∈ Submodule.span R (D : Set (Matrix J I R)))
    (H : Matrix I J R) (hH : ∃ i j, (A.adjugate * H * B.adjugate) i j ∉ P) :
    ∃ G ∈ D, ∃ i j, (B.adjugate * G * A.adjugate) i j ∉ P := by
  by_contra! h
  have hle : Submodule.span R (D : Set (Matrix J I R)) ≤ residueKernel A B P :=
    Submodule.span_le.mpr fun G hG => h G hG
  obtain ⟨i, j, hij⟩ := hH
  obtain ⟨d, hd, he⟩ := hspan j i
  have hprod (u : J) (v : I) : B.adjugate u j * A.adjugate i v ∈ P := by
    have hh := hle he u v
    change (B.adjugate * (d • single j i (1 : R)) * A.adjugate) u v ∈ P at hh
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hh
    have hmem := (hp.mem_or_mem hh).resolve_left hd
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmem
    · simpa only [mul_single_apply_same, mul_one] using hmem
    · intro l _ hl
      rw [mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
    · simp
  apply hij
  rw [Matrix.mul_apply]
  refine Ideal.sum_mem _ fun u _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Ideal.sum_mem _ fun v _ ↦ ?_
  rw [show A.adjugate i v * H v u * B.adjugate u j =
    H v u * (B.adjugate u j * A.adjugate i v) by ring]
  exact P.mul_mem_left _ (hprod u v)

/-- If the system generates all matrix units after localization at each
minimal prime, one contraction detects every nonzero double adjugate modulo
the radical ideal. The witnesses clearing denominators may vary with the
prime and the matrix unit. -/
theorem exists_trace_detector_of_radical [IsNoetherianRing R]
    (hL : L.IsRadical) (hA : A.det ∈ L) (hB : B.det ∈ L)
    (hspan : ∀ P ∈ L.minimalPrimes, ∀ i j, ∃ d ∉ P,
      d • single i j 1 ∈ Submodule.span R (D : Set (Matrix J I R))) :
    ∃ G ∈ D, ∀ H : Matrix I J R, (∃ i j, (A.adjugate * H * B.adjugate) i j ∉ L) →
      trace (A.adjugate * H * B.adjugate * G) ∉ L := by
  obtain ⟨G, hG, hg⟩ := exists_simultaneous_adjugate_detector A B L D
  refine ⟨G, hG, ?_⟩
  rintro H ⟨i, j, hij⟩ ht
  apply hij
  rw [← hL.radical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro P hp
  by_contra hn
  have hP : P.IsPrime := hp.1.1
  have hle : L ≤ P := hp.1.2
  have hH : ∃ i j, (A.adjugate * H * B.adjugate) i j ∉ P := ⟨i, j, hn⟩
  have hdet := hg P hp (exists_opposite_residue A B D P hP (hspan P hp) H hH)
  exact adjugate_trace_notMem_of_prime P hP A B H G (hle hA) (hle hB) hH hdet (hle ht)

/-- Cramer's rule for a family of matrices, allowing a coefficient change
after forming the determinant. -/
theorem det_smul_single_mem_span {S : Type*} [CommRing S] (φ : S →+* R)
    (F : J × I → Matrix J I S) (V : Submodule R (Matrix J I R))
    (h : ∀ x, (F x).map φ ∈ V) (i : J) (j : I) :
    φ (Matrix.of fun p q : J × I => F p q.1 q.2).det • single i j 1 ∈ V := by
  let T := Matrix.of fun p q : J × I => F p q.1 q.2
  have he : φ T.det • single i j 1 =
      ∑ p, φ (T.adjugate (i, j) p) • (F p).map φ := by
    ext u v
    rw [Matrix.sum_apply]
    have hx := congrArg (fun M => φ (M (i, j) (u, v))) (Matrix.adjugate_mul T)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Prod.mk.injEq, map_sum, map_mul, apply_ite φ, map_one, map_zero] at hx
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.map_apply]
    exact hx.symm
  rw [he]
  exact V.sum_mem fun p _ => V.smul_mem _ (h p)

end Matrix
