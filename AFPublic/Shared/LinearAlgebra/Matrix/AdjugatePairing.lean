/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import AFPublic.Shared.LinearAlgebra.Matrix.DoubleAdjugate
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateResidue
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! # Nonvanishing of the trace of opposite adjugate residues -/

public section

namespace Matrix

variable {K R I J : Type*} [Field K] [CommRing R]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem adjugate_outer_product (A : Matrix I I K) (hA : A.det = 0)
    (hn : A.adjugate ≠ 0) : ∃ u v : I → K, A.adjugate = vecMulVec u v := by
  have hc := rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero A hA hn
  have hr : Module.finrank K (LinearMap.range A.adjugate.mulVecLin) = 1 := by
    rw [range_adjugate_eq_ker_of_corank_one A hA hc, finrank_ker_mulVecLin_of_corank_one A hc]
  obtain ⟨u, _, hu⟩ := finrank_eq_one_iff'.mp hr
  have hcol (j : I) : ∃ c : K, c • u.val = A.adjugate.col j := by
    have hm : A.adjugate.col j ∈ LinearMap.range A.adjugate.mulVecLin :=
      ⟨Pi.single j 1, by rw [mulVecLin_apply, mulVec_single_one]⟩
    obtain ⟨c, he⟩ := hu ⟨_, hm⟩
    exact ⟨c, congrArg Subtype.val he⟩
  choose v hv using hcol
  refine ⟨u.val, v, ?_⟩
  ext i j
  rw [vecMulVec_apply, mul_comm]
  exact (congrFun (hv j) i).symm

/-- Two nonzero residues in opposite directions give a nonzero trace.
No separate corank or smoothness hypothesis is needed. -/
theorem adjugate_trace_ne_zero (A : Matrix I I K) (B : Matrix J J K)
    (H : Matrix I J K) (G : Matrix J I K) (hA : A.det = 0) (hB : B.det = 0)
    (hH : A.adjugate * H * B.adjugate ≠ 0)
    (hG : B.adjugate * G * A.adjugate ≠ 0) :
    trace (A.adjugate * H * B.adjugate * G) ≠ 0 := by
  obtain ⟨u, v, ha⟩ := adjugate_outer_product A hA
    fun hz ↦ hH (by rw [hz, Matrix.zero_mul, Matrix.zero_mul])
  obtain ⟨w, x, hb⟩ := adjugate_outer_product B hB fun hz ↦ hH (by rw [hz, Matrix.mul_zero])
  rw [ha, hb, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul] at hH hG ⊢
  rw [Matrix.smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec, dotProduct_comm u]
  exact mul_ne_zero (left_ne_zero_of_smul hH) (left_ne_zero_of_smul hG)

/-- Test the pairing at a prime of the simultaneous determinant locus. -/
theorem adjugate_trace_notMem_of_prime (P : Ideal R) (hP : P.IsPrime)
    (A : Matrix I I R) (B : Matrix J J R) (H : Matrix I J R) (G : Matrix J I R)
    (hA : A.det ∈ P) (hB : B.det ∈ P)
    (hH : ∃ i j, (A.adjugate * H * B.adjugate) i j ∉ P)
    (hG : ∃ i j, (B.adjugate * G * A.adjugate) i j ∉ P) :
    trace (A.adjugate * H * B.adjugate * G) ∉ P := by
  let L := FractionRing (R ⧸ P)
  let φ := (algebraMap (R ⧸ P) L).comp (Ideal.Quotient.mk P)
  have he (r : R) : φ r = 0 ↔ r ∈ P := by
    rw [RingHom.comp_apply, ← map_zero (algebraMap (R ⧸ P) L),
      (IsFractionRing.injective _ _).eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have ha : (A.map φ).det = 0 := (φ.map_det A).symm.trans ((he _).mpr hA)
  have hb : (B.map φ).det = 0 := (φ.map_det B).symm.trans ((he _).mpr hB)
  obtain ⟨i, j, hij⟩ := hH
  obtain ⟨k, l, hkl⟩ := hG
  intro ht
  have hz := (he _).mpr ht
  rw [AddMonoidHom.map_trace, Matrix.map_mul, map_adjugate_extension_residue] at hz
  refine adjugate_trace_ne_zero _ _ _ _ ha hb ?_ ?_ hz <;>
    rw [← map_adjugate_extension_residue] <;> intro h
  · exact hij ((he _).mp (congrFun (congrFun h i) j))
  · exact hkl ((he _).mp (congrFun (congrFun h k) l))

variable [IsDomain R] [DecompositionMonoid R]

/-- A raw boundary after clearing powers of a chart equation is detected
by the double adjugate in the saturated ideal. -/
theorem adjugate_mem_iff_pow_boundary (A : Matrix I I R) (B : Matrix J J R)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hc : IsRelPrime A.det B.det)
    (P : Ideal R) (r : R)
    (hp : ∀ x, x ∈ P ↔ ∃ n : ℕ, r ^ n * x ∈ Ideal.span {A.det, B.det})
    (H : Matrix I J R) :
    (∀ i j, (A.adjugate * H * B.adjugate) i j ∈ P) ↔
      ∃ (n : ℕ) (S T : Matrix I J R), (r ^ n) • H = A * S + T * B := by
  simp_rw [hp, ← double_adjugate_mem_pair_iff A B hA hB hc, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ i j ↦ ⟨n, hn i j⟩⟩
  choose n hn using h
  let N := Finset.univ.sup fun i => Finset.univ.sup (n i)
  refine ⟨N, fun i j => ?_⟩
  have hij : n i j ≤ N := le_trans (Finset.le_sup (f := n i) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => Finset.univ.sup (n i)) (Finset.mem_univ i))
  exact Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow r hij) _) (hn i j)

/-- Two classes surviving on possibly different charts pair nontrivially
when the charts have the same prime saturation. -/
theorem adjugate_trace_notMem_of_survival (A : Matrix I I R) (B : Matrix J J R)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hc : IsRelPrime A.det B.det)
    (P : Ideal R) (hP : P.IsPrime) (r s : R)
    (hr : ∀ x, x ∈ P ↔ ∃ n : ℕ, r ^ n * x ∈ Ideal.span {A.det, B.det})
    (hs : ∀ x, x ∈ P ↔ ∃ n : ℕ, s ^ n * x ∈ Ideal.span {A.det, B.det})
    (H : Matrix I J R) (G : Matrix J I R)
    (hH : ¬ ∃ (n : ℕ) (S T : Matrix I J R), (r ^ n) • H = A * S + T * B)
    (hG : ¬ ∃ (n : ℕ) (S T : Matrix J I R), (s ^ n) • G = B * S + T * A) :
    trace (A.adjugate * H * B.adjugate * G) ∉ P := by
  have hle : Ideal.span {A.det, B.det} ≤ P :=
    fun x hx => (hr x).mpr ⟨0, by rwa [pow_zero, one_mul]⟩
  apply adjugate_trace_notMem_of_prime P hP A B H G
    (hle (Ideal.subset_span (by simp))) (hle (Ideal.subset_span (by simp)))
  · contrapose! hH
    exact (adjugate_mem_iff_pow_boundary A B hA hB hc P r hr H).mp hH
  · rw [Set.pair_comm] at hs
    contrapose! hG
    exact (adjugate_mem_iff_pow_boundary B A hB hA hc.symm P s hs G).mp hG

end Matrix
