/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GenericRank
import Mathlib.Order.Interval.Finset.Nat
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.KernelBundle
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit

/-!
# Generic rank and generic Zariski minima

## Main declarations

* `AlgebraicGeometry.isUpperSemicontinuousPoset_rank_orderDual`: rank is upper
  semicontinuous into the opposite order.
* `Matrix.genericMinValue_rank_eq_genericRank`: the topological generic maximum rank
  agrees with the fraction-field rank.
* `Matrix.generically_finrank_ker_eq`, `Matrix.generically_finrank_coker_eq`: generic
  kernel and cokernel dimensions.
* `Matrix.genericMinValue_finrank_ker_eq`, `Matrix.genericMinValue_finrank_coker_eq`:
  the ordinary-order generic minima agree with dimension minus generic rank.

Rank is lower semicontinuous in the ordinary order, so its generic minimum is taken in
`OrderDual ℕ`. Kernel and cokernel dimensions are upper semicontinuous in the ordinary order.
Sources: companion §prelim, DW Appendix (general rank), and PaperLib's generic minimum
construction as ported in `Shared.AlgebraicGeometry.AffineVariety.KernelBundle`.
-/

public section

open Set AlgebraicGeometry

namespace AlgebraicGeometry

variable {K σ m n : Type*} [Field K] [Finite m] [Fintype n]

/-- Lower semicontinuity of rank is upper semicontinuity into the opposite order. -/
theorem isUpperSemicontinuousPoset_rank_orderDual (P : Matrix m n (MvPolynomial σ K)) :
    @IsUpperSemicontinuousPoset (σ → K) ℕᵒᵈ (affineZariskiTopology K σ) _
      (fun x ↦ (evalMatrix P x).rank) :=
  fun r ↦ isClosed_affineZariski_rank_le P r

omit [Finite m] in
/-- Rank has finite image on every subset of affine space. -/
theorem finite_evalMatrix_rank_image (P : Matrix m n (MvPolynomial σ K))
    (U : Set (σ → K)) : ((fun x ↦ (evalMatrix P x).rank) '' U).Finite := by
  exact (Set.finite_Iic (Fintype.card n)).subset fun _ ⟨x, _, h⟩ ↦
    h ▸ Matrix.rank_le_card_width _

omit [Finite m] in
/-- Kernel dimension has finite image on every subset of affine space. -/
theorem finite_finrank_ker_evalMatrix_image (P : Matrix m n (MvPolynomial σ K))
    (U : Set (σ → K)) :
    ((fun x ↦ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin)) '' U).Finite := by
  apply (Set.finite_Iic (Fintype.card n)).subset
  rintro _ ⟨x, _, rfl⟩
  simpa using Submodule.finrank_le (LinearMap.ker (evalMatrix P x).mulVecLin)

/-- The cokernel dimension is upper semicontinuous. -/
theorem isUpperSemicontinuousPoset_finrank_coker (P : Matrix m n (MvPolynomial σ K)) :
    @IsUpperSemicontinuousPoset (σ → K) ℕ (affineZariskiTopology K σ) _
      (fun x ↦ Module.finrank K ((m → K) ⧸ LinearMap.range (evalMatrix P x).mulVecLin)) := by
  let _ : Fintype m := Fintype.ofFinite m
  have he (x : σ → K) :
      Module.finrank K ((m → K) ⧸ LinearMap.range (evalMatrix P x).mulVecLin) =
        Module.finrank K (LinearMap.ker (evalMatrix P.transpose x).mulVecLin) := by
    have hc := (LinearMap.range (evalMatrix P x).mulVecLin).finrank_quotient_add_finrank
    have hk := (evalMatrix P.transpose x).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hc hk
    have hr : (evalMatrix P.transpose x).rank = (evalMatrix P x).rank :=
      Matrix.rank_transpose (evalMatrix P x)
    change Module.finrank K (LinearMap.range (evalMatrix P.transpose x).mulVecLin) =
      Module.finrank K (LinearMap.range (evalMatrix P x).mulVecLin) at hr
    lia
  simp_rw [funext he]
  exact isUpperSemicontinuousPoset_finrank_ker P.transpose

/-- Cokernel dimension has finite image on every subset of affine space. -/
theorem finite_finrank_coker_evalMatrix_image (P : Matrix m n (MvPolynomial σ K))
    (U : Set (σ → K)) :
    ((fun x ↦ Module.finrank K
      ((m → K) ⧸ LinearMap.range (evalMatrix P x).mulVecLin)) '' U).Finite := by
  let _ : Fintype m := Fintype.ofFinite m
  apply (Set.finite_Iic (Fintype.card m)).subset
  rintro _ ⟨x, _, rfl⟩
  simpa only [Set.mem_Iic, Module.finrank_fintype_fun_eq_card] using
    (LinearMap.range (evalMatrix P x).mulVecLin).finrank_quotient_le

end AlgebraicGeometry

namespace Matrix

variable {K σ m n : Type*} [Field K] [Finite m] [Fintype n]

/-- Generic nullity is the number of columns minus generic rank. -/
theorem generically_finrank_ker_eq (P : Matrix m n (MvPolynomial σ K)) :
    MvPolynomial.Generically K fun x ↦
      Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin) =
        Fintype.card n - P.genericRank := by
  refine P.generically_rank_map_eval_eq_genericRank.mono fun x hx ↦ ?_
  have hd := (evalMatrix P x).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hd
  change Module.finrank K (LinearMap.range (evalMatrix P x).mulVecLin) = _ at hx
  lia

variable [Infinite K]

/-- The opposite-order generic minimum rank equals the fraction-field generic rank. -/
theorem genericMinValue_rank_eq_genericRank (P : Matrix m n (MvPolynomial σ K)) :
    @genericMinValue (σ → K) ℕᵒᵈ (affineZariskiTopology K σ) _
      (fun x ↦ (evalMatrix P x).rank) Set.univ isIrreducible_affineZariski_univ
      (isUpperSemicontinuousPoset_rank_orderDual P)
      (finite_evalMatrix_rank_image P Set.univ) = P.genericRank := by
  exact (MvPolynomial.generically_eq_genericMinValue _
    (isUpperSemicontinuousPoset_rank_orderDual P)
    (finite_evalMatrix_rank_image P Set.univ)).eq_of_eq
      P.generically_rank_map_eval_eq_genericRank

/-- The topological generic minimum kernel dimension agrees with generic nullity. -/
theorem genericMinValue_finrank_ker_eq (P : Matrix m n (MvPolynomial σ K)) :
    @genericMinValue (σ → K) ℕ (affineZariskiTopology K σ) _
      (fun x ↦ Module.finrank K (LinearMap.ker (evalMatrix P x).mulVecLin))
      Set.univ isIrreducible_affineZariski_univ (isUpperSemicontinuousPoset_finrank_ker P)
      (finite_finrank_ker_evalMatrix_image P Set.univ) = Fintype.card n - P.genericRank := by
  exact (MvPolynomial.generically_eq_genericMinValue _
    (isUpperSemicontinuousPoset_finrank_ker P)
    (finite_finrank_ker_evalMatrix_image P Set.univ)).eq_of_eq P.generically_finrank_ker_eq

variable [Fintype m]

omit [Infinite K] in
/-- Generic cokernel dimension is the number of rows minus generic rank. -/
theorem generically_finrank_coker_eq (P : Matrix m n (MvPolynomial σ K)) :
    MvPolynomial.Generically K fun x ↦
      Module.finrank K ((m → K) ⧸ LinearMap.range (evalMatrix P x).mulVecLin) =
        Fintype.card m - P.genericRank := by
  refine P.generically_rank_map_eval_eq_genericRank.mono fun x hx ↦ ?_
  have hd := (LinearMap.range (evalMatrix P x).mulVecLin).finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hd
  change Module.finrank K (LinearMap.range (evalMatrix P x).mulVecLin) = _ at hx
  lia

/-- The topological generic minimum cokernel dimension agrees with generic corank. -/
theorem genericMinValue_finrank_coker_eq (P : Matrix m n (MvPolynomial σ K)) :
    @genericMinValue (σ → K) ℕ (affineZariskiTopology K σ) _
      (fun x ↦ Module.finrank K ((m → K) ⧸ LinearMap.range (evalMatrix P x).mulVecLin))
      Set.univ isIrreducible_affineZariski_univ (isUpperSemicontinuousPoset_finrank_coker P)
      (finite_finrank_coker_evalMatrix_image P Set.univ) = Fintype.card m - P.genericRank := by
  exact (MvPolynomial.generically_eq_genericMinValue _
    (isUpperSemicontinuousPoset_finrank_coker P)
    (finite_finrank_coker_evalMatrix_image P Set.univ)).eq_of_eq P.generically_finrank_coker_eq

end Matrix
