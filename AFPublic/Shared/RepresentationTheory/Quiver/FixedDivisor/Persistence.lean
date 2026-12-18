/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Persistence of fixed divisors -/

public section

namespace Quiver.RepSpace

open MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable [IsAlgClosed k] [CharZero k] {α β b : Q → ℕ}

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [CharZero k] in
private theorem dvd_of_genericallyOnZeros_eval_eq_zero {f s : MvPolynomial (RepVar α) k}
    (hf : Irreducible f) (hs : GenericallyOnZeros f fun y ↦ eval y s = 0) : f ∣ s := by
  obtain ⟨g, hg, hs⟩ := hs
  have hdiv : f ∣ s * g := dvd_of_forall_eval_eq_zero hf fun y hy ↦ by
    rw [map_mul]
    by_cases hgy : eval y g = 0
    · simp [hgy]
    · rw [hs y hy hgy, zero_mul]
  exact (hf.prime.dvd_or_dvd hdiv).resolve_right hg

omit [IsAlgClosed k] in
/-- Corank one at a general zero of an irreducible determinant, in Euler-weight form. -/
theorem generallyOnZeros_weight_le_one (τb : AIdx α b ≃ VIdx α b)
    (hαb : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (B₀ : CoordRep k Q b) (hirr : Irreducible (schofieldPolyLeft τb B₀)) :
    GenericallyOnZeros (schofieldPolyLeft τb B₀) fun y ↦
      ∀ J : Subrep ((arrowCoords α α k).symm y),
        weight (eulerWeightRight b) (fun i ↦ Module.finrank k (J.carrier i)) ≤ 1 := by
  classical
  let spec : MvPolynomial (RepVar α ⊕ RepVar b) ℤ →+* MvPolynomial (RepVar α) k :=
    eval₂Hom (Int.castRingHom _) (Sum.elim X (fun j ↦ C (arrowCoords b b k B₀ j)))
  let M : Matrix (AIdx α b) (AIdx α b) (MvPolynomial (RepVar α) k) :=
    ((diffMatrixPoly α b).submatrix id τb).map spec
  have hdet : M.det = schofieldPolyLeft τb B₀ := by
    exact (spec.map_det _).symm
  have hM : GenericallyOnZeros (schofieldPolyLeft τb B₀) fun y ↦
      (M.map (eval y)).rank + 1 = Fintype.card (AIdx α b) := by
    rw [← hdet]
    exact Matrix.generallyOnZeros_rank_add_one_eq_card M (hdet.symm ▸ hirr)
  apply hM.mono
  intro y hy J
  let A : CoordRep k Q α := (arrowCoords α α k).symm y
  have hcoords : arrowCoords α α k A = y := (arrowCoords α α k).apply_symm_apply y
  have heval : M.map (eval y) = (diffMatrix A B₀).submatrix id τb := by
    rw [diffMatrix_eq_aeval]
    ext i j
    change eval y (spec (diffMatrixPoly α b i (τb j))) = _
    have hs : (eval y).comp spec = (aeval (coords A B₀)).toRingHom := by
      ext z
      · simp [spec]
      · cases z <;> simp [spec, coords, hcoords]
    exact DFunLike.congr_fun hs _
  rw [heval] at hy
  have hrank : ((diffMatrix A B₀).submatrix id τb).rank = (diffMatrix A B₀).rank :=
    Matrix.rank_submatrix _ (Equiv.refl _) τb
  rw [hrank, rank_diffMatrix] at hy
  have he := finrank_homSpace_sub_finrank_extSpace A B₀
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  rw [hαb] at he
  have hn := (homDifferential A B₀).finrank_range_add_finrank_ker
  have hv := (vertexCoords α b k).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at hv
  have hc : Fintype.card (VIdx α b) = Fintype.card (AIdx α b) :=
    (Fintype.card_congr τb).symm
  have hext : Module.finrank k (extSpace A B₀) = 1 := by
    change (Module.finrank k (LinearMap.ker (homDifferential A B₀)) : ℤ) -
      Module.finrank k (extSpace A B₀) = 0 at he
    lia
  have hle := neg_eulerForm_le_finrank_extSpace_of_subrep A B₀ J (fun _ ↦ rfl)
  rw [hext] at hle
  simpa only [weight_eulerWeightRight, Nat.cast_one] using hle

omit [IsAlgClosed k] [CharZero k] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem weight_nsmul_sub (θ ε : Q → ℤ) (N j : ℕ) (d : Q → ℕ) :
    weight (N • θ - j • ε) d = (N : ℤ) * weight θ d - (j : ℤ) * weight ε d := by
  simp [weight, sub_mul, mul_assoc, Finset.mul_sum]

/-- Weak persistence: a common irreducible divisor of the determinants divides every
semi-invariant of every positive multiple of the weight. -/
theorem dvd_of_mem_semiInvariants_nsmul (τ : AIdx α β ≃ VIdx α β)
    (hαβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0)
    (hhom : genericHom α β k = 0) {f : MvPolynomial (RepVar α) k}
    (hf : Irreducible f) (hdiv : ∀ B : CoordRep k Q β, f ∣ schofieldPolyLeft τ B)
    {N : ℕ} (hN : 0 < N) {s : MvPolynomial (RepVar α) k}
    (hs : s ∈ semiInvariants k α (N • eulerWeightRight β)) : f ∣ s := by
  apply dvd_of_forall_eval_eq_zero hf
  intro y hy
  let A : CoordRep k Q α := (arrowCoords α α k).symm y
  have hcoords : arrowCoords α α k A = y := (arrowCoords α α k).apply_symm_apply y
  have hnot := not_isSemistable_of_dvd_schofieldPolyLeft τ hαβ hhom hf hdiv A
    (hcoords.symm ▸ hy)
  change ¬ ∀ J : Subrep A,
    weight (eulerWeightRight β) (fun i ↦ Module.finrank k (J.carrier i)) ≤ 0 at hnot
  push Not at hnot
  obtain ⟨J, hJ⟩ := hnot
  have hw : 0 < weight (N • eulerWeightRight β)
      (fun i ↦ Module.finrank k (J.carrier i)) := by
    have he := weight_nsmul_sub (eulerWeightRight β) 0 N 0
      (fun i ↦ Module.finrank k (J.carrier i))
    simp only [zero_nsmul, sub_zero, Nat.cast_zero, zero_mul] at he
    rw [he]
    exact mul_pos (by exact_mod_cast hN) hJ
  simpa only [hcoords] using
    eval_eq_zero_of_mem_semiInvariants_of_weight_pos hs A J hw

omit [CharZero k] in
/-- Successive division by a fixed irreducible semi-invariant, using its generic weight bound.
The instability hypothesis holds at every zero; the upper bound is needed only generically. -/
theorem exists_eq_pow_mul_of_mem_semiInvariants_nsmul {θ ε : Q → ℤ}
    {f : MvPolynomial (RepVar α) k} (hf : Irreducible f)
    (hfε : f ∈ semiInvariants k α ε)
    (hθ : ∀ A : CoordRep k Q α, eval (arrowCoords α α k A) f = 0 →
      ∃ J : Subrep A, 1 ≤ weight θ (fun i ↦ Module.finrank k (J.carrier i)))
    (hε : GenericallyOnZeros f fun y ↦ ∀ J : Subrep ((arrowCoords α α k).symm y),
      weight ε (fun i ↦ Module.finrank k (J.carrier i)) ≤ 1)
    (N : ℕ) {s : MvPolynomial (RepVar α) k}
    (hs : s ∈ semiInvariants k α (N • θ)) :
    ∃ s' ∈ semiInvariants k α (N • θ - N • ε), s = f ^ N * s' := by
  have step {j : ℕ} (hj : j < N) {t : MvPolynomial (RepVar α) k}
      (ht : t ∈ semiInvariants k α (N • θ - j • ε)) :
      ∃ t' ∈ semiInvariants k α (N • θ - (j + 1) • ε), t = f * t' := by
    have hdiv : f ∣ t := by
      apply dvd_of_genericallyOnZeros_eval_eq_zero hf
      obtain ⟨g, hg, hε⟩ := hε
      refine ⟨g, hg, fun y hy hgy ↦ ?_⟩
      let A : CoordRep k Q α := (arrowCoords α α k).symm y
      have hcoords : arrowCoords α α k A = y := (arrowCoords α α k).apply_symm_apply y
      obtain ⟨J, hJ⟩ := hθ A (hcoords.symm ▸ hy)
      have hJε := hε y hy hgy J
      have hpos : 0 < weight (N • θ - j • ε)
          (fun i ↦ Module.finrank k (J.carrier i)) := by
        rw [weight_nsmul_sub]
        have hθN := mul_le_mul_of_nonneg_left hJ (Int.natCast_nonneg N)
        have hεj := mul_le_mul_of_nonneg_left hJε (Int.natCast_nonneg j)
        have hj' : (j : ℤ) < (N : ℤ) := by exact_mod_cast hj
        linarith
      simpa only [hcoords] using
        eval_eq_zero_of_mem_semiInvariants_of_weight_pos ht A J hpos
    obtain ⟨t', ht'⟩ := hdiv
    refine ⟨t', ?_, ht'⟩
    have hm : f * t' ∈ semiInvariants k α (N • θ - j • ε) := ht' ▸ ht
    have hq : t' ∈ semiInvariants k α ((N • θ - j • ε) - ε) :=
      semiInvariants_of_mul_mem hfε hf.ne_zero (by convert hm using 1; abel_nf)
    simpa only [add_nsmul, one_nsmul, sub_sub] using hq
  have divide : ∀ j : ℕ, j ≤ N →
      ∃ t ∈ semiInvariants k α (N • θ - j • ε), s = f ^ j * t := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨s, by simpa using hs, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, ht, hst⟩ := ih (by lia)
      obtain ⟨t', ht', htt'⟩ := step (by lia) ht
      refine ⟨t', ht', ?_⟩
      rw [hst, htt', pow_succ, mul_assoc]
  exact divide N le_rfl

/-- Determinantal persistence, companion `fixed-persistence-and-equal-dimensional-multiplication`:
`R_{Nθ} = f^N R_{N(θ−ε)}`. -/
theorem semiInvariants_nsmul_eq_pow_smul (τ : AIdx α β ≃ VIdx α β)
    (hαβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0)
    (hhom : genericHom α β k = 0) (τb : AIdx α b ≃ VIdx α b)
    (hαb : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (B₀ : CoordRep k Q b) (hirr : Irreducible (schofieldPolyLeft τb B₀))
    (hdiv : ∀ B : CoordRep k Q β, schofieldPolyLeft τb B₀ ∣ schofieldPolyLeft τ B)
    (N : ℕ) :
    semiInvariants k α (N • eulerWeightRight β) =
      (semiInvariants k α (N • (eulerWeightRight β - eulerWeightRight b))).map
        (LinearMap.mulLeft k (schofieldPolyLeft τb B₀ ^ N)) := by
  have hfε := schofieldPolyLeft_mem_semiInvariants τb B₀
  have hθ : ∀ A : CoordRep k Q α,
      eval (arrowCoords α α k A) (schofieldPolyLeft τb B₀) = 0 →
      ∃ J : Subrep A, 1 ≤
        weight (eulerWeightRight β) (fun i ↦ Module.finrank k (J.carrier i)) := by
    intro A hA
    have hnot := not_isSemistable_of_dvd_schofieldPolyLeft τ hαβ hhom hirr hdiv A hA
    change ¬ ∀ J : Subrep A,
      weight (eulerWeightRight β) (fun i ↦ Module.finrank k (J.carrier i)) ≤ 0 at hnot
    push Not at hnot
    obtain ⟨J, hJ⟩ := hnot
    exact ⟨J, by lia⟩
  apply le_antisymm
  · intro s hs
    obtain ⟨t, ht, hst⟩ := exists_eq_pow_mul_of_mem_semiInvariants_nsmul hirr hfε hθ
      (generallyOnZeros_weight_le_one τb hαb B₀ hirr) N hs
    exact Submodule.mem_map.mpr ⟨t, by simpa only [nsmul_sub] using ht, hst.symm⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hs
    change schofieldPolyLeft τb B₀ ^ N * t ∈ _
    have hm := mul_mem_semiInvariants (pow_mem_semiInvariants hfε N) ht
    convert hm using 1
    simp only [nsmul_sub]
    abel_nf

end Quiver.RepSpace
