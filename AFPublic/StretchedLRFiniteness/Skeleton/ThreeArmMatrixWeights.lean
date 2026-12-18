/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
import all AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
import all AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmColumns
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MatrixPattern
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidueWeights
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Torus weights of the three-arm restriction -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial LittlewoodRichardson MatrixPair YoungDiagram

variable {r n W : ℕ} {a : ThreeArm W → ℕ} {θ : ThreeArm W → ℤ}

/-- Double a single column. -/
@[expose] def doubleColumn (c : Col r) (z : Var r → ℂ) (t : Var r) : ℂ :=
  if (ofLex t).1 = c then 2 * z t else z t

/-- Double a common row. -/
@[expose] def doubleRow (i : Fin r) (z : Var r → ℂ) (t : Var r) : ℂ :=
  if (ofLex t).2 = i then 2 * z t else z t

private theorem scale_weight {P : MvPolynomial (Var r) ℂ} {m : ℤ}
    (b : Var r → Prop) [DecidablePred b]
    (h : ∀ z, eval (fun t => if b t then 2 * z t else z t) P = 2 ^ m * eval z P)
    {d : Var r →₀ ℕ} (hd : P.coeff d ≠ 0) :
    (∑ t : Var r, if b t then (d t : ℤ) else 0) = m := by
  let w := fun t => if b t then (1 : ℤ) else 0
  have hw : P.IsWeightedHomogeneous w m := by
    apply isWeightedHomogeneous_of_double
    intro z
    simpa [w, apply_ite, ite_mul] using h z
  have he := hw hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype] at he
  · simpa [w, nsmul_eq_mul, mul_ite] using he
  · simp

theorem column_weight {P : MvPolynomial (Var r) ℂ} {m : ℤ} (c : Col r)
    (h : ∀ z, eval (doubleColumn c z) P = 2 ^ m * eval z P)
    {d : Var r →₀ ℕ} (hd : P.coeff d ≠ 0) :
    (∑ j, (d (entry c j) : ℤ)) = m := by
  have he := scale_weight (fun t => (ofLex t).1 = c) h hd
  rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type, Finset.sum_comm] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [entry]
  intro k _ hne
  simp [hne]

theorem row_weight {P : MvPolynomial (Var r) ℂ} {m : ℤ} (i : Fin r)
    (h : ∀ z, eval (doubleRow i z) P = 2 ^ m * eval z P)
    {d : Var r →₀ ℕ} (hd : P.coeff d ≠ 0) :
    (∑ c, (d (entry c i) : ℤ)) = m := by
  have he := scale_weight (fun t => (ofLex t).2 = i) h hd
  rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [entry]
  intro k _ hne
  simp [hne]

/-- Exponent from doubling one coordinate at each arm vertex where
that coordinate exists. -/
@[expose] def armPower (a : ThreeArm W → ℕ) (θ : ThreeArm W → ℤ) (h : Fin 3)
    (i : ℕ) : ℤ :=
  ∑ j : Fin W, if i < a (.inl (h, j)) then θ (.inl (h, j)) else 0

theorem ThreeArmShapeCertificate.armPower_eq (C : ThreeArmShapeCertificate a θ)
    (h : Fin 3) (i : ℕ) :
    armPower a (n • θ) h i = ((n * (C.shape h W).rowLen i : ℕ) : ℤ) := by
  have he : signedColumnSum (armRank a h) (armWeight θ h) W i = armPower a θ h i := by
    unfold signedColumnSum armPower
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [armRank, armWeight, j.isLt]
  have hr : ((C.shape h W).rowLen i : ℤ) = armPower a θ h i :=
    ((C.arm h).rowLen_eq le_rfl i).trans he
  rw [Nat.cast_mul, hr]
  simp [armPower, Finset.mul_sum, mul_ite]

theorem ThreeArmShapeCertificate.rev_eq (C : ThreeArmShapeCertificate a θ)
    (i : Fin (a (.inr ()))) :
    -(n • θ) (.inr ()) - armPower a (n • θ) 2 i.rev =
      ((n * C.nu.rowLen i : ℕ) : ℤ) := by
  rw [C.armPower_eq, Nat.cast_mul, Nat.cast_mul, C.complement.row_eq _ i.isLt]
  simp only [Pi.smul_apply, nsmul_eq_mul, Fin.val_rev, Nat.sub_sub, add_comm 1]
  ring

/-- All three signed scaling characters determine the required LR
weights on every monomial of the restriction. -/
theorem ThreeArmShapeCertificate.matrixWeight (C : ThreeArmShapeCertificate a θ)
    {P : MvPolynomial (Var (a (.inr ()))) ℂ}
    (hl : ∀ i z, eval (doubleColumn (left i) z) P =
      2 ^ armPower a (n • θ) 0 i * eval z P)
    (hr : ∀ i z, eval (doubleColumn (right i) z) P =
      2 ^ armPower a (n • θ) 1 i * eval z P)
    (ht : ∀ i z, eval (doubleRow i z) P =
      2 ^ (-(n • θ) (.inr ()) - armPower a (n • θ) 2 i.rev) * eval z P)
    {d : Var (a (.inr ())) →₀ ℕ} (hd : P.coeff d ≠ 0) :
    Weight d (C.shape 0 W) (C.shape 1 W) C.nu n := by
  constructor
  · intro i
    exact_mod_cast (column_weight _ (hl i) hd).trans (C.armPower_eq 0 i)
  · intro i
    exact_mod_cast (column_weight _ (hr i) hd).trans (C.armPower_eq 1 i)
  intro i
  exact_mod_cast (row_weight _ (ht i) hd).trans (C.rev_eq i)

end StretchedLRFiniteness.Skeleton
