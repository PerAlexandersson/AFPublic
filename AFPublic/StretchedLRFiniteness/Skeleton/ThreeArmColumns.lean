/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.SignedColumns
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm

/-! # Signed shape certificates on the actual three-arm quiver -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace LittlewoodRichardson YoungDiagram

/-- The noncentral ranks along one arm, followed by its central rank. -/
def armRank {W : ℕ} (a : ThreeArm W → ℕ) (h : Fin 3) (j : ℕ) : ℕ :=
  if hj : j < W then a (.inl (h, ⟨j, hj⟩)) else a (.inr ())

/-- The arm weights, extended by zero beyond its noncentral vertices. -/
def armWeight {W : ℕ} (theta : ThreeArm W → ℤ) (h : Fin 3) (j : ℕ) : ℤ :=
  if hj : j < W then theta (.inl (h, ⟨j, hj⟩)) else 0

@[simp] theorem armRank_center {W : ℕ} (a : ThreeArm W → ℕ) (h : Fin 3) :
    armRank a h W = a (.inr ()) := by simp [armRank]

@[simp] theorem armRank_smul {W : ℕ} (a : ThreeArm W → ℕ) (M : ℕ) (h : Fin 3) (j : ℕ) :
    armRank (M • a) h j = M * armRank a h j := by
  simp only [armRank]
  split_ifs <;> rfl

@[simp] theorem armWeight_smul {W : ℕ} (theta : ThreeArm W → ℤ)
    (N : ℕ) (h : Fin 3) (j : ℕ) :
    armWeight (N • theta) h j = (N : ℤ) * armWeight theta h j := by
  simp only [armWeight]
  split_ifs <;> simp [Pi.smul_apply]

/-- A finite Cauchy shape certificate, stated before taking dimensions of the
complete semi-invariant space. It carries the arrow bounds and signed local
highest-weight equations rather than assuming monotone ranks. -/
structure ThreeArmShapeCertificate {W : ℕ} (a : ThreeArm W → ℕ)
    (theta : ThreeArm W → ℤ) where
  shape : Fin 3 → ℕ → YoungDiagram
  initial : ∀ h, shape h 0 = ⊥
  source_bound : ∀ h j, j < W → (shape h (j + 1)).colLen 0 ≤ armRank a h j
  target_bound : ∀ h j, j < W → (shape h (j + 1)).colLen 0 ≤ armRank a h (j + 1)
  local_weight : ∀ h j, j < W → ∀ i, i < armRank a h j →
    ((shape h (j + 1)).rowLen i : ℤ) = (shape h j).rowLen i + armWeight theta h j
  nu : YoungDiagram
  complement : ComplementCertificate (a (.inr ())) (-theta (.inr ())) (shape 2 W) nu

namespace ThreeArmShapeCertificate

variable {W : ℕ} {a : ThreeArm W → ℕ} {theta : ThreeArm W → ℤ}

/-- Each arm is a certificate for the generic signed-column calculation. -/
def arm (C : ThreeArmShapeCertificate a theta) (h : Fin 3) :
    ArmShapeCertificate (armRank a h) (armWeight theta h) W where
  shape := C.shape h
  initial := C.initial h
  source_bound := C.source_bound h
  target_bound := C.target_bound h
  local_weight := C.local_weight h

/-- The one LR triple extracted from the scale-one certificate. -/
def toTriple (C : ThreeArmShapeCertificate a theta) : LRTriple :=
  ⟨C.shape 0 W, C.shape 1 W, C.nu⟩

/-- Both scale parameters preserve the same finite certificate, even when the
multiplicity at the dilated scale has not yet been shown positive. -/
def dilate (C : ThreeArmShapeCertificate a theta) {M : ℕ} (hM : 0 < M) (N : ℕ) :
    ThreeArmShapeCertificate (M • a) (N • theta) where
  shape h j := rowColumnDilation M N (C.shape h j)
  initial h := by
    apply YoungDiagram.rowLen_injective
    funext i
    rw [rowLen_rowColumnDilation _ hM, C.initial]
    simp
  source_bound h j hj := by
    rw [armRank_smul]
    exact (colLen_rowColumnDilation_le _ _ _).trans
      (Nat.mul_le_mul_left M (C.source_bound h j hj))
  target_bound h j hj := by
    rw [armRank_smul]
    exact (colLen_rowColumnDilation_le _ _ _).trans
      (Nat.mul_le_mul_left M (C.target_bound h j hj))
  local_weight h j hj i hi := by
    rw [armRank_smul] at hi
    have hi' : i / M < armRank a h j := by
      rw [Nat.div_lt_iff_lt_mul hM]
      simpa only [Nat.mul_comm] using hi
    simp only [rowLen_rowColumnDilation _ hM, Nat.cast_mul, armWeight_smul]
    rw [C.local_weight h j hj (i / M) hi']
    ring
  nu := rowColumnDilation M N C.nu
  complement := by
    simpa only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, mul_neg] using C.complement.dilate hM N

/-- The certificate produces exactly row repetition followed by horizontal
stretching, not two independently selected LR triples. -/
theorem biStretch_eq (C : ThreeArmShapeCertificate a theta) {M : ℕ} (hM : 0 < M) (N : ℕ) :
    Nat.card (TauCeti.LRTableau (C.dilate hM N).toTriple.lam
      (C.dilate hM N).toTriple.nu (C.dilate hM N).toTriple.mu) =
        C.toTriple.biStretch M N := by rfl

end ThreeArmShapeCertificate

end StretchedLRFiniteness.Skeleton
