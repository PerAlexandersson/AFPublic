/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmMatrixWeights
public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmTensorCharacters
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # The polynomial restriction to two matrices -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.ArmSlice

open Quiver LittlewoodRichardson MatrixPair Quiver.RepSpace MvPolynomial

variable {W r : ℕ} {R : Type} [CommRing R]

abbrev Frames (r : ℕ) (R : Type) := Fin 3 → Matrix (Fin r) (Fin r) R

/-- Rectangular prefix identity. -/
@[expose] def prefixId (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

/-- The first two frames are variable, the third reverses the standard basis. -/
@[expose] def frames (z : Var r → R) : Frames r R := fun h =>
  Matrix.of fun i j =>
    if h = 0 then z (entry (left j) i)
    else if h = 1 then z (entry (right j) i)
    else if i = j.rev then 1 else 0

variable (a : ThreeArm W → ℕ)

/-- At the center use the terminal frame. All other targets have fixed arrows. -/
@[expose] def block (Z : Frames (a (.inr ())) R) (h : Fin 3) (n : ℕ)
    (v : ThreeArm W) : Matrix (Fin (a v)) (Fin n) R :=
  match v with
  | .inl p => prefixId (a (.inl p)) n
  | .inr _ => Z h * prefixId (a (.inr ())) n

/-- All arrow coordinates for the chosen frames. -/
@[expose] def coords (Z : Frames (a (.inr ())) R) (x : RepVar a) : R :=
  block a Z (threeArmArrowLabel x.1).1 (a x.1.1) x.1.2.1 x.2.1 x.2.2

/-- One algebra map for the entire character ray. -/
@[expose] def restrict :
    MvPolynomial (RepVar a) ℂ →ₐ[ℂ] MvPolynomial (Var (a (.inr ()))) ℂ :=
  aeval (coords a (frames X))

theorem map_frames {S : Type} [CommRing S] (φ : R →+* S) (z : Var r → R)
    (h : Fin 3) : (frames z h).map φ = frames (φ ∘ z) h := by
  ext i j
  simp only [frames, Matrix.map_apply, Matrix.of_apply, Function.comp_apply]
  split_ifs <;> simp

theorem map_prefixId {S : Type} [CommRing S] (φ : R →+* S) (m n : ℕ) :
    (prefixId m n).map φ = prefixId m n := by
  ext i j
  simp only [prefixId, Matrix.map_apply, Matrix.of_apply]
  split <;> simp

theorem map_block {S : Type} [CommRing S] (φ : R →+* S)
    (z : Var (a (.inr ())) → R) (h : Fin 3) (n : ℕ) (v : ThreeArm W) :
    (block a (frames z) h n v).map φ = block a (frames (φ ∘ z)) h n v := by
  cases v with
  | inl p => exact map_prefixId φ _ _
  | inr u =>
    cases u
    simp only [block, Matrix.map_mul, map_frames, map_prefixId]

theorem eval_restrict (z : Var (a (.inr ())) → ℂ) (P : MvPolynomial (RepVar a) ℂ) :
    eval z (restrict a P) = eval (coords a (frames z)) P := by
  have he : (fun i => (aeval z) (coords a (frames (X (R := ℂ))) i)) = coords a (frames z) := by
    funext x
    have H := map_block a (R := MvPolynomial (Var (a (.inr ()))) ℂ) (eval z)
      X (threeArmArrowLabel x.1).1 (a x.1.1) x.1.2.1
    rw [show (eval z) ∘ X = z from funext fun _ => eval_X _] at H
    exact congrArg (fun M => M x.2.1 x.2.2) H
  rw [restrict, ← aeval_eq_eval, comp_aeval_apply, he, aeval_eq_eval]

/-- An arrow matrix read off the affine coordinates. -/
@[expose] def arrow (y : RepVar a → ℂ) (i j : ThreeArm W) (e : i ⟶ j) :
    Matrix (Fin (a j)) (Fin (a i)) ℂ :=
  Matrix.of fun p q => y ⟨⟨i, j, e⟩, p, q⟩

variable {a} {θ : ThreeArm W → ℤ}

/-- Compare affine coordinates with frames by a vertex gauge. The gauge acts
by inverse pullback, so the character exponent has positive sign. -/
theorem eval_coords_of_gauge {P : MvPolynomial (RepVar a) ℂ}
    (hP : P ∈ semiInvariants ℂ a θ) {x : RepVar a → ℂ} {Z' : Frames (a (.inr ())) ℂ}
    (U : ∀ i, Matrix (Fin (a i)) (Fin (a i)) ℂ) (hu : ∀ i, (U i).det ≠ 0)
    (h : ∀ (i j : ThreeArm W) (e : i ⟶ j),
      arrow a x i j e * U i =
        U j * block a Z' (threeArmArrowLabel ⟨i, j, e⟩).1 (a i) j) :
    eval (coords a Z') P = (∏ i, (U i).det ^ θ i) * eval x P := by
  let G := fun i => Matrix.GeneralLinearGroup.mk'' (U i) (isUnit_iff_ne_zero.mpr (hu i))
  have he : inverseGaugeCoords a (linearGaugeOfMatrices G) x = coords a Z' := by
    funext y
    rw [inverseGaugeCoords_linearGaugeOfMatrices]
    obtain ⟨⟨i, j, e⟩, p, q⟩ := y
    change (((G j)⁻¹).val * arrow a x i j e *
      U i) p q = _
    have hj : ((G j)⁻¹).val * U j = 1 := (G j).inv_val
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hj, Matrix.one_mul]
    rfl
  have hw : (weightCharacter θ (linearGaugeOfMatrices G) : ℂ) = ∏ i, (U i).det ^ θ i := by
    rw [weightCharacter, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [det_linearGaugeOfMatrices, Units.val_zpow_eq_zpow_val]
    rfl
  have H := congrArg (eval x) (hP (linearGaugeOfMatrices G))
  rw [eval_polynomialGaugePullback, he, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hw] at H
  exact H

/-- Compare the two sets of frames by a vertex gauge. The gauge acts
by inverse pullback, so the character exponent has positive sign. -/
theorem eval_frames_of_gauge {P : MvPolynomial (RepVar a) ℂ}
    (hP : P ∈ semiInvariants ℂ a θ) {Z Z' : Frames (a (.inr ())) ℂ}
    (U : ∀ i, Matrix (Fin (a i)) (Fin (a i)) ℂ) (hu : ∀ i, (U i).det ≠ 0)
    (h : ∀ (i j : ThreeArm W) (e : i ⟶ j),
      block a Z (threeArmArrowLabel ⟨i, j, e⟩).1 (a i) j * U i =
        U j * block a Z' (threeArmArrowLabel ⟨i, j, e⟩).1 (a i) j) :
    eval (coords a Z') P = (∏ i, (U i).det ^ θ i) * eval (coords a Z) P := by
  exact eval_coords_of_gauge hP U hu h

/-- Lift changes of frame through the prefix identities. The internal
matrices can depend on the arm, position and rank. -/
theorem eval_frames_of_lift {P : MvPolynomial (RepVar a) ℂ}
    (hP : P ∈ semiInvariants ℂ a θ) {Z Z' : Frames (a (.inr ())) ℂ}
    (U : Fin 3 → ℕ → (m : ℕ) → Matrix (Fin m) (Fin m) ℂ)
    (L : Matrix (Fin (a (.inr ()))) (Fin (a (.inr ()))) ℂ)
    (hu : ∀ h j m, (U h j m).det ≠ 0) (hl : L.det ≠ 0)
    (hint : ∀ (h : Fin 3) (j : Fin W), ∀ (k : Fin W), j.val + 1 = k.val →
      prefixId (a (.inl (h, k))) (a (.inl (h, j))) * U h j (a (.inl (h, j))) =
        U h k (a (.inl (h, k))) * prefixId (a (.inl (h, k))) (a (.inl (h, j))))
    (hend : ∀ (h : Fin 3) (j : Fin W), j.val + 1 = W →
      prefixId (a (.inr ())) (a (.inl (h, j))) * U h j (a (.inl (h, j))) =
        U h W (a (.inr ())) * prefixId (a (.inr ())) (a (.inl (h, j))))
    (hz : ∀ h, Z h * U h W (a (.inr ())) = L * Z' h) :
    eval (coords a Z') P = ((∏ h : Fin 3, ∏ j : Fin W,
      (U h j (a (.inl (h, j)))).det ^ θ (.inl (h, j))) *
        L.det ^ θ (.inr ())) * eval (coords a Z) P := by
  let G : ∀ i, Matrix (Fin (a i)) (Fin (a i)) ℂ
    | .inl (h, j) => U h j (a (.inl (h, j)))
    | .inr _ => L
  have hg (i) : (G i).det ≠ 0 := by
    rcases i with ⟨h, j⟩ | ⟨⟩
    · exact hu _ _ _
    exact hl
  have he (i j : ThreeArm W) (e : i ⟶ j) :
      block a Z (threeArmArrowLabel ⟨i, j, e⟩).1 (a i) j * G i =
        G j * block a Z' (threeArmArrowLabel ⟨i, j, e⟩).1 (a i) j := by
    rcases i with ⟨h, t⟩ | ⟨⟩
    · rcases j with ⟨h', k⟩ | ⟨⟩
      · obtain ⟨rfl, hk⟩ := e.down
        exact hint h t k hk
      have ht : t.val + 1 = W := e.down
      change Z h * prefixId _ _ * U h t _ = L * (Z' h * prefixId _ _)
      rw [Matrix.mul_assoc, hend h t ht, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]
    cases j <;> exact e.down.elim
  rw [eval_frames_of_gauge hP G hg he, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Fintype.prod_unique (fun u : Unit => (G (.inr u)).det ^ θ (.inr u))]

end StretchedLRFiniteness.Skeleton.ArmSlice
