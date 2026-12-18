/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmRestriction
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Triangular symmetries of the three-arm slice -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.ArmSlice

open LittlewoodRichardson MatrixPair Quiver.RepSpace MvPolynomial Matrix

variable {W : ℕ} {a : ThreeArm W → ℕ} {θ : ThreeArm W → ℤ}
  {P : MvPolynomial (RepVar a) ℂ}

open scoped Classical in
private def shear {i j : ℕ} (hij : i < j) (t : ℂ) (A : Prop) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ :=
  if h : A ∧ j < m then transvection ⟨i, hij.trans h.2⟩ ⟨j, h.2⟩ t else 1

private theorem det_shear {i j : ℕ} (hij : i < j) (t : ℂ) (A : Prop) (m : ℕ) :
    (shear hij t A m).det = 1 := by
  unfold shear
  split
  · exact det_transvection_of_ne _ _ (by simp [Fin.ext_iff, hij.ne]) _
  exact det_one

private theorem shear_prefix {i j : ℕ} (hij : i < j) (t : ℂ) {A B : Prop} {m n : ℕ}
    (h : A ↔ B ∧ j < n) (hb : B → j < m) :
    prefixId m n * shear hij t A n = shear hij t B m * prefixId m n := by
  classical
  by_cases hB : B
  · have hm := hb hB
    rw [shear, shear, dite_eq_left (show B ∧ j < m from ⟨hB, hm⟩)]
    ext p q
    by_cases hn : j < n
    · rw [dite_eq_left ⟨h.mpr ⟨hB, hn⟩, hn⟩]
      by_cases hp : p = (⟨i, hij.trans hm⟩ : Fin m) <;>
        by_cases hq : q = (⟨j, hn⟩ : Fin n)
      · subst p q
        simp [prefixId]
      · subst p
        rw [mul_transvection_apply_of_ne _ _ _ _ hq, transvection_mul_apply_same]
        simp [prefixId, Ne.symm (mt Fin.ext hq)]
      · subst q
        rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ hp]
        simp [prefixId, mt Fin.ext hp]
      rw [mul_transvection_apply_of_ne _ _ _ _ hq, transvection_mul_apply_of_ne _ _ _ _ hp]
    rw [dite_eq_right (by tauto), Matrix.mul_one]
    by_cases hp : p = (⟨i, hij.trans hm⟩ : Fin m)
    · subst p
      rw [transvection_mul_apply_same]
      simp [prefixId, show j ≠ q.val by lia]
    rw [transvection_mul_apply_of_ne _ _ _ _ hp]
  have hA : ¬A := fun ha => hB (h.mp ha).1
  simp [shear, hA, hB]

/-- A right transvection of one frame, optionally compensated by a
common determinant-one action at the center, leaves the values unchanged. -/
theorem eval_shear (hP : P ∈ semiInvariants ℂ a θ)
    (g : Fin 3) {i j : Fin (a (.inr ()))} (hij : i < j) (t : ℂ)
    (L : Matrix (Fin (a (.inr ()))) (Fin (a (.inr ()))) ℂ) (hl : L.det = 1)
    {Z Z' : Frames (a (.inr ())) ℂ}
    (hz : Z g * transvection i j t = L * Z' g)
    (ho : ∀ h, h ≠ g → Z h = L * Z' h) :
    eval (coords a Z') P = eval (coords a Z) P := by
  classical
  let active (h : Fin 3) (p : ℕ) := h = g ∧
    ∀ q : Fin W, p ≤ q.val → j.val < a (.inl (h, q))
  let U := fun h p => shear (show i.val < j.val from hij) t (active h p)
  have he (h : Fin 3) (p : Fin W) :
      active h p.val ↔ active h (p.val + 1) ∧ j.val < a (.inl (h, p)) := by
    refine ⟨fun H => ⟨⟨H.1, fun q hq => H.2 q (by lia)⟩, H.2 p le_rfl⟩, ?_⟩
    rintro ⟨⟨hg, H⟩, hj⟩
    refine ⟨hg, fun q hq => ?_⟩
    rcases hq.eq_or_lt with h | h
    · rwa [← Fin.ext h]
    exact H q h
  have ht (h) : active h W ↔ h = g :=
    ⟨And.left, fun he => ⟨he, fun q hq => False.elim (q.isLt.not_ge hq)⟩⟩
  have hU (h p m) : (U h p m).det ≠ 0 := by simp [U, det_shear]
  rw [eval_frames_of_lift (Z := Z) hP U L hU (by simp [hl])]
  · simp [U, det_shear, hl]
  · intro h p q hpq
    apply shear_prefix
    · rw [← hpq]
      exact he h p
    exact fun H => H.2 q le_rfl
  · intro h p hp
    apply shear_prefix
    · simpa only [hp] using he h p
    exact fun _ => j.isLt
  intro h
  by_cases hh : h = g
  · subst h
    rw [show U g W (a (.inr ())) = transvection i j t by
      unfold U shear
      rw [dite_eq_left ⟨(ht _).mpr rfl, j.isLt⟩]]
    exact hz
  simpa [U, shear, ht, hh] using ho h hh

theorem shear_left (hP : P ∈ semiInvariants ℂ a θ)
    {i j : Fin (a (.inr ()))} (hij : i < j) :
    (restrict a P).ShearInvariant (entry (left i)) (entry (left j)) := by
  intro z w t hw ho
  rw [eval_restrict, eval_restrict]
  apply eval_shear hP 0 hij t 1 det_one
  · rw [Matrix.one_mul]
    ext p q
    by_cases h : q = j
    · subst q
      rw [mul_transvection_apply_same]
      simpa [frames, add_comm] using (hw p).symm
    rw [mul_transvection_apply_of_ne _ _ _ _ h]
    simpa [frames] using (ho (entry (left q) p)
      (by simp [Set.mem_range, entry, left, Ne.symm h])).symm
  intro k hk
  rw [Matrix.one_mul]
  ext p q
  fin_cases k
  · exact (hk rfl).elim
  · simpa [frames] using (ho (entry (right q) p) (by simp [Set.mem_range, entry, left, right])).symm
  simp [frames]

theorem shear_right (hP : P ∈ semiInvariants ℂ a θ)
    {i j : Fin (a (.inr ()))} (hij : i < j) :
    (restrict a P).ShearInvariant (entry (right i)) (entry (right j)) := by
  intro z w t hw ho
  rw [eval_restrict, eval_restrict]
  apply eval_shear hP 1 hij t 1 det_one
  · rw [Matrix.one_mul]
    ext p q
    by_cases h : q = j
    · subst q
      rw [mul_transvection_apply_same]
      simpa [frames, add_comm] using (hw p).symm
    rw [mul_transvection_apply_of_ne _ _ _ _ h]
    simpa [frames] using (ho (entry (right q) p)
      (by simp [Set.mem_range, entry, right, Ne.symm h])).symm
  intro k hk
  rw [Matrix.one_mul]
  ext p q
  fin_cases k
  · simpa [frames] using (ho (entry (left q) p) (by simp [Set.mem_range, entry, left, right])).symm
  · exact (hk rfl).elim
  simp [frames]

theorem shear_rows (hP : P ∈ semiInvariants ℂ a θ)
    {i j : Fin (a (.inr ()))} (hij : i < j) :
    (restrict a P).ShearInvariant (fun z => entry z i) (fun z => entry z j) := by
  intro z w t hw ho
  have hr : j.rev < i.rev := by simp [Fin.lt_def, Fin.val_rev]; lia
  rw [eval_restrict, eval_restrict]
  apply eval_shear hP 2 hr (-t) (transvection j i (-t))
    (det_transvection_of_ne _ _ hij.ne' _)
  · ext p q
    by_cases hp : p = j <;> by_cases hq : q = i.rev
    · subst p q
      rw [mul_transvection_apply_same, transvection_mul_apply_same]
      simp [frames]
    · subst p
      rw [mul_transvection_apply_of_ne _ _ _ _ hq, transvection_mul_apply_same]
      have h : i ≠ q.rev := fun he => hq (by rw [he, Fin.rev_rev])
      simp [frames, h]
    · subst q
      rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [frames, hp]
    rw [mul_transvection_apply_of_ne _ _ _ _ hq, transvection_mul_apply_of_ne _ _ _ _ hp]
    simp [frames]
  intro k hk
  have he (c : Col (a (.inr ()))) (p : Fin (a (.inr ()))) (hp : p ≠ j) :
      w (entry c p) = z (entry c p) :=
    ho _ (by simp [Set.mem_range, entry, hp.symm])
  ext p q
  by_cases hp : p = j
  · subst p
    rw [transvection_mul_apply_same]
    fin_cases k
    · simp [frames, hw, he _ i hij.ne]
    · simp [frames, hw, he _ i hij.ne]
    exact (hk rfl).elim
  rw [transvection_mul_apply_of_ne _ _ _ _ hp]
  fin_cases k <;> simp [frames, he _ p hp]

/-- All three triangular symmetries hold on the actual restriction. -/
theorem triangular (hP : P ∈ semiInvariants ℂ a θ) : Triangular (restrict a P) :=
  ⟨fun _ _ => shear_rows hP, fun _ _ => shear_left hP, fun _ _ => shear_right hP⟩

end StretchedLRFiniteness.Skeleton.ArmSlice
