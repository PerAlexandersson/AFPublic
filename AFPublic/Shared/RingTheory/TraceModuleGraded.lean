/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-!
# Nilpotent directions of a filtration

For Lemma 9.2 (`lem:symbol`) we need only operators of degrees zero and one.
We act on the product of successive quotients. Nilpotence means that a fixed
power saves one step, uniformly in the starting degree.
-/

public section

noncomputable section

namespace DifferentialModule

/-- If `[X,Y]` commutes with `Y`, nilpotence passes from `Y` to `[X,Y]`.
Sandwich the commutator with equal powers of `Z = [X,Y]`. -/
theorem nilpotent_commutator {R : Type*} [Ring R] [HasUniqueDiv R]
    (X Y Z : R) (he : X * Y - Y * X = Z) (hc : Commute Y Z)
    (hy : IsNilpotent Y) : IsNilpotent Z := by
  have formula (n : ℕ) :
      X * Y ^ (n + 1) - Y ^ (n + 1) * X = (n + 1) • (Y ^ n * Z) := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [pow_succ Y (n + 1)]
      calc
        _ = (X * Y ^ (n + 1) - Y ^ (n + 1) * X) * Y +
            Y ^ (n + 1) * (X * Y - Y * X) := by noncomm_ring
        _ = _ := by
          rw [ih, he, smul_mul_assoc, mul_assoc (Y ^ n), ← hc.eq, ← mul_assoc,
            ← pow_succ, succ_nsmul _ (n + 1)]
  obtain ⟨n, hn⟩ := hy
  suffices ∀ b : ℕ, Y ^ n * Z ^ b = 0 → IsNilpotent Z from this 0 (by rw [hn, zero_mul])
  clear hn
  induction n with
  | zero => exact fun b hb ↦ ⟨b, by simpa using hb⟩
  | succ n ih =>
    intro b hb
    have hz : Z ^ b * Y ^ (n + 1) = 0 := ((hc.pow_pow _ _).eq.symm.trans hb)
    have h := congrArg (fun t ↦ Z ^ b * t * Z ^ b) (formula n)
    rw [mul_sub, sub_mul, ← mul_assoc _ _ X, hz, zero_mul, zero_mul, mul_assoc,
      mul_assoc, hb, mul_zero, mul_zero, sub_zero, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc, (hc.pow_pow _ _).eq.symm, mul_assoc, mul_assoc,
      ← pow_succ', ← pow_add] at h
    exact ih _ ((nsmul_right_injective (Nat.succ_ne_zero n)) (h.symm.trans (smul_zero _).symm))

namespace OrderFiltration

theorem end_mul {E : Type*} [AddCommGroup E] (f g : AddMonoid.End E) (x : E) :
    (f * g) x = f (g x) := rfl

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- An additive operator of order at most `k` for `F`. -/
@[expose] def Raises (F : ℕ → Submodule K E) (k : ℕ) (X : AddMonoid.End E) : Prop :=
  ∀ d v, v ∈ F d → X v ∈ F (d + k)

/-- A fixed power saves one step on all positive levels. -/
@[expose] def Slow (F : ℕ → Submodule K E) (X : AddMonoid.End E) : Prop :=
  ∃ k : ℕ, ∀ d v, v ∈ F (d + 1) → (X ^ k) v ∈ F (d + k)

variable (F : ℕ → Submodule K E)

private abbrev Seq := ∀ d : ℕ, F (d + 1)

private def lower : Submodule K (Seq F) where
  carrier := {s | ∀ d, (s d).val ∈ F d}
  zero_mem' d := (F d).zero_mem
  add_mem' hu hv d := (F d).add_mem (hu d) (hv d)
  smul_mem' c _ hu d := (F d).smul_mem c (hu d)

private abbrev Gr := Seq F ⧸ lower F

private def shift (X : AddMonoid.End E) (h : Raises F 1 X) : AddMonoid.End (Seq F) where
  toFun s := fun
    | 0 => 0
    | d + 1 => ⟨X (s d), h _ _ (s d).property⟩
  map_zero' := by ext (_ | d) <;> simp
  map_add' s t := by ext (_ | d) <;> simp

private def sym (X : AddMonoid.End E) (h : Raises F 1 X) : AddMonoid.End (Gr F) :=
  QuotientAddGroup.map (lower F).toAddSubgroup (lower F).toAddSubgroup (shift F X h)
    (fun s hs ↦ show ∀ d, ((shift F X h s) d).val ∈ F d from fun
      | 0 => (F 0).zero_mem
      | d + 1 => h _ _ (hs d))

private def act (X : AddMonoid.End E) (h : Raises F 0 X) : AddMonoid.End (Seq F) where
  toFun s d := ⟨X (s d), h _ _ (s d).property⟩
  map_zero' := by ext; simp
  map_add' s t := by ext; simp

private def diag (X : AddMonoid.End E) (h : Raises F 0 X) : AddMonoid.End (Gr F) :=
  QuotientAddGroup.map (lower F).toAddSubgroup (lower F).toAddSubgroup (act F X h)
    (fun s hs ↦ show ∀ d, ((act F X h s) d).val ∈ F d from fun d ↦ h _ _ (hs d))

private theorem slow_iff (X : AddMonoid.End E) (h : Raises F 1 X) :
    Slow F X ↔ IsNilpotent (sym F X h) := by
  have power (k : ℕ) (s : Seq F) :
      (sym F X h ^ k) ((lower F).mkQ s) = (lower F).mkQ ((shift F X h ^ k) s) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', end_mul, ih]; rfl
  have value (k d : ℕ) (s : Seq F) :
      (((shift F X h ^ k) s) (d + k)).val = (X ^ k) (s d) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact congrArg X ih
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    ext z
    obtain ⟨s, rfl⟩ := (lower F).mkQ_surjective z
    rw [power]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    intro n
    by_cases hn : k ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [value]
      exact hk _ _ (s d).property
    · suffices ∀ j r : ℕ, r < j → (((shift F X h ^ j) s) r).val = 0 by
        rw [this k n (by lia)]
        exact (F n).zero_mem
      intro j
      induction j with
      | zero => intro r hr; lia
      | succ j ih =>
        rw [pow_succ']
        rintro (_ | r) hr
        · rfl
        · exact (congrArg X (ih r (by lia))).trans (map_zero X)
  · rintro ⟨k, hk⟩
    refine ⟨k, fun d v hv ↦ ?_⟩
    let s : Seq F := Pi.single d ⟨v, hv⟩
    have hs : (shift F X h ^ k) s ∈ lower F :=
      (Submodule.Quotient.mk_eq_zero _).mp ((power k s).symm.trans (by rw [hk]; rfl))
    have hh := hs (d + k)
    rw [value] at hh
    simpa [s] using hh

variable {F} {X Y Z : AddMonoid.End E}

private theorem sym_commute (hx : Raises F 1 X) (hy : Raises F 1 Y)
    (hc : Raises F 1 (X * Y - Y * X)) : Commute (sym F X hx) (sym F Y hy) := by
  unfold Commute SemiconjBy
  ext z
  obtain ⟨s, rfl⟩ := (lower F).mkQ_surjective z
  change (lower F).mkQ (shift F X hx (shift F Y hy s)) =
    (lower F).mkQ (shift F Y hy (shift F X hx s))
  rw [← sub_eq_zero, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rintro (_ | _ | d)
  · exact (F 0).sub_mem (F 0).zero_mem (F 0).zero_mem
  · change X 0 - Y 0 ∈ F 1
    simp
  · exact hc _ _ (s d).property

theorem Slow.add (hx : Raises F 1 X) (hy : Raises F 1 Y)
    (hc : Raises F 1 (X * Y - Y * X)) (sx : Slow F X) (sy : Slow F Y) :
    Slow F (X + Y) := by
  have ha : Raises F 1 (X + Y) := fun d v h ↦ (F _).add_mem (hx d v h) (hy d v h)
  rw [slow_iff F _ ha]
  have e : sym F (X + Y) ha = sym F X hx + sym F Y hy := by
    ext z
    obtain ⟨s, rfl⟩ := (lower F).mkQ_surjective z
    change (lower F).mkQ (shift F (X + Y) ha s) =
      (lower F).mkQ (shift F X hx s) + (lower F).mkQ (shift F Y hy s)
    rw [← map_add]
    congr 1
    ext (_ | d)
    · exact (zero_add _).symm
    · rfl
  rw [e]
  exact (sym_commute hx hy hc).isNilpotent_add ((slow_iff F _ hx).mp sx)
    ((slow_iff F _ hy).mp sy)

theorem Slow.mul (hx : Raises F 0 X) (hy : Raises F 1 Y)
    (hc : Raises F 0 (X * Y - Y * X)) (sy : Slow F Y) : Slow F (X * Y) := by
  have ha : Raises F 1 (X * Y) := fun d v h ↦ hx _ _ (hy d v h)
  rw [slow_iff F _ ha]
  have e : sym F (X * Y) ha = diag F X hx * sym F Y hy := by
    ext z
    obtain ⟨s, rfl⟩ := (lower F).mkQ_surjective z
    change (lower F).mkQ (shift F (X * Y) ha s) = (lower F).mkQ (act F X hx (shift F Y hy s))
    congr 1
    ext (_ | d)
    · exact (map_zero X).symm
    · rfl
  have hcomm : Commute (diag F X hx) (sym F Y hy) := by
    unfold Commute SemiconjBy
    ext z
    obtain ⟨s, rfl⟩ := (lower F).mkQ_surjective z
    change (lower F).mkQ (act F X hx (shift F Y hy s)) =
      (lower F).mkQ (shift F Y hy (act F X hx s))
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rintro (_ | d)
    · change X 0 - 0 ∈ F 0
      simp
    · exact hc _ _ (s d).property
  rw [e]
  exact hcomm.isNilpotent_mul_left ((slow_iff F _ hy).mp sy)

/-- An operator preserving every level normalizes the slow directions. -/
theorem Slow.bracket [CharZero K] (hx : Raises F 0 X) (hy : Raises F 1 Y)
    (hz : Raises F 1 Z) (he : X * Y - Y * X = Z) (hc : Raises F 1 (Y * Z - Z * Y))
    (sy : Slow F Y) : Slow F Z := by
  rw [slow_iff F _ hz]
  have h : HasUniqueDiv (Gr F) := .of_isTorsionFree K _
  let : HasUniqueDiv (AddMonoid.End (Gr F)) := ⟨fun n hn f g he ↦ by
    ext z
    apply nsmul_right_injective hn
    simpa using DFunLike.congr_fun he z⟩
  refine nilpotent_commutator (diag F X hx) (sym F Y hy) _ ?_ (sym_commute hy hz hc)
    ((slow_iff F _ hy).mp sy)
  ext z
  obtain ⟨s, rfl⟩ := (lower F).mkQ_surjective z
  change (lower F).mkQ (act F X hx (shift F Y hy s)) -
    (lower F).mkQ (shift F Y hy (act F X hx s)) = (lower F).mkQ (shift F Z hz s)
  rw [← map_sub]
  congr 1
  ext (_ | d)
  · change X 0 - 0 = 0
    simp
  · exact DFunLike.congr_fun he (s d).val

/-- Bounded changes of filtration do not affect the saving. Both changes
cost at most `c` steps each, so we apply the power `2c+1` times. -/
theorem Slow.transfer {G : ℕ → Submodule K E} (c : ℕ)
    (h : ∀ d, G d ≤ F (d + c)) (h' : ∀ d, F d ≤ G (d + c))
    (hX : Raises F 1 X) (hx : Slow F X) : Slow G X := by
  obtain ⟨k, hk⟩ := hx
  have iter (r d : ℕ) (v) (hv : v ∈ F (d + 1)) :
      (X ^ (r * (k + 1))) v ∈ F (d + r * k + 1) := by
    induction r with
    | zero => simpa
    | succ r ih =>
      rw [Nat.succ_mul r (k + 1), add_comm _ (k + 1), pow_add, pow_succ' X k,
        end_mul, end_mul, Nat.succ_mul, ← add_assoc]
      exact hX _ _ (hk _ _ ih)
  refine ⟨(2 * c + 1) * (k + 1), fun d v hv ↦ ?_⟩
  have hh : v ∈ F (d + c + 1) := by rw [add_right_comm]; exact h _ hv
  rw [show d + (2 * c + 1) * (k + 1) = d + c + (2 * c + 1) * k + 1 + c by ring]
  exact h' _ (iter _ _ _ hh)

end OrderFiltration
end DifferentialModule
