/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import AFPublic.Shared.RingTheory.Derivation.SectionAction
import AFPublic.Shared.RingTheory.Derivation.StableIdeal
import AFPublic.Shared.RingTheory.CurveSections.FrameModule
import AFPublic.Shared.RingTheory.CurveSections.DiagonalEvaluation
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Evaluation at the mark and at moving points

A nonzero space of sections vanishing at some points of a curve cannot also vanish at
the next point if a connection fixes the earlier points and moves the next one. The
dual coordinates of these sections generate a stable ideal, and a derivation of a
rational algebra preserves the minimal primes over a stable ideal. -/

public section

namespace Derivation.LineFrame

variable {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
  {U : Subalgebra K E} {G : LineFrame E}

/-- If sections vanishing at one point stay sections under the connection, the
ideal of their dual coordinates is stable. On a curve this forces the derivation to
preserve the maximal ideal of the point. -/
theorem vanishing_eq_zero [Ring.DimensionLEOne U] (g : G.Compatible G U.toSubring)
    {T : Set E} (hT : ∀ s ∈ T, ∀ i, G.z i * s ∈ U)
    {Y : Derivation ℤ E E} (hY : ∀ z ∈ U, Y z ∈ U) {c : E} (hc : c - G.theta Y ∈ U)
    (hTY : ∀ s ∈ T, Y s - c * s ∈ T) (p : U →ₐ[K] K)
    (hp : ∀ s (hs : s ∈ T) i, p ⟨_, hT s hs i⟩ = 0) (π : U) (hπ : p π = 0)
    (hYπ : p ⟨Y π, hY _ π.property⟩ ≠ 0) : ∀ s ∈ T, s = 0 := by
  by_contra! hne
  obtain ⟨s₀, hs₀, hs₀'⟩ := hne
  let : Algebra ℚ U := ((algebraMap K U).comp (algebraMap ℚ K)).toAlgebra
  let D : Derivation ℤ U U :=
    { toFun := fun a ↦ ⟨Y a, hY _ a.property⟩
      map_add' := fun a b ↦ Subtype.ext (Y.map_add a b)
      map_smul' := fun n a ↦ Subtype.ext (by simp)
      map_one_eq_zero' := Subtype.ext Y.map_one_eq_zero
      leibniz' := fun a b ↦ Subtype.ext (by simp [Y.leibniz]) }
  let I : Ideal U := Ideal.span {a | ∃ s ∈ T, ∃ i, (a : E) = G.z i * s}
  have hgen {s} (hs : s ∈ T) (i) : (⟨_, hT s hs i⟩ : U) ∈ I :=
    Ideal.subset_span ⟨s, hs, i, rfl⟩
  have hI : I ≠ ⊥ := fun h ↦ hs₀' <| by
    rw [← G.frame_sum s₀]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := (Submodule.eq_bot_iff I).mp h _ (hgen hs₀ i)
    rw [show G.z i * s₀ = 0 from congrArg Subtype.val this, mul_zero]
  have hle : I ≤ RingHom.ker p := by
    refine Ideal.span_le.mpr fun a ⟨s, hs, i, ha⟩ ↦ ?_
    obtain rfl : a = ⟨_, hT s hs i⟩ := Subtype.ext ha
    exact hp s hs i
  have hstable : ∀ a ∈ I, D a ∈ I := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨s, hs, i, ha⟩ := ha
      have hw (k) : (Y (G.z i) + c * G.z i) * G.w k ∈ U := by
        have h₁ := hY _ (g.1 i k)
        have h₂ := section_action g hY hc (fun l ↦ g.1 l k) i
        convert U.sub_mem h₁ h₂ using 1
        simp only [Y.leibniz, smul_eq_mul]
        ring
      have he : D a = ⟨_, hT _ (hTY s hs) i⟩ +
          ∑ k, (⟨_, hw k⟩ : U) * ⟨_, hT s hs k⟩ := by
        apply Subtype.ext
        push_cast
        change Y a = G.z i * (Y s - c * s) +
          ∑ k, (Y (G.z i) + c * G.z i) * G.w k * (G.z k * s)
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [G.frame_sum, ha, Y.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [he]
      exact I.add_mem (hgen (hTY s hs) i)
        (I.sum_mem fun k _ ↦ I.mul_mem_left _ (hgen hs k))
    | zero => simp
    | add a b _ _ ha hb => simpa using I.add_mem ha hb
    | smul r a _ ha =>
      rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
      exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_right _ ‹a ∈ I›)
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p.toRingHom
  have hmin := Ideal.mem_minimalPrimes_of_ne_bot hI hle
  exact hYπ (D.minimalPrime_stable I hstable hmin π hπ)

/-- The dual coordinates of a space of sections, as linear maps to the chart. -/
private def coordinate (S : Submodule K E) (hS : ∀ s ∈ S, ∀ i, G.z i * s ∈ U) (i : Fin G.n) :
    S →ₗ[K] U where
  toFun s := ⟨_, hS s s.property i⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' a b := Subtype.ext (by
    change G.z i * (a • (b : E)) = a • (G.z i * b)
    rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm])

/-- Sections vanishing at the mark and at moving points, one point at a time.
If each new point moves under a connection fixing the earlier ones, every new point
cuts the dimension by one. With one point more than the rank, only zero vanishes. -/
theorem rows_injective [Ring.DimensionLEOne U] (g : G.Compatible G U.toSubring)
    {r : ℕ} (S : Submodule K E) [FiniteDimensional K S] (hr : Module.finrank K S = r + 1)
    (hS : ∀ s ∈ S, ∀ i, G.z i * s ∈ U) (hw : ∀ i, G.w i ∈ S)
    (p : Fin (r + 1) → U →ₐ[K] K)
    (hmove : ∀ j : Fin (r + 1), 0 < j.val → ∃ (Y : Derivation ℤ E E) (c : E)
      (hY : ∀ z ∈ U, Y z ∈ U) (π : U), c - G.theta Y ∈ U ∧ (∀ s ∈ S, Y s - c * s ∈ S) ∧
      (∀ l < j, ∀ z : U, p l z = 0 → p l ⟨Y z, hY _ z.property⟩ = 0) ∧
      p j π = 0 ∧ p j ⟨Y π, hY _ π.property⟩ ≠ 0)
    (s : E) (hs : s ∈ S) (hv : ∀ l i, p l ⟨_, hS s hs i⟩ = 0) : s = 0 := by
  let T (j : ℕ) : Submodule K S :=
    ⨅ l : Fin (r + 1), ⨅ (_ : l.val ≤ j), ⨅ i,
      LinearMap.ker ((p l).toLinearMap ∘ₗ coordinate S hS i)
  have hT {j : ℕ} {x : S} : x ∈ T j ↔ ∀ l : Fin (r + 1), l.val ≤ j → ∀ i,
      p l ⟨_, hS x x.property i⟩ = 0 := by
    simp only [T, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hmono {j j'} (h : j ≤ j') : T j' ≤ T j :=
    fun x hx ↦ hT.mpr fun l hl ↦ hT.mp hx l (hl.trans h)
  have hdim : ∀ j ≤ r, Module.finrank K (T j) + j ≤ r := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨i, hi⟩ := diagonal_evaluation (p 0) g
      have hlt : T 0 < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun h ↦ hi ?_
        have hx : (⟨G.w i, hw i⟩ : S) ∈ T 0 := h ▸ Submodule.mem_top
        exact hT.mp hx 0 le_rfl i
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [finrank_top, hr] at this
      lia
    | succ j ih =>
      intro hj
      have ih := ih (by lia)
      by_cases hbot : T j = ⊥
      · have : T (j + 1) = ⊥ := eq_bot_iff.mpr ((hmono (Nat.le_succ j)).trans hbot.le)
        rw [this, finrank_bot]
        lia
      suffices hlt : T (j + 1) < T j by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        lia
      refine lt_of_le_of_ne (hmono (Nat.le_succ j)) fun heq ↦ hbot ?_
      let J : Fin (r + 1) := ⟨j + 1, by lia⟩
      obtain ⟨Y, c, hY, π, hc, hSY, hfix, hπ, hYπ⟩ := hmove J (Nat.succ_pos j)
      let A : Set E := {x | ∃ y ∈ T j, (y : E) = x}
      have hA : ∀ x ∈ A, ∀ i, G.z i * x ∈ U := by
        rintro _ ⟨y, _, rfl⟩ i
        exact hS _ y.property i
      have hzero := vanishing_eq_zero g hA hY hc ?_ (p J) ?_ π hπ hYπ
      · exact eq_bot_iff.mpr fun y hy ↦
          (Submodule.mem_bot K).mpr (Subtype.ext (hzero y ⟨y, hy, rfl⟩))
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨_, hSY _ y.property⟩, hT.mpr fun l hl i ↦ ?_, rfl⟩
        exact marked_action g hY hc (hS _ y.property) (p l).toRingHom
          (hfix l (by change l.val < j + 1; lia)) (fun i ↦ hT.mp hy l hl i) i
      · rintro _ ⟨y, hy, rfl⟩ i
        rw [← heq] at hy
        exact hT.mp hy J le_rfl i
  have h0 := hdim r le_rfl
  have hbot : T r = ⊥ := Submodule.finrank_eq_zero.mp (by lia)
  have hx : (⟨s, hs⟩ : S) ∈ T r := hT.mpr fun l _ i ↦ hv l i
  rw [hbot] at hx
  exact congrArg Subtype.val ((Submodule.mem_bot K).mp hx)

end Derivation.LineFrame
