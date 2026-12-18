/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmRestriction
import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArmMonotone
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Surjectivity of the orbit differential on three separate arms -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.ArmSlice

open Quiver Quiver.RepSpace Matrix

variable {W : ℕ} (a : ThreeArm W → ℕ)

/-- Independent gauges along the three arms, including separate copies
of the center. Only the matching arm is read at a noncentral vertex. -/
abbrev Operators := ∀ (_ : Fin 3) (v : ThreeArm W), Matrix (Fin (a v)) (Fin (a v)) ℂ

/-- Prefix identities on all arrows. -/
@[expose] def origin (x : RepVar a) : ℂ :=
  prefixId (a x.1.2.1) (a x.1.1) x.2.1 x.2.2

/-- Intertwining equations for a fixed family of arrows and the
rectangular identity chain. -/
@[expose] def equations (y : RepVar a → ℂ) : Operators a →ₗ[ℂ] RepVar a → ℂ where
  toFun G x :=
    let h := (threeArmArrowLabel x.1).1
    (G h x.1.2.1 * prefixId (R := ℂ) (a x.1.2.1) (a x.1.1) -
      arrow a y x.1.1 x.1.2.1 x.1.2.2 * G h x.1.1) x.2.1 x.2.2
  map_add' G H := by
    funext x
    simp [Matrix.add_mul, Matrix.mul_add]
    ring
  map_smul' t G := by
    funext x
    simp [Matrix.smul_mul, Matrix.mul_smul, mul_sub]

private theorem matrix_step {m n : ℕ} (A B : ℕ → ℕ → ℂ) (p : Fin m) (q : Fin n) :
    ((Matrix.of fun i j : Fin m => B i j) * prefixId (R := ℂ) m n -
      prefixId (R := ℂ) m n * (Matrix.of fun i j : Fin n => A i j)) p q =
    (if q.val < m then B p q else 0) - (if p.val < n then A p q else 0) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · by_cases h : q.val < m
    · rw [Finset.sum_eq_single_of_mem (⟨q.val, h⟩ : Fin m) (Finset.mem_univ _)]
      · simp [prefixId, h]
      intro i _ hi
      simp [prefixId, mt Fin.ext hi]
    rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => by simp [prefixId, show i.val ≠ q.val by lia]
  by_cases h : p.val < n
  · rw [Finset.sum_eq_single_of_mem (⟨p.val, h⟩ : Fin n) (Finset.mem_univ _)]
    · simp [prefixId, h]
    intro i _ hi
    simp [prefixId, Ne.symm (mt Fin.ext hi)]
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun i _ => by simp [prefixId, show p.val ≠ i.val by lia]

private theorem solve (rank : ℕ → ℕ) (y : ℕ → ℂ) (p q : ℕ) :
    ∃ g : ℕ → ℂ, ∀ t < W, p < rank (t + 1) → q < rank t →
      (if q < rank (t + 1) then g (t + 1) else 0) -
        (if p < rank t then g t else 0) = y t := by
  rcases le_total q p with h | h
  · let g : ℕ → ℂ := Nat.rec 0 fun t v => y t + if p < rank t then v else 0
    refine ⟨g, ?_⟩
    intro t _ hp _
    rw [ite_eq_left (h.trans_lt hp)]
    exact add_sub_cancel_right (y t) _
  let f : ℕ → ℂ := Nat.rec 0 fun t v => (if q < rank (W - t) then v else 0) - y (W - t - 1)
  refine ⟨fun t => f (W - t), ?_⟩
  intro t ht _ hq
  have he : f (W - t) = (if q < rank (t + 1) then f (W - (t + 1)) else 0) - y t := by
    have H (k : ℕ) : f (k + 1) = (if q < rank (W - k) then f k else 0) - y (W - k - 1) := rfl
    have := H (W - (t + 1))
    rwa [show W - (t + 1) + 1 = W - t by lia, show W - (W - (t + 1)) = t + 1 by lia,
      Nat.add_sub_cancel] at this
  dsimp only
  rw [ite_eq_left (h.trans_lt hq), he, sub_sub_cancel]

private def key (x : RepVar a) : Fin 3 × ℕ × ℕ × ℕ :=
  ((threeArmArrowLabel x.1).1, (threeArmArrowLabel x.1).2.val, x.2.1.val, x.2.2.val)

private theorem key_injective : Function.Injective (key a) := by
  rintro ⟨e, p, q⟩ ⟨f, u, v⟩ he
  simp only [key, Prod.mk.injEq] at he
  have hef := threeArmArrowLabel_injective (Prod.ext he.1 (Fin.ext he.2.1))
  subst f
  rw [Fin.ext he.2.2.1, Fin.ext he.2.2.2]

private def pos : ThreeArm W → ℕ
  | .inl (_, j) => j.val
  | .inr _ => W

private def node (h : Fin 3) (t : ℕ) : ThreeArm W :=
  if ht : t < W then .inl (h, ⟨t, ht⟩) else .inr ()

private theorem node_target {h : Fin 3} {j : Fin W} {v : ThreeArm W}
    (e : Sum.inl (h, j) ⟶ v) : node h (j.val + 1) = v ∧ pos v = j.val + 1 := by
  rcases v with ⟨g, k⟩ | ⟨⟩
  · obtain ⟨rfl, hk⟩ := e.down
    simp [pos, node, hk, k.isLt]
  have hk : j.val + 1 = W := e.down
  simp [node, pos, hk]

/-- Every arrow direction occurs as an infinitesimal gauge direction
when the three copies of the central vertex are independent. -/
theorem equations_surjective : Function.Surjective (equations a (origin a)) := by
  intro y
  let Y := Function.extend (key a) y 0
  choose g hg using fun (h : Fin 3) (p q : ℕ) =>
    solve (W := W) (fun t => a (node h t)) (fun t => Y (h, t, p, q)) p q
  let G : Operators a := fun h v => Matrix.of fun p q => g h p q (pos v)
  refine ⟨G, ?_⟩
  funext x
  rcases x with ⟨⟨⟨h, j⟩ | ⟨⟩, v, e⟩, p, q⟩
  · obtain ⟨hv, ht⟩ := node_target e
    have H := hg h p q j.val j.isLt (by rw [hv]; exact p.isLt)
      (by simp [node, j.isLt])
    rw [hv, show node h j.val = Sum.inl (h, j) by simp [node, j.isLt]] at H
    change ((G h v * prefixId (R := ℂ) (a v) (a (.inl (h, j))) -
      prefixId (R := ℂ) (a v) (a (.inl (h, j))) * G h (.inl (h, j))) p q) = _
    rw [show G h v = Matrix.of (fun r s : Fin (a v) => g h r s (j.val + 1)) by
      unfold G; rw [ht]]
    refine (matrix_step (fun b c => g h b c j.val) (fun b c => g h b c (j.val + 1)) p q).trans ?_
    exact H.trans ((key_injective a).extend_apply y 0 ⟨⟨.inl (h, j), v, e⟩, p, q⟩)
  cases v <;> exact e.down.elim

theorem equations_one : equations a (origin a) 1 = 0 := by
  funext x
  simp [equations, show ∀ i j (e : i ⟶ j), arrow a (origin a) i j e =
    prefixId (a j) (a i) from fun _ _ _ => rfl]

theorem equations_pencil (y : RepVar a → ℂ) (t : ℂ) :
    equations a (origin a + t • y) =
      equations a (origin a) + t • (equations a y - equations a 0) := by
  have he (i j : ThreeArm W) (e : i ⟶ j) :
      arrow a (origin a + t • y) i j e = arrow a (origin a) i j e + t • arrow a y i j e := rfl
  have hz (i j : ThreeArm W) (e : i ⟶ j) : arrow a 0 i j e = 0 := rfl
  apply LinearMap.ext
  intro G
  funext x
  simp only [equations, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    he, hz, Matrix.zero_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

end StretchedLRFiniteness.Skeleton.ArmSlice
