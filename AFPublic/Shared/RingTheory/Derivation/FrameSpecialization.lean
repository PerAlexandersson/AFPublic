/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame

/-! # Specializing the pairings of compatible line frames -/

public section

namespace Derivation.LineFrame

/-- An evaluation of the self and cross pairings gives two line frames with the same pairings
as the evaluated products. -/
theorem frame_specialization {E : Type} [Field E] {G H : LineFrame E} {R : Subring E}
    (g : G.Compatible G R) (h : H.Compatible H R) (c : G.Compatible H R) (f : R →+* E) :
    ∃ (A B : LineFrame E) (e : Fin A.n ≃ Fin G.n) (d : Fin B.n ≃ Fin H.n),
      (∀ i j, A.z i * A.w j = f ⟨_, g.1 (e i) (e j)⟩) ∧
      (∀ i j, B.z i * B.w j = f ⟨_, h.1 (d i) (d j)⟩) ∧
      (∀ i j, A.z i * B.w j = f ⟨_, c.1 (e i) (d j)⟩) ∧
      (∀ j i, B.z j * A.w i = f ⟨_, c.2 (d j) (e i)⟩) := by
  have hsum (Q : LineFrame E) (q : Q.Compatible Q R) :
      (∑ i, f (⟨_, q.1 i i⟩ : R)) = 1 := by
    rw [← map_sum, ← map_one f]
    apply congrArg f
    apply Subtype.ext
    change R.subtype (∑ i, (⟨_, q.1 i i⟩ : R)) = 1
    rw [map_sum]
    calc
      _ = ∑ i, Q.w i * Q.z i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = 1 := Q.unit
  have hg : (∑ i, f (⟨_, g.1 i i⟩ : R)) ≠ 0 := by
    rw [hsum G g]
    exact one_ne_zero
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  let s : R := ⟨_, g.1 p p⟩
  have hs : f s ≠ 0 := hp
  have hpair {z w : E} (hz : z * G.w p ∈ R) (hw : G.z p * w ∈ R) (hzw : z * w ∈ R) :
      f ⟨_, hz⟩ / f s * f ⟨_, hw⟩ = f ⟨_, hzw⟩ := by
    rw [div_mul_eq_mul_div, div_eq_iff hs, ← map_mul, ← map_mul]
    apply congrArg f
    apply Subtype.ext
    change (z * G.w p) * (G.z p * w) = (z * w) * (G.z p * G.w p)
    ac_rfl
  let wG (i : Fin G.n) := f ⟨_, g.1 p i⟩
  let zG (i : Fin G.n) := f ⟨_, g.1 i p⟩ / f s
  let wH (i : Fin H.n) := f ⟨_, c.1 p i⟩
  let zH (i : Fin H.n) := f ⟨_, c.2 i p⟩ / f s
  have hGG (i j : Fin G.n) : zG i * wG j = f ⟨_, g.1 i j⟩ :=
    hpair (g.1 i p) (g.1 p j) (g.1 i j)
  have hHH (i j : Fin H.n) : zH i * wH j = f ⟨_, h.1 i j⟩ :=
    hpair (c.2 i p) (c.1 p j) (h.1 i j)
  let A : LineFrame E :=
    ⟨G.n, wG, zG, by
      calc
        _ = ∑ i, f (⟨_, g.1 i i⟩ : R) :=
          Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans (hGG i i)
        _ = 1 := hsum G g⟩
  let B : LineFrame E :=
    ⟨H.n, wH, zH, by
      calc
        _ = ∑ i, f (⟨_, h.1 i i⟩ : R) :=
          Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans (hHH i i)
        _ = 1 := hsum H h⟩
  exact ⟨A, B, Equiv.refl _, Equiv.refl _, hGG, hHH,
    fun i j ↦ hpair (g.1 i p) (c.1 p j) (c.1 i j),
    fun j i ↦ hpair (c.2 j p) (g.1 p i) (c.2 j i)⟩

end Derivation.LineFrame
