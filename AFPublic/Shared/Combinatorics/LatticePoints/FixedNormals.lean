/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.CutSet
public import AFPublic.Shared.Combinatorics.LatticePoints.RationalPolytope
public import AFPublic.Shared.Combinatorics.LatticePoints.RoundingCount
import AFPublic.Shared.Combinatorics.LatticePoints.SimultaneousRounding
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Finiteness for fixed integral normals

## Main declarations

* `LatticeCount.isBoxBounded_polyhedron_of_finite_intPoints`: a rational polyhedron
  containing the origin is bounded if it has finitely many integral points.
* `LatticeCount.finite_polyhedra_fixed_normals`: finiteness with nonnegative bounds.
* `LatticeCount.exists_finite_translates_fixed_normals`: finiteness up to integral translation.
* `LatticeCount.finite_cutSets`: finiteness for small cut systems.
-/

public section

namespace LatticeCount

variable {n d : ℕ}

private theorem finite_intPoints_of_box {Q : Set (Fin d → ℚ)} (hQ : IsBoxBounded Q) :
    (intPoints Q).Finite := by
  obtain ⟨B, hB⟩ := hQ
  have hbox : (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-⌈B⌉) ⌈B⌉)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hbox.subset fun z hz j _ ↦ Set.mem_Icc.2 ?_
  exact_mod_cast abs_le.mp ((hB _ hz j).trans (Int.le_ceil B))

/-- The box bound is linear in the number of integral points. Round a multiple
of a scaled point so that the first `k` multiples of the rounding are feasible.
See `prop:compression` in the LR guide. -/
theorem abs_lt_of_small_system {T : Set ((Fin d → ℤ) × ℤ)} {L k : ℕ}
    (hT : IsSmallSystem L T) (hf : (intPoints (cutSet T)).Finite)
    (hk : (intPoints (cutSet T)).ncard ≤ k) (x : Fin d → ℚ) (hx : x ∈ cutSet T)
    (j : Fin d) : |x j| < (2 * k * (2 * d * L + 1) ^ d : ℕ) := by
  let B := (2 * d * L + 1) ^ d
  let R := 2 * k * B
  have hk' : 0 < k := by
    refine lt_of_lt_of_le (Set.ncard_pos hf |>.mpr ⟨0, ?_⟩) hk
    intro t ht
    simpa using (show (0 : ℚ) ≤ t.2 by exact_mod_cast (hT _ ht).2)
  have hr : 0 < (R : ℚ) := by dsimp [R, B]; positivity
  obtain ⟨q, hq, hb, z, hz, he⟩ := exists_rounding (fun i ↦ x i / R) L
  have feasible (l : ℕ) (hl : l ≤ k) : (l : ℤ) • z ∈ intPoints (cutSet T) := by
    rintro ⟨a, b⟩ ht
    obtain ⟨ha, hp⟩ := hT _ ht
    have hp' : (0 : ℚ) ≤ b := by exact_mod_cast hp
    have hh := he a ha
    simp only [← mul_div_assoc, ← Finset.sum_div] at hh
    change ∑ i, (a i : ℚ) * (((l : ℤ) • z) i : ℤ) ≤ b
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_left_comm (a _ : ℚ) (l : ℚ), ← Finset.mul_sum]
    let w := ∑ i, a i * z i
    have hw : (w : ℚ) = ∑ i, (a i : ℚ) * z i := by simp [w]
    rw [← hw]
    by_cases hw' : w ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (show (w : ℚ) ≤ 0 by exact_mod_cast hw')).trans hp'
    have hw1 : (1 : ℚ) ≤ w := by exact_mod_cast (show 1 ≤ w by lia)
    have h₁ : (w : ℚ) ≤ 2 * (q * (∑ i, (a i : ℚ) * x i) / R) := by
      grind
    have h₂ : (2 : ℚ) * l * q ≤ R := by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) hb
    calc
      _ ≤ l * (2 * (q * (∑ i, (a i : ℚ) * x i) / R)) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 2 * l * q * (∑ i, (a i : ℚ) * x i) / R := by ring
      _ ≤ b := by
        rw [div_le_iff₀ hr, mul_comm (b : ℚ)]
        exact mul_le_mul_of_nonneg_left (hx _ ht) (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right h₂ hp')
  have hz0 : z = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let _ := hf.to_subtype
    have hcard : k + 1 ≤ (intPoints (cutSet T)).ncard := by
      rw [← Nat.card_fin (k + 1), ← Nat.card_coe_set_eq]
      apply Nat.card_le_card_of_injective
        (fun l : Fin (k + 1) ↦ (⟨(l.val : ℤ) • z, feasible _ (by lia)⟩ :
          ↥(intPoints (cutSet T))))
      intro a b hab
      have heq : (a.val : ℤ) * z i = b.val * z i :=
        congrFun (congrArg Subtype.val hab) i
      exact Fin.ext (Int.ofNat_injective (mul_right_cancel₀ hi heq))
    lia
  have h := hz j
  rw [hz0, Pi.zero_apply, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos hr,
    abs_of_nonneg (Nat.cast_nonneg q), ← mul_div_assoc, div_lt_iff₀ hr, one_mul] at h
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hq)) h

/-- Bounded cut sets with small normals and a bound on the number of integral points form
a finite family. Inside the common box we may discard all sufficiently large right sides. -/
theorem finite_cutSets (d L k : ℕ) :
    {Q : Set (Fin d → ℚ) | ∃ T, IsSmallSystem L T ∧ Q = cutSet T ∧ IsBoxBounded Q ∧
      (intPoints Q).ncard ≤ k}.Finite := by
  let R := 2 * k * (2 * d * L + 1) ^ d
  let box := {x : Fin d → ℚ | ∀ j, |x j| < R}
  let U := (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-(L : ℤ)) L)) ×ˢ
    Set.Icc (0 : ℤ) ((d : ℤ) * L * R)
  have hu : U.Finite := (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  apply (hu.finite_subsets.image (fun S ↦ box ∩ cutSet S)).subset
  rintro Q ⟨T, hT, rfl, hb, hk⟩
  refine ⟨T ∩ U, Set.inter_subset_right, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx, h⟩ ⟨a, b⟩ ht
    obtain ⟨ha, hp⟩ := hT _ ht
    by_cases hsmall : b ≤ (d : ℤ) * L * R
    · exact h _ ⟨ht, (fun i _ ↦ abs_le.mp (ha i)), hp, hsmall⟩
    change ∑ i, (a i : ℚ) * x i ≤ b
    calc
      _ ≤ ∑ _ : Fin d, (L : ℚ) * R := by
        apply Finset.sum_le_sum
        intro i _
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (by exact_mod_cast ha i) (hx i).le (abs_nonneg _) (by positivity)
      _ ≤ b := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        exact_mod_cast le_of_not_ge hsmall
  · exact fun x hx ↦ ⟨abs_lt_of_small_system hT (finite_intPoints_of_box hb) hk x hx,
      fun t ht ↦ hx t ht.1⟩

private theorem fixed_system (A : Fin n → Fin d → ℤ) :
    ∃ L, ∀ b : Fin n → ℤ, (∀ r, 0 ≤ b r) →
      ∃ T, IsSmallSystem L T ∧ RationalPolytope.polyhedron A b = cutSet T := by
  let L := Finset.univ.sup fun p : Fin n × Fin d ↦ (A p.1 p.2).natAbs
  refine ⟨L, fun b hb ↦ ⟨Set.range (fun i ↦ (A i, b i)), ?_, ?_⟩⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun j ↦ ?_, hb i⟩
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Finset.le_sup (f := fun p : Fin n × Fin d ↦ (A p.1 p.2).natAbs)
      (Finset.mem_univ (i, j)))
  · ext x
    exact ⟨fun h t ht ↦ by obtain ⟨i, rfl⟩ := ht; exact h i,
      fun h i ↦ h _ ⟨i, rfl⟩⟩

/-- A rational polyhedron containing the origin is bounded if its integral points are finite. -/
theorem isBoxBounded_polyhedron_of_finite_intPoints (C : Fin n → Fin d → ℤ) (c : Fin n → ℤ)
    (hc : ∀ r, 0 ≤ c r) (hfin : (intPoints (RationalPolytope.polyhedron C c)).Finite) :
    IsBoxBounded (RationalPolytope.polyhedron C c) := by
  obtain ⟨L, hs⟩ := fixed_system C
  obtain ⟨T, ht, he⟩ := hs c hc
  rw [he] at hfin ⊢
  exact ⟨_, fun x hx j ↦ (abs_lt_of_small_system ht hfin le_rfl x hx j).le⟩

/-- For fixed normals and a bound on the number of integral points, only finitely many
bounded polyhedra containing the origin occur. -/
theorem finite_polyhedra_fixed_normals (A : Fin n → Fin d → ℤ) (k : ℕ) :
    {Q : Set (Fin d → ℚ) | ∃ b : Fin n → ℤ, (∀ r, 0 ≤ b r) ∧
      Q = RationalPolytope.polyhedron A b ∧ IsBoxBounded Q ∧ (intPoints Q).ncard ≤ k}.Finite := by
  obtain ⟨L, hs⟩ := fixed_system A
  apply (finite_cutSets d L k).subset
  rintro Q ⟨b, hb, rfl, hbox, hk⟩
  obtain ⟨T, ht, he⟩ := hs b hb
  exact ⟨T, ht, he, hbox, hk⟩

private theorem translate_polyhedron (A : Fin n → Fin d → ℤ) (b : Fin n → ℤ)
    (v : Fin d → ℤ) :
    (fun x => x - fun j => (v j : ℚ)) '' RationalPolytope.polyhedron A b =
      RationalPolytope.polyhedron A (fun r => b r - ∑ j, A r j * v j) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ r
    have h := hy r
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    push_cast
    linarith
  · intro hx
    refine ⟨x + fun j => (v j : ℚ), fun r => ?_, by ext j; simp⟩
    have h := hx r
    push_cast at h
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linarith

/-- GPS, Main Lemma 1.4: finitely many integral translates suffice for fixed normals. -/
theorem exists_finite_translates_fixed_normals (A : Fin n → Fin d → ℤ) (k : ℕ) :
    ∃ F : Set (Set (Fin d → ℚ)), F.Finite ∧ ∀ b : Fin n → ℤ,
      IsBoxBounded (RationalPolytope.polyhedron A b) →
      (intPoints (RationalPolytope.polyhedron A b)).Nonempty →
      (intPoints (RationalPolytope.polyhedron A b)).ncard ≤ k →
      ∃ v : Fin d → ℤ,
        (fun x => x - fun j => (v j : ℚ)) '' RationalPolytope.polyhedron A b ∈ F := by
  refine ⟨_, finite_polyhedra_fixed_normals A k, ?_⟩
  rintro b hbox ⟨v, hv⟩ hk
  refine ⟨v, ?_⟩
  rw [translate_polyhedron]
  let b' : Fin n → ℤ := fun r => b r - ∑ j, A r j * v j
  refine ⟨b', fun r => ?_, rfl, ?_, ?_⟩
  · have h := hv r
    change ∑ j, (A r j : ℚ) * (v j : ℚ) ≤ (b r : ℚ) at h
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · obtain ⟨B, hB⟩ := hbox
    refine ⟨B + ∑ j, |(v j : ℚ)|, fun x hx j => ?_⟩
    have hx' : x + (fun j => (v j : ℚ)) ∈ RationalPolytope.polyhedron A b := by
      intro r
      have h := hx r
      dsimp [b'] at h
      push_cast at h
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      linarith
    calc
      |x j| = |(x j + v j) - v j| := by congr 1; ring
      _ ≤ |x j + v j| + |(v j : ℚ)| := abs_sub _ _
      _ ≤ B + ∑ j, |(v j : ℚ)| := add_le_add (hB _ hx' j)
        (Finset.single_le_sum (fun i _ => abs_nonneg (v i : ℚ)) (Finset.mem_univ j))
  · apply le_trans _ hk
    apply Set.ncard_le_ncard_of_injOn (fun z => z + v) _ _ (finite_intPoints_of_box hbox)
    · intro z hz r
      change ∑ j, (A r j : ℚ) * ((z j + v j : ℤ) : ℚ) ≤ b r
      have h := hz r
      dsimp [b'] at h
      push_cast at h ⊢
      simp only [mul_add, Finset.sum_add_distrib]
      linarith
    · simp_all

end LatticeCount

end
