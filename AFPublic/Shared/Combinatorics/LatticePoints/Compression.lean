/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.CutSet
public import AFPublic.Shared.Combinatorics.LatticePoints.Ehrhart
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDegree
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Compression of rational polytopes

We choose independent integral directions from a spanning set of moves and express the
polytope in these coordinates. The rows of the direction matrix describe the induced lattice.

## Main declarations

* `RationalPolytope.exists_compression`: compression to the actual dimension, preserving
  the lattice-point counts of every positive integral dilate.
-/

public section

open scoped Pointwise
open LatticeCount Module

namespace RationalPolytope

variable {M : Type*} [Fintype M]

private theorem integral_direction_basis (P : RationalPolytope M) {d : ℕ}
    (hd : finrank ℚ (vectorSpan ℚ P.toSet) = d) (C : Set (M → ℤ))
    (hmem : ∀ c ∈ C, (fun j => (c j : ℚ)) ∈ vectorSpan ℚ P.toSet)
    (hspan : vectorSpan ℚ P.toSet ≤
      Submodule.span ℚ ((fun (c : M → ℤ) (j : M) => (c j : ℚ)) '' C)) :
    ∃ v : Fin d → M → ℤ, (∀ i, v i ∈ C) ∧
      LinearIndependent ℚ (fun i j => (v i j : ℚ)) ∧
      Submodule.span ℚ (Set.range (fun i j => (v i j : ℚ))) = vectorSpan ℚ P.toSet := by
  classical
  let castVec : (M → ℤ) → (M → ℚ) := fun c j => (c j : ℚ)
  have heq : Submodule.span ℚ (castVec '' C) = vectorSpan ℚ P.toSet := by
    apply le_antisymm _ hspan
    exact Submodule.span_le.mpr (by rintro _ ⟨c, hc, rfl⟩; exact hmem c hc)
  obtain ⟨b, hb, hbs, hli⟩ := exists_linearIndependent ℚ (castVec '' C)
  let : Finite b := hli.finite
  let : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = d := by
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe, hbs, heq, hd] at this
    exact this.symm
  let e : Fin d ≃ b := Fintype.equivOfCardEq (by simpa using hcard.symm)
  have hc : ∀ i : Fin d, ∃ c ∈ C, castVec c = (e i : M → ℚ) := fun i => hb (e i).property
  choose v hv he using hc
  have hfun : (fun i j => (v i j : ℚ)) = (fun i => (e i : M → ℚ)) := funext he
  refine ⟨v, hv, hfun ▸ hli.comp e e.injective, ?_⟩
  have hrange : Set.range (fun i => (e i : M → ℚ)) = b :=
    (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  rw [hfun, hrange, hbs, heq]

omit [Fintype M] in
private theorem isBoxBounded_of_injective [Finite M] {d : ℕ}
    (F : (Fin d → ℚ) →ₗ[ℚ] (M → ℚ)) (hF : Function.Injective F)
    {Q : Set (Fin d → ℚ)} (hQ : IsBoxBounded (F '' Q)) : IsBoxBounded Q := by
  classical
  let : Fintype M := Fintype.ofFinite M
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hF)
  obtain ⟨B, hB⟩ := hQ
  have hexp (u : M → ℚ) (i : Fin d) :
      G u i = ∑ j : M, G (Pi.single j 1) i * u j := by
    have he := congrFun (LinearMap.toMatrix'_mulVec G u) i
    simpa only [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply] using he.symm
  let K : Fin d → ℚ := fun i => ∑ j : M, |G (Pi.single j 1) i| * |B|
  have hK (i : Fin d) : 0 ≤ K i :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨∑ i, K i, fun x hx i => ?_⟩
  have hGF : G (F x) = x := DFunLike.congr_fun hG x
  calc
    |x i| = |∑ j : M, G (Pi.single j 1) i * F x j| := by
      rw [← hexp, hGF]
    _ ≤ ∑ j : M, |G (Pi.single j 1) i * F x j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ K i := by
      change (∑ j : M, |G (Pi.single j 1) i * F x j|) ≤
        ∑ j : M, |G (Pi.single j 1) i| * |B|
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hB _ ⟨x, hx, rfl⟩ j).trans (le_abs_self B))
        (abs_nonneg _)
    _ ≤ ∑ i, K i := Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ i)

private theorem compression_of_basis (P : RationalPolytope M) {L d : ℕ}
    {z₀ : M → ℤ} (hz₀ : z₀ ∈ intPoints P.toSet) (v : Fin d → M → ℤ)
    (hstep : ∀ i j, |v i j| ≤ 1)
    (hrow : ∀ i r, |∑ j, P.A r j * v i j| ≤ (L : ℤ))
    (hli : LinearIndependent ℚ (fun i j => (v i j : ℚ)))
    (hsp : Submodule.span ℚ (Set.range (fun i j => (v i j : ℚ))) =
      vectorSpan ℚ P.toSet) :
    ∃ (T : Set ((Fin d → ℤ) × ℤ)) (S : Set (Fin d → ℤ)),
      IsSmallSystem L T ∧ (∀ s ∈ S, ∀ i, |s i| ≤ 1) ∧ IsBoxBounded (cutSet T) ∧
      ∃ F : (Fin d → ℚ) →ₗ[ℚ] (M → ℚ), ∀ N : ℕ, 1 ≤ N →
        (modSet (cutSet T) S N).Finite ∧ P.ehrhart N = modCount (cutSet T) S N ∧
        (fun y => (N : ℚ) • (fun j => (z₀ j : ℚ)) + F y) '' modSet (cutSet T) S N =
          (fun a j => (a j : ℚ)) '' intPoints ((N : ℚ) • P.toSet) := by
  classical
  let z : M → ℚ := fun j => (z₀ j : ℚ)
  let F : (Fin d → ℚ) →ₗ[ℚ] (M → ℚ) :=
    Fintype.linearCombination ℚ (fun i j => (v i j : ℚ))
  have hF (y : Fin d → ℚ) (j : M) : F y j = ∑ i, y i * (v i j : ℚ) := by
    simp [F, Fintype.linearCombination_apply, Finset.sum_apply]
  have hFinj : Function.Injective F :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  let row : Fin P.m → (Fin d → ℤ) × ℤ := fun r =>
    (fun i => ∑ j, P.A r j * v i j, P.b r - ∑ j, P.A r j * z₀ j)
  let T := Set.range row
  let S : Set (Fin d → ℤ) := Set.range (fun j i => v i j)
  have hdot (r : Fin P.m) (y : Fin d → ℚ) :
      ∑ i, ((∑ j, P.A r j * v i j : ℤ) : ℚ) * y i =
        ∑ j, (P.A r j : ℚ) * F y j := by
    simp only [hF, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hcut (y : Fin d → ℚ) : y ∈ cutSet T ↔ z + F y ∈ P.toSet := by
    simp only [cutSet, T, Set.mem_ofPred_eq, Set.forall_mem_range, mem_toSet]
    constructor
    · intro hy r
      have hr := hy r
      change ∑ i, ((∑ j, P.A r j * v i j : ℤ) : ℚ) * y i ≤
        ((P.b r - ∑ j, P.A r j * z₀ j : ℤ) : ℚ) at hr
      rw [hdot] at hr
      push_cast at hr
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, z]
      linarith
    · intro hy r
      have hr := hy r
      change ∑ i, ((∑ j, P.A r j * v i j : ℤ) : ℚ) * y i ≤
        ((P.b r - ∑ j, P.A r j * z₀ j : ℤ) : ℚ)
      rw [hdot]
      push_cast
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, z] at hr
      linarith
  have hscaled (n : ℚ) (hn : n ≠ 0) (y : Fin d → ℚ) :
      y ∈ n • cutSet T ↔ n • z + F y ∈ n • P.toSet := by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hn, hcut,
      Set.mem_smul_set_iff_inv_smul_mem₀ hn]
    simp [map_smul, smul_add, smul_smul, hn]
  refine ⟨T, S, ?_, ?_, ?_, F, ?_⟩
  · rintro t ⟨r, rfl⟩
    refine ⟨fun i => hrow i r, ?_⟩
    have hr := hz₀ r
    change ∑ j, (P.A r j : ℚ) * (z₀ j : ℚ) ≤ (P.b r : ℚ) at hr
    have hr' : ∑ j, P.A r j * z₀ j ≤ P.b r := by exact_mod_cast hr
    dsimp [row]
    lia
  · grind
  · apply isBoxBounded_of_injective F hFinj
    obtain ⟨B, hB⟩ := P.bounded
    refine ⟨B + ∑ j, |z j|, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ j
    have h := hB _ ((hcut y).mp hy) j
    calc
      |F y j| = |(z + F y) j - z j| := by simp
      _ ≤ |(z + F y) j| + |z j| := abs_sub _ _
      _ ≤ B + ∑ j, |z j| := add_le_add h
        (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ j))
  · intro N hN
    have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by lia)
    let A : (Fin d → ℚ) → (M → ℚ) := fun y => (N : ℚ) • z + F y
    have hAinj : Function.Injective A := fun x y h ↦ hFinj (add_left_cancel h)
    have hintegral (y : Fin d → ℚ) :
        (∀ s ∈ S, ∃ a : ℤ, ∑ i, (s i : ℚ) * y i = a) ↔
          ∃ a : M → ℤ, A y = fun j => (a j : ℚ) := by
      simp only [S, Set.forall_mem_range]
      constructor
      · intro hy
        choose a ha using hy
        refine ⟨fun j => (N : ℤ) * z₀ j + a j, ?_⟩
        ext j
        simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, hF]
        push_cast
        congr 1
        simpa [mul_comm] using ha j
      · rintro ⟨a, ha⟩ j
        refine ⟨a j - (N : ℤ) * z₀ j, ?_⟩
        have h := congrFun ha j
        simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, hF] at h
        push_cast
        rw [show ∑ i, (v i j : ℚ) * y i = ∑ i, y i * (v i j : ℚ) from
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
        linarith
    have hsurj : ∀ a ∈ intPoints ((N : ℚ) • P.toSet),
        ∃ y ∈ modSet (cutSet T) S N, A y = fun j => (a j : ℚ) := by
      intro a ha
      obtain ⟨p, hp, he⟩ := (show (fun j => (a j : ℚ)) ∈
        (N : ℚ) • P.toSet from ha)
      have hdir : (fun j => (a j : ℚ)) - (N : ℚ) • z ∈ vectorSpan ℚ P.toSet := by
        have hv := (vectorSpan ℚ P.toSet).smul_mem (N : ℚ)
          (vsub_mem_vectorSpan ℚ hp hz₀)
        simpa only [vsub_eq_sub, smul_sub, he] using hv
      have hrange : LinearMap.range F = vectorSpan ℚ P.toSet := by
        change LinearMap.range
          (Fintype.linearCombination ℚ (fun i j => (v i j : ℚ))) = _
        rw [Fintype.range_linearCombination, hsp]
      obtain ⟨y, hy⟩ := (show (fun j => (a j : ℚ)) - (N : ℚ) • z ∈
        LinearMap.range F from hrange.symm ▸ hdir)
      have hAy : A y = fun j => (a j : ℚ) := by
        grind
      refine ⟨y, ⟨?_, (hintegral y).mpr ⟨a, hAy⟩⟩, hAy⟩
      apply (hscaled (N : ℚ) hn y).mpr
      change A y ∈ (N : ℚ) • P.toSet
      rw [hAy]
      exact ha
    let castVec : (M → ℤ) → (M → ℚ) := fun a j => (a j : ℚ)
    have hcastinj : Function.Injective castVec := fun a b h ↦
      funext fun j ↦ Int.cast_injective (α := ℚ) (congrFun h j)
    have himage : A '' modSet (cutSet T) S N =
        castVec '' intPoints ((N : ℚ) • P.toSet) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha⟩ := (hintegral y).mp hy.2
        refine ⟨a, ?_, ha.symm⟩
        change (fun j => (a j : ℚ)) ∈ (N : ℚ) • P.toSet
        rw [← ha]
        exact (hscaled (N : ℚ) hn y).mp hy.1
      · grind
    have hfinite : (modSet (cutSet T) S N).Finite := by
      apply Set.Finite.of_finite_image (f := A) _ hAinj.injOn
      rw [himage]
      exact (P.finite_intPoints hN).image castVec
    refine ⟨hfinite, ?_, himage⟩
    change (intPoints ((N : ℚ) • P.toSet)).ncard = (modSet (cutSet T) S N).ncard
    rw [← Set.ncard_image_of_injective _ hcastinj, ← himage,
      Set.ncard_image_of_injective _ hAinj]

/-- A single linear map, followed by translation by the scaled base point, identifies
the lattice points of the compressed and original polytopes at every positive level.
The induced lattice is specified by the rows of the integral direction matrix. -/
theorem exists_compression_image (P : RationalPolytope M)
    {L d : ℕ} (hd : finrank ℚ (vectorSpan ℚ P.toSet) = d)
    {z₀ : M → ℤ} (hz₀ : z₀ ∈ intPoints P.toSet) (C : Set (M → ℤ))
    (hstep : ∀ c ∈ C, ∀ j, |c j| ≤ 1)
    (hrow : ∀ c ∈ C, ∀ r, |∑ j, P.A r j * c j| ≤ (L : ℤ))
    (hmem : ∀ c ∈ C, (fun j => (c j : ℚ)) ∈ vectorSpan ℚ P.toSet)
    (hspan : vectorSpan ℚ P.toSet ≤
      Submodule.span ℚ ((fun (c : M → ℤ) (j : M) => (c j : ℚ)) '' C)) :
    ∃ (T : Set ((Fin d → ℤ) × ℤ)) (S : Set (Fin d → ℤ)),
      IsSmallSystem L T ∧ (∀ s ∈ S, ∀ i, |s i| ≤ 1) ∧ IsBoxBounded (cutSet T) ∧
      ∃ F : (Fin d → ℚ) →ₗ[ℚ] (M → ℚ), ∀ N : ℕ, 1 ≤ N →
        (modSet (cutSet T) S N).Finite ∧ P.ehrhart N = modCount (cutSet T) S N ∧
        (fun y => (N : ℚ) • (fun j => (z₀ j : ℚ)) + F y) '' modSet (cutSet T) S N =
          (fun a j => (a j : ℚ)) '' intPoints ((N : ℚ) • P.toSet) := by
  obtain ⟨v, hv, hli, hsp⟩ := integral_direction_basis P hd C hmem hspan
  exact compression_of_basis P hz₀ v (fun i => hstep _ (hv i))
    (fun i => hrow _ (hv i)) hli hsp

/-- Compress a rational polytope to its actual dimension using a spanning set of small moves.
The induced lattice is specified by the rows of the integral direction matrix. -/
theorem exists_compression (P : RationalPolytope M)
    {L d : ℕ} (hd : finrank ℚ (vectorSpan ℚ P.toSet) = d)
    {z₀ : M → ℤ} (hz₀ : z₀ ∈ intPoints P.toSet) (C : Set (M → ℤ))
    (hstep : ∀ c ∈ C, ∀ j, |c j| ≤ 1)
    (hrow : ∀ c ∈ C, ∀ r, |∑ j, P.A r j * c j| ≤ (L : ℤ))
    (hmem : ∀ c ∈ C, (fun j => (c j : ℚ)) ∈ vectorSpan ℚ P.toSet)
    (hspan : vectorSpan ℚ P.toSet ≤
      Submodule.span ℚ ((fun (c : M → ℤ) (j : M) => (c j : ℚ)) '' C)) :
    ∃ (T : Set ((Fin d → ℤ) × ℤ)) (S : Set (Fin d → ℤ)),
      IsSmallSystem L T ∧ (∀ s ∈ S, ∀ i, |s i| ≤ 1) ∧ IsBoxBounded (cutSet T) ∧
      ∀ N : ℕ, 1 ≤ N →
        (modSet (cutSet T) S N).Finite ∧ P.ehrhart N = modCount (cutSet T) S N := by
  obtain ⟨T, S, ht, hs, hb, _, h⟩ :=
    P.exists_compression_image hd hz₀ C hstep hrow hmem hspan
  exact ⟨T, S, ht, hs, hb, fun n hn => ⟨(h n hn).1, (h n hn).2.1⟩⟩

end RationalPolytope

end
