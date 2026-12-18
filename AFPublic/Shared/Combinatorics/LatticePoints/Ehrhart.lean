/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.Combinatorics.LatticePoints.RationalPolytope
public import AFPublic.Shared.Combinatorics.LatticePoints.RoundingCount
public import AFPublic.Shared.Combinatorics.QuasiPolynomial.Univariate
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.AtTopBot.Defs
import AFPublic.Shared.Combinatorics.LatticePoints.Parametric
import Mathlib.Tactic

/-!
# Ehrhart functions of rational polytopes

The *Ehrhart function* of a set `S ⊆ ℚ^ι` counts the integral points of its dilates:
`ehrhart S n = |nS ∩ ℤ^ι|`. For a rational polytope it agrees with a quasi-polynomial for every
`n ≥ 1` (Ehrhart's theorem, `RationalPolytope.ehrhart_isQuasiPolynomial`), proved by
eliminating variables (`Shared.Combinatorics.LatticePoints.Parametric`). Consequently, an Ehrhart
function that is a polynomial for large `n` is that polynomial for every `n ≥ 1`
(`RationalPolytope.ehrhart_eq_eval_of_eventually`): this is the period collapse used for
stretched Kostka and Littlewood–Richardson coefficients.

## Main declarations

* `LatticeCount.ehrhart S n`: the number of integral points of `n • S`.
* `LatticeCount.ehrhart_image_add`: invariance under integral translation.
* `LatticeCount.ehrhart_unimodular_image`: invariance under unimodular integer matrices.
* `RationalPolytope.ehrhart`, `RationalPolytope.ehrhart_translate`.
* `RationalPolytope.ehrhart_isQuasiPolynomial`: Ehrhart's theorem for rational polytopes.
* `RationalPolytope.ehrhart_eq_eval_of_eventually`: eventual polynomiality implies
  polynomiality for every `n ≥ 1`.
-/

@[expose] public section

open Pointwise

namespace LatticeCount

variable {ι : Type*}

/-- The *Ehrhart function* of `S ⊆ ℚ^ι`: the number of integral points of the dilate `n • S`
(`0` if there are infinitely many). -/
noncomputable def ehrhart (S : Set (ι → ℚ)) (n : ℕ) : ℕ := (intPoints ((n : ℚ) • S)).ncard

end LatticeCount

/-- The Ehrhart function of a rational polytope: `P.ehrhart n = |nP ∩ ℤ^M|`. -/
noncomputable abbrev RationalPolytope.ehrhart {M : Type*} [Fintype M] (P : RationalPolytope M)
    (n : ℕ) : ℕ :=
  LatticeCount.ehrhart P.toSet n

end

public section

open Pointwise Finset

namespace LatticeCount

variable {ι : Type*}

/-- **Translation invariance.** Translating by an integral vector does not change the Ehrhart
function. -/
theorem ehrhart_image_add (S : Set (ι → ℚ)) (v : ι → ℤ) (n : ℕ) :
    ehrhart ((fun x ↦ x + fun j ↦ (v j : ℚ)) '' S) n = ehrhart S n := by
  unfold ehrhart
  have h₁ : (n : ℚ) • ((fun x ↦ x + fun j ↦ (v j : ℚ)) '' S) =
      (fun y ↦ y + fun j ↦ (((n : ℤ) * v j : ℤ) : ℚ)) '' ((n : ℚ) • S) := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    congr 1
    funext x
    ext j
    simp [mul_add]
  have h₂ : intPoints ((n : ℚ) • ((fun x ↦ x + fun j ↦ (v j : ℚ)) '' S)) =
      (fun z ↦ z + fun j ↦ (n : ℤ) * v j) '' intPoints ((n : ℚ) • S) := by
    rw [h₁]
    ext z
    simp only [mem_intPoints, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hyz⟩
      refine ⟨fun j ↦ z j - n * v j, ?_, by ext j; simp⟩
      have e : y = fun j ↦ ((z j - n * v j : ℤ) : ℚ) := by
        ext j
        have := congrFun hyz j
        simp only [Pi.add_apply] at this
        push_cast at this ⊢
        linarith
      convert hy using 1
      exact e.symm
    · rintro ⟨z', hz', rfl⟩
      exact ⟨_, hz', by ext j; simp⟩
  rw [h₂, Set.ncard_image_of_injective _ (add_left_injective _)]

private theorem map_mulVec_intCast [Fintype ι] (U : Matrix ι ι ℤ) (z : ι → ℤ) :
    (U.map (Int.cast : ℤ → ℚ)).mulVec (fun j ↦ (z j : ℚ)) = fun i ↦ ((U.mulVec z i : ℤ) : ℚ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- **Unimodular invariance.** Applying an integer matrix that is invertible over `ℤ` does not
change the Ehrhart function. -/
theorem ehrhart_unimodular_image [Fintype ι] [DecidableEq ι] (S : Set (ι → ℚ))
    {U : Matrix ι ι ℤ} (hU : IsUnit U) (n : ℕ) :
    ehrhart ((U.map (Int.cast : ℤ → ℚ)).mulVec '' S) n = ehrhart S n := by
  unfold ehrhart
  obtain ⟨u, rfl⟩ := hU
  set V : Matrix ι ι ℤ := ↑u⁻¹
  have hVU : V * (u : Matrix ι ι ℤ) = 1 := u.inv_mul
  have hUV : (↑u : Matrix ι ι ℤ) * V = 1 := u.mul_inv
  set L := ((↑u : Matrix ι ι ℤ).map (Int.cast : ℤ → ℚ)).mulVec
  have hcast : ∀ A B : Matrix ι ι ℤ, A * B = 1 →
      (A.map (Int.cast : ℤ → ℚ)) * (B.map (Int.cast : ℤ → ℚ)) = 1 := by
    intro A B h
    have := congrArg (Matrix.map · (Int.castRingHom ℚ)) h
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    simpa using this
  have hLinv : ∀ x, (V.map (Int.cast : ℤ → ℚ)).mulVec (L x) = x := fun x ↦ by
    simp [L, Matrix.mulVec_mulVec, hcast _ _ hVU]
  have h₁ : (n : ℚ) • (L '' S) = L '' ((n : ℚ) • S) := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    congr 1
    funext x
    simp [L, Matrix.mulVec_smul]
  have h₂ : ∀ T : Set (ι → ℚ),
      intPoints (L '' T) = (↑u : Matrix ι ι ℤ).mulVec '' intPoints T := by
    intro T
    ext z
    simp only [mem_intPoints, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxz⟩
      refine ⟨V.mulVec z, ?_, ?_⟩
      · have e : x = fun j ↦ ((V.mulVec z j : ℤ) : ℚ) := by
          rw [← map_mulVec_intCast, ← hxz, hLinv]
        rw [e] at hx
        exact hx
      · rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
    · rintro ⟨z', hz', rfl⟩
      exact ⟨_, hz', map_mulVec_intCast _ _⟩
  have hinj : Function.Injective (↑u : Matrix ι ι ℤ).mulVec := fun a b h ↦ by
    have := congrArg V.mulVec h
    simpa [Matrix.mulVec_mulVec, hVU] using this
  rw [h₁, h₂, Set.ncard_image_of_injective _ hinj]

end LatticeCount

namespace RationalPolytope

variable {M : Type*} [Fintype M]

theorem ehrhart_translate (P : RationalPolytope M) (v : M → ℤ) (n : ℕ) :
    (P.translate v).ehrhart n = P.ehrhart n := by
  rw [RationalPolytope.ehrhart, toSet_translate]
  exact LatticeCount.ehrhart_image_add _ _ _

/-- The condition `A_r x ≤ b_r x_none` on `Option M`, homogenizing the inequality `r`. -/
private def cond (P : RationalPolytope M) (r : Fin P.m) : Parametric.Cond (Option M) :=
  ⟨fun o ↦ o.elim (P.b r) fun j ↦ -P.A r j, false⟩

private theorem sat_cond {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (P : RationalPolytope M) (r : Fin P.m) (x : Option M → R) :
    (cond P r).Sat x ↔ ∑ j, (P.A r j : R) * x (some j) ≤ P.b r * x none := by
  simp only [Parametric.Cond.Sat, cond, Parametric.Cond.eval, dotProduct, Fintype.sum_option,
    Option.elim_none, Option.elim_some, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

private theorem forall_sat_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableEq M] (P : RationalPolytope M) (x : Option M → R) :
    (∀ c ∈ univ.image (cond P), c.Sat x) ↔
      ∀ r, ∑ j, (P.A r j : R) * x (some j) ≤ P.b r * x none := by
  simp only [forall_mem_image, mem_univ, true_implies, sat_cond]

/-- **Ehrhart's theorem for rational polytopes.** The Ehrhart function of a rational polytope
agrees with a quasi-polynomial for every `n ≥ 1`. -/
theorem ehrhart_isQuasiPolynomial (P : RationalPolytope M) :
    ∃ N, ∃ g : ℤ → ℚ, IsQuasiPolynomial₁ N g ∧ ∀ n : ℕ, 1 ≤ n → (P.ehrhart n : ℚ) = g n := by
  classical
  set S : Finset (Parametric.Cond (Option M)) := univ.image (cond P)
  have hbound : ∃ B : ℚ, ∀ x : Option M → ℚ, x none = 1 → (∀ c ∈ S, c.Sat x) →
      ∀ o, |x o| ≤ B := by
    obtain ⟨B, hB⟩ := P.bounded
    refine ⟨max B 1, fun x hx₁ hx o ↦ ?_⟩
    cases o with
    | none => simp [hx₁]
    | some j =>
      refine (hB (fun j ↦ x (some j)) (fun r ↦ ?_) j).trans (le_max_left _ _)
      simpa [hx₁] using (forall_sat_iff P x).mp hx r
  obtain ⟨N, g, hg, hgn⟩ := Parametric.ncard_isQuasiPolynomial (K := ℚ) S none hbound
  refine ⟨N, g, hg, fun n hn ↦ ?_⟩
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [← hgn n hn']
  congr 1
  have e : LatticeCount.intPoints ((n : ℚ) • P.toSet) =
      (fun y j ↦ y (some j)) '' Parametric.solutions S none n := by
    ext z
    rw [LatticeCount.mem_intPoints_smul_iff hnq.ne']
    simp only [Parametric.solutions, Set.mem_image, Set.mem_ofPred_eq, mem_toSet, S,
      forall_sat_iff, Int.cast_id]
    have key : ∀ r, ∑ j, (P.A r j : ℚ) * ((z j : ℚ) / n) ≤ P.b r ↔
        ∑ j, P.A r j * z j ≤ P.b r * n := by
      intro r
      rw [show ∑ j, (P.A r j : ℚ) * ((z j : ℚ) / n) = (∑ j, (P.A r j : ℚ) * z j) / n by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ by ring, div_le_iff₀ hnq]
      exact_mod_cast Iff.rfl
    constructor
    · intro hz
      refine ⟨fun o ↦ o.elim (n : ℤ) z, ⟨rfl, fun r ↦ ?_⟩, rfl⟩
      simpa using (key r).mp (hz r)
    · grind
  rw [RationalPolytope.ehrhart, LatticeCount.ehrhart, e, Set.InjOn.ncard_image]
  rintro y ⟨hy₁, -⟩ y' ⟨hy₁', -⟩ h
  funext o
  cases o with
  | none => rw [hy₁, hy₁']
  | some j => exact congrFun h j

/-- **Period collapse for Ehrhart functions.** If the Ehrhart function of a rational polytope is
a polynomial `p` for all large `n`, it equals `p` for every `n ≥ 1`. -/
theorem ehrhart_eq_eval_of_eventually (P : RationalPolytope M) {p : Polynomial ℚ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, (P.ehrhart n : ℚ) = p.eval (n : ℚ)) {n : ℕ} (hn : 1 ≤ n) :
    (P.ehrhart n : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨N, g, hg, hgn⟩ := P.ehrhart_isQuasiPolynomial
  have hfg : ∀ m : ℤ, 1 ≤ m → (fun m : ℤ ↦ (P.ehrhart m.toNat : ℚ)) m = g m := by
    grind
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h
  have hev : ∀ᶠ m : ℤ in Filter.atTop,
      (fun m : ℤ ↦ (P.ehrhart m.toNat : ℚ)) m = p.eval (m : ℚ) := by
    refine Filter.eventually_atTop.mpr ⟨n₀, fun m hm ↦ ?_⟩
    have := hn₀ m.toNat (by lia)
    rwa [show ((m.toNat : ℕ) : ℚ) = (m : ℚ) by exact_mod_cast Int.toNat_of_nonneg (by lia)]
      at this
  have := hg.eq_poly_of_eventuallyEq_of_eq hfg hev (n := n) (by exact_mod_cast hn)
  simpa using this

end RationalPolytope

end
