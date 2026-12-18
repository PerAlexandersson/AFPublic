/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import AFPublic.Shared.Combinatorics.LatticePoints.SimplexGrowth
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Algebraic growth estimates for stable character rays -/

public section

noncomputable section

open Module Filter

namespace MvPolynomial

variable {k σ I J : Type*} [Field k]

/-- Polynomials with every individual exponent at most `D` inject into a coefficient
box of size `(D+1)^#σ`. -/
theorem finrank_restrictDegree_le_box [Fintype σ] (D : ℕ) :
    finrank k (restrictDegree σ k D) ≤ (D + 1) ^ Fintype.card σ := by
  classical
  let e : (σ → Fin (D + 1)) → σ →₀ ℕ := fun a ↦
    Finsupp.equivFunOnFinite.symm (fun i ↦ (a i).val)
  let F : restrictDegree σ k D →ₗ[k] ((σ → Fin (D + 1)) → k) :=
    LinearMap.pi fun a ↦ (lcoeff k (e a)).comp (restrictDegree σ k D).subtype
  have hF : Function.Injective F := by
    intro p q hpq
    apply Subtype.ext
    ext m
    by_cases hm : ∀ i, m i ≤ D
    · let a : σ → Fin (D + 1) := fun i ↦ ⟨m i, by have := hm i; lia⟩
      have he : e a = m := by ext i; simp [e, a]
      have h := congrFun hpq a
      simpa [F, he] using h
    · have h0 (r : restrictDegree σ k D) : r.val.coeff m = 0 := by
        by_contra hn
        exact hm ((mem_restrictDegree σ r.val D).mp r.property m (mem_support_iff.mpr hn))
      rw [h0 p, h0 q]
  simpa [Fintype.card_fun] using LinearMap.finrank_le_finrank_of_injective hF

/-- A degree bound and an injective restriction map give a finite coefficient bound. -/
theorem finrank_le_box_of_injective_totalDegree [Fintype I]
    {V : Type*} [AddCommGroup V] [Module k V]
    (F : V →ₗ[k] MvPolynomial I k) (hF : Function.Injective F) (D : ℕ)
    (hD : ∀ v, (F v).totalDegree ≤ D) : finrank k V ≤ (D + 1) ^ Fintype.card I := by
  let G : V →ₗ[k] restrictDegree I k D := F.codRestrict _ fun v ↦
    restrictTotalDegree_le_restrictDegree I k D ((mem_restrictTotalDegree _ _ _).mpr (hD v))
  have hG : Function.Injective G := fun v w h ↦ hF (congrArg Subtype.val h)
  exact (LinearMap.finrank_le_finrank_of_injective hG).trans (finrank_restrictDegree_le_box D)

/-- Homogenization with one extra variable detects linear relations among products
whose exponent vectors all have the same total degree. -/
theorem linearIndependent_products_of_homogenized [Fintype I]
    (p : I → MvPolynomial σ k) (d : J → I → ℕ) (hd : Function.Injective d) (N : ℕ)
    (hN : ∀ j, ∑ i, d j i = N)
    (hA : AlgebraicIndependent k (fun i ↦
      X (none : Option σ) * rename some (p i))) :
    LinearIndependent k (fun j ↦ ∏ i, p i ^ d j i) := by
  classical
  let e : J → I →₀ ℕ := fun j ↦ Finsupp.equivFunOnFinite.symm (d j)
  have he : Function.Injective e :=
    Finsupp.equivFunOnFinite.symm.injective.comp hd
  let Q : I → MvPolynomial (Option σ) k := fun i ↦ X none * rename some (p i)
  have hQ : Function.Injective (aeval Q) := algebraicIndependent_iff_injective_aeval.mp hA
  have hli := ((basisMonomials I k).linearIndependent.map' (aeval Q).toLinearMap
    (LinearMap.ker_eq_bot.mpr hQ)).comp e he
  let F : MvPolynomial σ k →ₗ[k] MvPolynomial (Option σ) k :=
    (LinearMap.mulLeft k ((X none : MvPolynomial (Option σ) k) ^ N)).comp
      (rename some).toLinearMap
  apply LinearIndependent.of_comp F
  convert hli using 1
  funext j
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, F, coe_basisMonomials, aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  change X none ^ N * rename some (∏ i, p i ^ d j i) =
    ∏ i, (X none * rename some (p i)) ^ d j i
  simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  rw [Finset.prod_pow_eq_pow_sum, hN]

end MvPolynomial

namespace Quiver.RepSpace

variable {k Q J : Type*} [Field k] [Quiver Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {b : Q → ℕ}

/-- Finite products add semi-invariant weights. -/
theorem finset_prod_mem_semiInvariants (s : Finset J)
    (p : J → MvPolynomial (RepVar b) k) (theta : J → Q → ℤ)
    (hp : ∀ i ∈ s, p i ∈ semiInvariants k b (theta i)) :
    (∏ i ∈ s, p i) ∈ semiInvariants k b (∑ i ∈ s, theta i) := by
  classical
  revert hp
  induction s using Finset.induction_on with
  | empty => intro _; simpa using (one_mem_semiInvariants (k := k) (α := b))
  | @insert i s hi ih =>
    intro hp
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_semiInvariants (hp i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))

/-- An algebraically independent homogenized family of `r+1` sections produces
`(n+1)^r` independent sections in weight `(M*r*n) • theta`. Finite dimensionality
is installed from DW spanning before comparing with natural finite rank. -/
theorem pow_succ_le_finrank_semiInvariants_of_homogenized
    (hDS : DeterminantalSpanning k b) (theta : Q → ℤ) (r M : ℕ)
    (p : Fin (r + 1) → MvPolynomial (RepVar b) k)
    (hp : ∀ i, p i ∈ semiInvariants k b (M • theta))
    (hA : AlgebraicIndependent k (fun i ↦
      MvPolynomial.X (none : Option (RepVar b)) * MvPolynomial.rename some (p i))) (n : ℕ) :
    (n + 1) ^ r ≤ Module.finrank k (semiInvariants k b ((M * r * n) • theta)) := by
  classical
  let E := Fin r → Fin (n + 1)
  let d : E → Fin (r + 1) → ℕ := fun e ↦
    Fin.cons (r * n - ∑ i, (e i).val) (fun i ↦ (e i).val)
  have hsum (e : E) : (∑ i, (e i).val) ≤ r * n :=
    (Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (e i).isLt).trans_eq (by simp)
  have hd : Function.Injective d := fun e f hef ↦ funext fun i ↦
    Fin.ext (by simpa [d] using congrFun hef i.succ)
  have hdeg (e : E) : ∑ i, d e i = r * n := by
    rw [Fin.sum_univ_succ]
    have hs := hsum e
    simp only [d, Fin.cons_zero, Fin.cons_succ]
    lia
  have hli := MvPolynomial.linearIndependent_products_of_homogenized p d hd (r * n) hdeg hA
  have hmem (e : E) : (∏ i, p i ^ d e i) ∈
      semiInvariants k b ((M * r * n) • theta) := by
    have h := finset_prod_mem_semiInvariants Finset.univ (fun i ↦ p i ^ d e i)
      (fun i ↦ d e i • (M • theta)) (fun i _ ↦ pow_mem_semiInvariants (hp i) (d e i))
    have hw : (∑ i, d e i • (M • theta)) = (M * r * n) • theta := by
      funext v
      simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hdeg]
      push_cast
      ring
    rwa [hw] at h
  let F : E → semiInvariants k b ((M * r * n) • theta) := fun e ↦ ⟨_, hmem e⟩
  have hF : LinearIndependent k F :=
    LinearIndependent.of_comp (semiInvariants k b ((M * r * n) • theta)).subtype hli
  have := hDS.finiteDimensional ((M * r * n) • theta)
  simpa [E, Fintype.card_fun] using hF.fintype_card_le_finrank

end Quiver.RepSpace

namespace Quiver.RepSpace.Reduction

open LittlewoodRichardson

/-- A cube of independently varying section exponents bounds the LR dimension
from below after any fixed positive Veronese rescaling. -/
theorem exponent_le_lrDim_of_cube_lower {lam mu nu : YoungDiagram} {r q : ℕ}
    (hq : 0 < q)
    (h : ∀ n : ℕ, 1 ≤ n → (n + 1) ^ r ≤ lrStretch lam mu nu (q * n)) :
    r ≤ lrDim lam mu nu := by
  obtain ⟨C, hC⟩ := (lrStretch_rayGrowthUpperBound lam mu nu).veronese hq
  apply LatticeCount.le_of_choose_le_mul_pow (C := C)
  filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
  exact (Nat.choose_add_le_add_one_pow n r).trans ((h n h1).trans hn)

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Independent homogenized sections of the expected stable quotient dimension
suffice for the desired lower bound. The trace construction must provide the
family; there is no Hilbert-polynomial assumption in this implication. -/
theorem stable_eulerDegree_le_lrDim_of_homogenized_sections
    (hR : CircleReciprocityInput ℂ Q) {a b : Q → ℕ}
    (hDS : DeterminantalSpanning ℂ b) {B : CoordRep ℂ Q b}
    (hB : IsDimensionStable (leftEulerWeight a) B)
    {lam mu nu : YoungDiagram} (hreal : ReciprocalLRRealization a b lam mu nu)
    (M : ℕ) (hM : 0 < M)
    (p : Fin (Module.finrank ℂ (extSpace B B) + 1) → MvPolynomial (RepVar b) ℂ)
    (hp : ∀ i, p i ∈ semiInvariants ℂ b (M • leftEulerWeight a))
    (hA : AlgebraicIndependent ℂ (fun i ↦
      MvPolynomial.X (none : Option (RepVar b)) * MvPolynomial.rename some (p i))) :
    1 - eulerForm Q (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ)) ≤
      (lrDim lam.transpose mu.transpose nu.transpose : ℤ) := by
  rw [stable_eulerDegree_eq_finrank_ext hB]
  by_cases hr : Module.finrank ℂ (extSpace B B) = 0
  · simp [hr]
  have hq : 0 < M * Module.finrank ℂ (extSpace B B) := Nat.mul_pos hM (Nat.pos_of_ne_zero hr)
  have h := exponent_le_lrDim_of_cube_lower hq (lam := lam.transpose) (mu := mu.transpose)
    (nu := nu.transpose) (r := Module.finrank ℂ (extSpace B B)) (fun n hn ↦ ?_)
  · exact_mod_cast h
  · rw [hreal _ (by have := Nat.mul_pos hq hn; lia), ← finrank_target_ray_eq_circ hR]
    exact pow_succ_le_finrank_semiInvariants_of_homogenized hDS _ _ M p hp hA n

end Quiver.RepSpace.Reduction
