/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rank two on a general diagonal fiber

A nonzero two-by-two minor over the diagonal function field gives a nonzero
polynomial with two sets of extension coordinates. Specializing the diagonal
on a nonempty open leaves a minor that can be evaluated over the base field.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {k Q ι : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}

local notation "D" => ChartDiagonalVar a b
local notation "Z" => AIdx b a
local notation "W" => D ⊕ (Z ⊕ Z)

private def triangularPoint {T : Type} [Zero T] (d : D → T) (z : Z → T) : ChartVar a b → T :=
  Sum.elim 0 (Sum.elim (d ∘ Sum.inl) (Sum.elim (d ∘ Sum.inr) z))

private def triangularPullback (e : Z → W) (f : MvPolynomial (RepVar (a + b)) k) :
    MvPolynomial W k :=
  aeval (triangularPoint (X ∘ Sum.inl) (X ∘ e)) (aeval (chartPoly a b k) f)

private theorem aeval_triangularPullback {K : Type} [Field K] [Algebra k K]
    (e : Z → W) (w : W → K) (f : MvPolynomial (RepVar (a + b)) k) :
    aeval w (triangularPullback e f) =
      aeval (chartMap (triangularPoint (w ∘ Sum.inl) (w ∘ e))) f := by
  unfold triangularPullback
  rw [comp_aeval_apply, comp_aeval_apply]
  have he : (fun t : ChartVar a b => (aeval w : MvPolynomial W k →ₐ[k] K)
      (triangularPoint (X ∘ Sum.inl) (X ∘ e) t)) =
      triangularPoint (w ∘ Sum.inl) (w ∘ e) := by
    funext t
    rcases t with t | (t | (t | t)) <;> simp [triangularPoint]
  rw [he]
  simp only [aeval_chartPoly]

private theorem exists_nonzero_eval_minor {F σ : Type} [Field F] [Infinite F]
    {f g : MvPolynomial σ F} (h : LinearIndependent F ![f, g]) :
    ∃ x y : σ → F, eval x f * eval y g - eval x g * eval y f ≠ 0 := by
  have hf : f ≠ 0 := h.ne_zero 0
  obtain ⟨x, hx⟩ := (show Generically F fun x => eval x f ≠ 0 from
    ⟨f, hf, fun _ h => h⟩).exists_point
  refine ⟨x, ?_⟩
  by_contra! hzero
  apply (LinearIndependent.pair_iff' hf).mp h (eval x g / eval x f)
  apply MvPolynomial.funext
  intro y
  rw [smul_eq_C_mul, map_mul, eval_C, div_mul_eq_mul_div, div_eq_iff hx]
  exact (sub_eq_zero.mp (hzero y)).symm.trans (mul_comm _ _)

private theorem independent_pair_of_nonzero_minor {S : Type} {f g : S → k} {x y : S}
    (h : f x * g y - g x * f y ≠ 0) : LinearIndependent k ![f, g] := by
  have hf : f ≠ 0 := by
    intro hf
    simp [hf] at h
  apply (LinearIndependent.pair_iff' hf).mpr
  intro t ht
  have hx : t * f x = g x := congrFun ht x
  have hy : t * f y = g y := congrFun ht y
  apply h
  rw [← hx, ← hy]
  ring

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Finite ι] [IsAlgClosed k] [CharZero k]
  {θ : Q → ℤ}

private abbrev DiagonalFiber (d : D → k) :=
  {x : ChartVar a b → k // (∀ t, x (.inr (.inl t)) = d (.inl t)) ∧
    (∀ t, x (.inr (.inr (.inl t))) = d (.inr t))}

/-- Over a general diagonal, the evaluations of the basis sections on the chart
span at least two dimensions. -/
theorem generically_two_le_rank_chart
    (B : Module.Basis ι k (semiInvariants k (a + b) θ))
    (ha : a ≠ 0) (hb : b ≠ 0) (hext : genericExt a b k = 0)
    {A : CoordRep k Q (a + b)} (hA : Reduction.IsDimensionStable θ A)
    (hV : semiInvariants k (a + b) θ ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (a + b)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (a + b) θ, ¬ p ∣ f) :
    Generically k fun d : RepVar a ⊕ RepVar b → k =>
      2 ≤ Module.finrank k
        (rowSpan (fun i (x : {x : ChartVar a b → k //
          (∀ t, x (.inr (.inl t)) = d (.inl t)) ∧
          (∀ t, x (.inr (.inr (.inl t))) = d (.inr t))}) =>
            eval (chartMap x.val) (B i).val)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨f, hf, g, hg, hfg⟩ :=
    exists_independent_chartExtensionRestriction_of_stable ha hb hext hA hV hgcd
  let F := ChartDiagonalField k a b
  let R := MvPolynomial D k
  let : Infinite F := Infinite.of_injective _
    ((IsFractionRing.injective R F).comp (C_injective _ _))
  obtain ⟨u, v, huv⟩ := exists_nonzero_eval_minor hfg
  let e₁ : Z → W := Sum.inr ∘ Sum.inl
  let e₂ : Z → W := Sum.inr ∘ Sum.inr
  let pol := triangularPullback e₁ f * triangularPullback e₂ g -
    triangularPullback e₁ g * triangularPullback e₂ f
  let w : W → F := Sum.elim (fun i => algebraMap R F (X i)) (Sum.elim u v)
  have he₁ (s : MvPolynomial (RepVar (a + b)) k) :
      aeval w (triangularPullback e₁ s) = eval u (chartExtensionRestriction k a b s) := by
    rw [aeval_triangularPullback, eval_chartExtensionRestriction]
    rfl
  have he₂ (s : MvPolynomial (RepVar (a + b)) k) :
      aeval w (triangularPullback e₂ s) = eval v (chartExtensionRestriction k a b s) := by
    rw [aeval_triangularPullback, eval_chartExtensionRestriction]
    rfl
  have hpol : pol ≠ 0 := by
    intro hp
    apply huv
    have h : aeval w pol = 0 := by rw [hp, map_zero]
    simpa only [pol, map_sub, map_mul, he₁, he₂] using h
  have hgen : Generically k (fun w : W → k => eval w pol ≠ 0) :=
    ⟨pol, hpol, fun _ h => h⟩
  apply hgen.sum_elim.mono
  intro d hd
  obtain ⟨z, hz⟩ := hd.exists_point
  let x : DiagonalFiber d := ⟨triangularPoint d (z ∘ Sum.inl), fun _ => rfl, fun _ => rfl⟩
  let y : DiagonalFiber d := ⟨triangularPoint d (z ∘ Sum.inr), fun _ => rfl, fun _ => rfl⟩
  let V := semiInvariants k (a + b) θ
  let ψ : V →ₗ[k] (DiagonalFiber d → k) := LinearMap.pi fun t =>
    (aeval (chartMap t.val)).toLinearMap.comp V.subtype
  let S := rowSpan (ψ ∘ B)
  change 2 ≤ Module.finrank k S
  let : FiniteDimensional k S := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have hmem (p : V) : ψ p ∈ S := by
    rw [← B.sum_repr p, map_sum]
    exact S.sum_mem fun i _ => by
      rw [map_smul]
      exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  let f' : S := ⟨ψ ⟨f, hf⟩, hmem ⟨f, hf⟩⟩
  let g' : S := ⟨ψ ⟨g, hg⟩, hmem ⟨g, hg⟩⟩
  have hli : LinearIndependent k ![f', g'] := by
    apply LinearIndependent.of_comp S.subtype
    have he : S.subtype ∘ ![f', g'] = ![f'.val, g'.val] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    apply independent_pair_of_nonzero_minor (x := x) (y := y)
    change eval (chartMap x.val) f * eval (chartMap y.val) g -
      eval (chartMap x.val) g * eval (chartMap y.val) f ≠ 0
    change aeval (Sum.elim d z) pol ≠ 0 at hz
    have hx : triangularPoint (Sum.elim d z ∘ Sum.inl) (Sum.elim d z ∘ e₁) = x.val := rfl
    have hy : triangularPoint (Sum.elim d z ∘ Sum.inl) (Sum.elim d z ∘ e₂) = y.val := rfl
    simp only [pol, map_sub, map_mul, aeval_triangularPullback, aeval_eq_eval] at hz
    rwa [hx, hy] at hz
  simpa using hli.fintype_card_le_finrank

end Quiver.RepSpace
