/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.RestrictionRank
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # The rank obstruction for interior map types -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {ι X Y K L σ τ : Type*} [Fintype ι] [Field K] [Field L]

/-- For orthogonal systems of scalar functions the two ranks sum to at most
the number of paired terms. The evaluation sets may be infinite. -/
theorem rank_add_rank_le_card_of_orthogonal (f : ι → X → L) (g : ι → Y → L)
    (h : ∀ x y, ∑ i, f i x * g i y = 0) :
    Module.finrank L (rowSpan f) + Module.finrank L (rowSpan g) ≤ Fintype.card ι := by
  let T := Fintype.linearCombination L f
  have hk : columnSpan g ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext x
    simpa only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, mul_comm] using h x y
  have hd := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hd
  let _ : FiniteDimensional L (rowSpan g) := FiniteDimensional.span_of_finite L
    (Set.finite_range g)
  rw [finrank_span_range_eq_finrank_span_range_flip g, ← hd]
  have ht : LinearMap.range T = rowSpan f := Fintype.range_linearCombination L f
  rw [ht]
  exact Nat.add_le_add_left (Submodule.finrank_mono hk) _

private theorem independent_pair_eval [Infinite K] (e : K →+* L)
    {p q : MvPolynomial τ K} (hi : LinearIndependent K ![p, q]) :
    LinearIndependent L ![fun x => e (eval x p), fun x => e (eval x q)] := by
  have hp : p ≠ 0 := hi.ne_zero 0
  obtain ⟨x, hx⟩ : ∃ x, eval x p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [map_zero, h])
  have he : e (eval x p) ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
  have hne : (fun y => e (eval y p)) ≠ 0 := fun h => he (congrFun h x)
  refine (LinearIndependent.pair_iff' hne).mpr ?_
  intro c hc
  have hc' : e (eval x q / eval x p) = c := by
    rw [map_div₀, div_eq_iff he]
    exact (congrFun hc x).symm
  apply (LinearIndependent.pair_iff' hp).mp hi (eval x q / eval x p)
  refine MvPolynomial.funext fun y ↦ ?_
  apply e.injective
  rw [smul_eq_C_mul, map_mul, eval_C, map_mul, hc']
  exact congrFun hc y

omit [Fintype ι] in
/-- Two independent polynomial images give rank at least two for the images
of a basis, also after embedding the evaluation values into a larger field. -/
theorem two_le_rank_of_independent_restrictions [Finite ι] {k : Type*} [Field k] [Infinite K]
    {V : Submodule k (MvPolynomial σ k)} (B : Module.Basis ι k V)
    (φ : MvPolynomial σ k →+* MvPolynomial τ K) (e : K →+* L)
    (hc : ∀ c : k, ∃ t : K, φ (C c) = C t)
    (hi : ∃ f ∈ V, ∃ g ∈ V, LinearIndependent K ![φ f, φ g]) :
    2 ≤ Module.finrank L (rowSpan (fun i x => e (eval x (φ (B i))))) := by
  let _ := Fintype.ofFinite ι
  let S := rowSpan (fun i x => e (eval x (φ (B i))))
  let _ : Module.Finite L S := FiniteDimensional.span_of_finite L (Set.finite_range _)
  have mem (f : V) : (fun x => e (eval x (φ f))) ∈ S := by
    let a : k →+* L := ((e.comp (eval (fun _ => 0))).comp φ).comp C
    have hex : (fun x => e (eval x (φ f))) =
        ∑ i, a (B.repr f i) • (fun x => e (eval x (φ (B i)))) := by
      have hf := congrArg V.subtype (B.sum_repr f)
      rw [map_sum] at hf
      funext x
      change e (eval x (φ (V.subtype f))) = _
      rw [← hf]
      simp only [map_sum, map_smul, smul_eq_C_mul, map_mul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.subtype_apply]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨t, ht⟩ := hc (B.repr f i)
      simp only [a, RingHom.comp_apply, ht, eval_C]
    rw [hex]
    exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨f, hf, g, hg, hfg⟩ := hi
  let u : Fin 2 → S := ![⟨_, mem ⟨f, hf⟩⟩, ⟨_, mem ⟨g, hg⟩⟩]
  have hu : LinearIndependent L u := by
    apply LinearIndependent.of_comp S.subtype
    have he : S.subtype ∘ u =
        ![fun x => e (eval x (φ f)), fun x => e (eval x (φ g))] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact independent_pair_eval e hfg
  simpa using hu.fintype_card_le_finrank

variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
variable {a b c : Q → ℕ} {θ η : Q → ℤ}

/-- Evaluation of each restricted basis section in a common overfield. -/
@[expose] def extensionBasisValues
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (e : ChartDiagonalField k a b →+* L) (i : ι)
    (x : AIdx b a → ChartDiagonalField k a b) : L :=
  e (eval x (chartExtensionRestriction k a b (B i)))

omit [Fintype ι] [IsAlgClosed k] [CharZero k] in
/-- Gcd one alone forces a nonzero restriction, even if a diagonal
summand has dimension zero. -/
theorem one_le_rank_extensionBasisValues [Finite ι] [Infinite k]
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (e : ChartDiagonalField k a b →+* L) (hext : genericExt a b k = 0)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f) :
    1 ≤ Module.finrank L (rowSpan (extensionBasisValues B e)) := by
  let _ := Fintype.ofFinite ι
  let _ : Infinite (ChartDiagonalField k a b) :=
    Infinite.of_injective _ ((IsFractionRing.injective (MvPolynomial (ChartDiagonalVar a b) k)
      (ChartDiagonalField k a b)).comp (C_injective _ _))
  let S := rowSpan (extensionBasisValues B e)
  let _ : Module.Finite L S := FiniteDimensional.span_of_finite L (Set.finite_range _)
  apply Nat.pos_of_ne_zero
  intro hz
  have hs : S = ⊥ := Submodule.finrank_eq_zero.mp hz
  have hb (i : ι) : chartExtensionRestriction k a b (B i) = 0 := by
    have hi : extensionBasisValues B e i = 0 :=
      hs.le (Submodule.subset_span (Set.mem_range_self i))
    refine MvPolynomial.funext fun x ↦ ?_
    apply e.injective
    rw [map_zero, map_zero]
    exact congrFun hi x
  have hD := chartDiagonal_surjective_of_genericExt_eq_zero hext
  refine not_isUnit_zero
    (chartExtensionRestriction_common_divisor_isUnit θ hD hV hgcd 0 ?_)
  intro f hf
  let V := semiInvariants k (fun i => a i + b i) θ
  have he := congrArg V.subtype (B.sum_repr ⟨f, hf⟩)
  rw [map_sum] at he
  rw [zero_dvd_iff]
  change chartExtensionRestriction k a b (V.subtype ⟨f, hf⟩) = 0
  rw [← he, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, smul_eq_C_mul, map_mul, Submodule.subtype_apply, hb, mul_zero]

omit [Fintype ι] in
/-- The extension evaluations of any basis span at least two dimensions
after any embedding of the diagonal field. -/
theorem two_le_rank_extensionBasisValues [Finite ι]
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (e : ChartDiagonalField k a b →+* L)
    (ha : a ≠ 0) (hb : b ≠ 0) (hext : genericExt a b k = 0)
    {A : CoordRep k Q (fun i => a i + b i)} (hA : Reduction.IsDimensionStable θ A)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f) :
    2 ≤ Module.finrank L (rowSpan (extensionBasisValues B e)) := by
  let _ : Infinite (ChartDiagonalField k a b) :=
    Infinite.of_injective _ ((IsFractionRing.injective (MvPolynomial (ChartDiagonalVar a b) k)
      (ChartDiagonalField k a b)).comp (C_injective _ _))
  refine two_le_rank_of_independent_restrictions B (chartExtensionRestriction k a b) e ?_
    (exists_independent_chartExtensionRestriction_of_stable ha hb hext hA hV hgcd)
  intro t
  refine ⟨algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _ (C t), ?_⟩
  simp [chartExtensionRestriction, chartGenericMap, chartCoefficientEquiv]

/-- An interior map type with vanishing dual-basis pairing requires at least
four sections. Both diagonal fields are embedded in the same field `L`. -/
theorem four_le_card_of_interior_pairing
    (B : Module.Basis ι k (semiInvariants k (fun i => a i + b i) θ))
    (D : Module.Basis ι k (semiInvariants k (fun i => b i + c i) η))
    (e : ChartDiagonalField k a b →+* L) (d : ChartDiagonalField k b c →+* L)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
    {A : CoordRep k Q (fun i => a i + b i)} (hA : Reduction.IsDimensionStable θ A)
    {W : CoordRep k Q (fun i => b i + c i)} (hW : Reduction.IsDimensionStable η W)
    (hV : semiInvariants k (fun i => a i + b i) θ ≠ ⊥)
    (hU : semiInvariants k (fun i => b i + c i) η ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial (RepVar (fun i => a i + b i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => a i + b i) θ, ¬ p ∣ f)
    (hgcd' : ∀ p : MvPolynomial (RepVar (fun i => b i + c i)) k,
      Irreducible p → ∃ f ∈ semiInvariants k (fun i => b i + c i) η, ¬ p ∣ f)
    (hpair : ∀ x y, ∑ i, extensionBasisValues B e i x * extensionBasisValues D d i y = 0) :
    4 ≤ Fintype.card ι := by
  have h₁ := two_le_rank_extensionBasisValues B e ha hb hab hA hV hgcd
  have h₂ := two_le_rank_extensionBasisValues D d hb hc hbc hW hU hgcd'
  exact (Nat.add_le_add h₁ h₂).trans (rank_add_rank_le_card_of_orthogonal _ _ hpair)

end Quiver.RepSpace
