/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! # Irreducibility of the Schofield polynomial along a source ray -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q k : Type} [Quiver.{0} Q] [Field k] {a b d : Q → ℕ}

private theorem zeroBlock_subrep [DecidableEq Q] (A : CoordRep k Q d) (v : Q) :
    ∃ J : Subrep (coordProd (k := k) (d₁ := a) (d₂ := d) (0 : CoordRep k Q a) A),
      ∀ i, Module.finrank k ↥(J.carrier i) = if i = v then a i else 0 := by
  classical
  let L (i : Q) := (coordinatePairEquiv (k := k) (a i) (d i)).toLinearMap.comp
    (LinearMap.inl k _ _)
  let U (i : Q) := if i = v then LinearMap.range (L i) else ⊥
  refine ⟨⟨U, ?_⟩, ?_⟩
  · intro i j r y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hu : U i ≤ LinearMap.range (L i) := by unfold U; split <;> simp
    obtain ⟨z, rfl⟩ := hu hx
    change coordProd (0 : CoordRep k Q a) A i j r (coordinatePairEquiv _ _ (z, 0)) ∈ U j
    rw [coordinatePairEquiv_coordProd]
    rw [zero_apply, LinearMap.zero_apply, map_zero]
    exact (coordinatePairEquiv (k := k) (a j) (d j)).map_zero.symm ▸ (U j).zero_mem
  · intro i
    have hi : Function.Injective (L i) := by
      intro x y he
      exact congrArg Prod.fst ((coordinatePairEquiv (a i) (d i)).injective he)
    change Module.finrank k (U i) = _
    by_cases h : i = v
    · subst v
      rw [show U i = LinearMap.range (L i) by simp [U], LinearMap.finrank_range_of_inj hi]
      simp
    · rw [show U i = ⊥ by simp [U, h]]
      simp [h]

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k]

private theorem zeroBlock_weight {θ : Q → ℤ}
    {f : MvPolynomial (RepVar (a + d)) k} (hf : f ∈ semiInvariants k (a + d) θ)
    (ha : ∀ i, 0 < a i) (A : CoordRep k Q d)
    (hne : eval (arrowCoords _ _ k (coordProd (0 : CoordRep k Q a) A)) f ≠ 0) :
    θ = 0 := by
  classical
  have ht := weight_eq_zero_of_eval_ne_zero hf _ hne
  have hv (v : Q) : θ v ≤ 0 := by
    obtain ⟨J, hJ⟩ := zeroBlock_subrep (a := a) A v
    have h := isSemistable_of_eval_ne_zero hf _ hne J
    have hw : θ v * (a v : ℤ) ≤ 0 := by simpa [weight, hJ, mul_ite] using h
    exact nonpos_of_mul_nonpos_left hw (by exact_mod_cast ha v)
  have he (v : Q) : θ v * ((a + d) v : ℤ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hv v) (by positivity)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => he i)).mp ht
  funext i
  exact (mul_eq_zero.mp (hz i (Finset.mem_univ _))).resolve_right
    (by have := ha i; simp only [Pi.add_apply, Nat.cast_eq_zero]; lia)

private theorem zeroBlock_factor {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {θ : Q → ℤ} {s : MvPolynomial (RepVar (a + d)) k}
    (hs : s ∈ semiInvariants k (a + d) θ) (hne : s ≠ 0)
    (ha : ∀ i, 0 < a i) (A : CoordRep k Q d)
    {f : MvPolynomial (RepVar (a + d)) k} (hf : f ∣ s) (hu : ¬ IsUnit f) :
    eval (arrowCoords _ _ k (coordProd (0 : CoordRep k Q a) A)) f = 0 := by
  obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu (ne_zero_of_dvd_ne_zero hne hf)
  obtain ⟨χ, hχ⟩ := exists_weight_of_irreducible_dvd hs hne hp (hd.trans hf)
  by_contra he
  have hz := zeroBlock_weight hχ ha A (ne_zero_of_dvd_ne_zero he (map_dvd _ hd))
  rw [hz] at hχ
  change p ∈ (semiInvariants k (a + d) 0 : Set _) at hχ
  rw [semiInvariants_zero_eq_range_C hQ] at hχ
  obtain ⟨c, rfl⟩ := hχ
  have hc : c ≠ 0 := fun h => hp.ne_zero (by rw [h, map_zero])
  exact hp.not_isUnit (hc.isUnit.map C)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] in
/-- Restrict to a block diagonal source, substituting polynomials into the second block. -/
def sourceBlockSubstitution (y : RepVar d → MvPolynomial (RepVar a) k) :
    MvPolynomial (RepVar (a + d)) k →ₐ[k] MvPolynomial (RepVar a) k :=
  aeval fun r =>
    let i := r.1.1
    let j := r.1.2.1
    let u := r.1.2.2
    Matrix.fromBlocks
      (Matrix.of fun (v : Fin (a j)) (w : Fin (a i)) => X ⟨⟨i, j, u⟩, v, w⟩)
      0 0 (Matrix.of fun (v : Fin (d j)) (w : Fin (d i)) => y ⟨⟨i, j, u⟩, v, w⟩)
      (finSumFinEquiv.symm r.2.1) (finSumFinEquiv.symm r.2.2)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] in
theorem eval_sourceBlockSubstitution (A : CoordRep k Q d) (U : CoordRep k Q a)
    (y : RepVar d → MvPolynomial (RepVar a) k)
    (hy : ∀ i, eval (arrowCoords a a k U) (y i) = arrowCoords d d k A i)
    (f : MvPolynomial (RepVar (a + d)) k) :
    eval (arrowCoords a a k U) (sourceBlockSubstitution y f) =
      eval (arrowCoords _ _ k (coordProd U A)) f := by
  have he : (eval (arrowCoords a a k U)).comp (sourceBlockSubstitution y).toRingHom =
      eval (arrowCoords _ _ k (coordProd U A)) := by
    apply ringHom_ext
    · simp [sourceBlockSubstitution]
    · rintro ⟨⟨i, j, r⟩, v, w⟩
      obtain ⟨v, rfl⟩ := (finSumFinEquiv (m := a j) (n := d j)).surjective v
      obtain ⟨w, rfl⟩ := (finSumFinEquiv (m := a i) (n := d i)).surjective w
      cases v <;> cases w
      · simp [sourceBlockSubstitution, arrowCoords]
      · simp [sourceBlockSubstitution, arrowCoords]
      · simp [sourceBlockSubstitution, arrowCoords]
      · rename_i v w
        simpa [sourceBlockSubstitution, arrowCoords] using hy ⟨⟨i, j, r⟩, v, w⟩
  exact DFunLike.congr_fun he f

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] in
/-- Restrict to a block diagonal source, fixing the second block. -/
def sourceBlockRestriction (A : CoordRep k Q d) :
    MvPolynomial (RepVar (a + d)) k →ₐ[k] MvPolynomial (RepVar a) k :=
  sourceBlockSubstitution (C ∘ arrowCoords d d k A)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] in
theorem eval_sourceBlockRestriction (A : CoordRep k Q d) (U : CoordRep k Q a)
    (f : MvPolynomial (RepVar (a + d)) k) :
    eval (arrowCoords a a k U) (sourceBlockRestriction A f) =
      eval (arrowCoords _ _ k (coordProd U A)) f :=
  eval_sourceBlockSubstitution A U (C ∘ arrowCoords d d k A) (fun _ => eval_C _) f

private theorem sourceBlock_associated {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : ∀ i, 0 < a i) (B : CoordRep k Q b)
    (τ : AIdx a b ≃ VIdx a b) (τ' : AIdx d b ≃ VIdx d b)
    (τs : AIdx (a + d) b ≃ VIdx (a + d) b)
    (hi : schofieldPolyLeft τ B ≠ 0)
    (A : CoordRep k Q d) (hA : schofieldDet τ' A B ≠ 0) :
    ∃ φ : MvPolynomial (RepVar (a + d)) k →ₐ[k] MvPolynomial (RepVar a) k,
      Associated (φ (schofieldPolyLeft τs B)) (schofieldPolyLeft τ B) ∧
        ∀ f, f ∣ schofieldPolyLeft τs B → IsUnit (φ f) → IsUnit f := by
  let φ := sourceBlockRestriction (a := a) A
  let s := schofieldPolyLeft τs B
  obtain ⟨ε, hε⟩ := schofieldDet_prod_left (k := k) τs τ τ'
  have he : φ s = schofieldPolyLeft τ B * C ((ε : ℤ) * schofieldDet τ' A B : k) := by
    refine MvPolynomial.funext fun x ↦ ?_
    let U : CoordRep k Q a := (arrowCoords a a k).symm x
    have hx : arrowCoords a a k U = x := LinearEquiv.apply_symm_apply _ _
    rw [← hx, map_mul, eval_C, eval_schofieldPolyLeft]
    change eval (arrowCoords a a k U) (sourceBlockRestriction A (schofieldPolyLeft τs B)) = _
    rw [eval_sourceBlockRestriction A U]
    refine (eval_schofieldPolyLeft τs (coordProd U A) B).trans ((hε U A B).trans ?_)
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  have hc : IsUnit ((ε : ℤ) * schofieldDet τ' A B : k) :=
    (ε.isUnit.map (Int.castRingHom k)).mul hA.isUnit
  have hass : Associated (φ s) (schofieldPolyLeft τ B) := by
    rw [he, mul_comm]
    exact (associated_unit_mul_right _ _ (hc.map C)).symm
  have hs : s ≠ 0 := fun h => (hass.ne_zero_iff.mpr hi) (by rw [h, map_zero])
  have hu {f} (hf : f ∣ s) (h : IsUnit (φ f)) : IsUnit f := by
    by_contra hn
    have hz := zeroBlock_factor hQ (schofieldPolyLeft_mem_semiInvariants τs B) hs ha A hf hn
    rw [← eval_sourceBlockRestriction] at hz
    exact (h.map _).ne_zero hz
  exact ⟨φ, hass, fun _ => hu⟩

private theorem perp_nsmul (B : CoordRep k Q b) (τ : AIdx a b ≃ VIdx a b)
    (hi : schofieldPolyLeft τ B ≠ 0) (m : ℕ)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    ∃ U : CoordRep k Q (m • a), schofieldDet τm U B ≠ 0 := by
  have he := eulerForm_eq_zero_of_schofieldIndex τ
  have hu : ∃ U : CoordRep k Q a, schofieldDet τ U B ≠ 0 := by
    by_contra! h
    apply hi
    refine MvPolynomial.funext fun x ↦ ?_
    let U : CoordRep k Q a := (arrowCoords a a k).symm x
    have hx : arrowCoords a a k U = x := LinearEquiv.apply_symm_apply _ _
    rw [← hx, eval_schofieldPolyLeft, h, map_zero]
  obtain ⟨U, hU⟩ := hu
  induction m with
  | zero =>
    revert τm
    rw [zero_smul]
    intro τm
    refine ⟨0, (schofieldDet_ne_zero_iff _ _ _).mpr ?_⟩
    apply eq_bot_iff.mpr
    intro x _
    rw [Submodule.mem_bot]
    funext i
    refine LinearMap.ext fun u ↦ ?_
    have hu : u = 0 := Subsingleton.elim (α := Fin 0 → k) _ _
    rw [hu, map_zero, map_zero]
  | succ m ih =>
    revert τm
    rw [succ_nsmul, add_comm]
    intro τm
    obtain ⟨τ'⟩ := exists_schofieldIndex_nsmul he m
    obtain ⟨V, hV⟩ := ih τ'
    obtain ⟨ε, hε⟩ := schofieldDet_prod_left (k := k) τm τ τ'
    refine ⟨coordProd U V, ?_⟩
    rw [hε]
    intro hz
    have h := congrArg (fun x : k => ε⁻¹ • x) hz
    rw [inv_smul_smul, smul_zero] at h
    exact mul_ne_zero hU hV h

/-- Restriction to one free source block recovers the original polynomial
up to a unit and reflects units on every divisor of the scaled determinant. -/
theorem exists_source_restriction_nsmul {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : ∀ i, 0 < a i) (B : CoordRep k Q b) (τ : AIdx a b ≃ VIdx a b)
    (hi : schofieldPolyLeft τ B ≠ 0) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    ∃ φ : MvPolynomial (RepVar (m • a)) k →ₐ[k] MvPolynomial (RepVar a) k,
      Associated (φ (schofieldPolyLeft τm B)) (schofieldPolyLeft τ B) ∧
        ∀ f, f ∣ schofieldPolyLeft τm B → IsUnit (φ f) → IsUnit f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  revert τm
  rw [succ_nsmul, add_comm]
  intro τm
  obtain ⟨τ'⟩ := exists_schofieldIndex_nsmul (eulerForm_eq_zero_of_schofieldIndex τ) m
  obtain ⟨V, hV⟩ := perp_nsmul B τ hi m τ'
  exact sourceBlock_associated hQ ha B τ τ' τm hi V hV

/-- For every positive multiple of a sincere source dimension, the Schofield
polynomial at the same target is irreducible if the original polynomial is. -/
theorem irreducible_schofieldPolyLeft_nsmul {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : ∀ i, 0 < a i) (B : CoordRep k Q b) (τ : AIdx a b ≃ VIdx a b)
    (hi : Irreducible (schofieldPolyLeft τ B)) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) : Irreducible (schofieldPolyLeft τm B) := by
  obtain ⟨φ, he, hu⟩ := exists_source_restriction_nsmul hQ ha B τ hi.ne_zero m hm τm
  have hirr := he.irreducible_iff.mpr hi
  refine ⟨fun h => hirr.not_isUnit (h.map φ), ?_⟩
  intro f g hfg
  rcases hirr.isUnit_or_isUnit ((congrArg φ hfg).trans (map_mul φ f g)) with h | h
  · exact Or.inl (hu _ (hfg ▸ dvd_mul_right _ _) h)
  · exact Or.inr (hu _ (hfg ▸ dvd_mul_left _ _) h)

/-- The same restriction excludes a repeated factor at every positive scale. -/
theorem squarefree_schofieldPolyLeft_nsmul {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : ∀ i, 0 < a i) (B : CoordRep k Q b) (τ : AIdx a b ≃ VIdx a b)
    (hi : Squarefree (schofieldPolyLeft τ B)) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) : Squarefree (schofieldPolyLeft τm B) := by
  obtain ⟨φ, he, hu⟩ := exists_source_restriction_nsmul hQ ha B τ hi.ne_zero m hm τm
  intro f hf
  apply hu f ((dvd_mul_right f f).trans hf)
  apply (he.squarefree_iff.mpr hi) (φ f)
  rw [← map_mul]
  exact map_dvd φ hf

private theorem diagonal_step {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : ∀ i, 0 < a i)
    (τ : AIdx a b ≃ VIdx a b) (τ' : AIdx d b ≃ VIdx d b)
    (τs : AIdx (a + d) b ≃ VIdx (a + d) b)
    (ψ : MvPolynomial (RepVar d) k →ₐ[k] MvPolynomial (RepVar a) k) :
    ∃ φ : MvPolynomial (RepVar (a + d)) k →ₐ[k] MvPolynomial (RepVar a) k,
      (∀ B : CoordRep k Q b, Associated (φ (schofieldPolyLeft τs B))
        (schofieldPolyLeft τ B * ψ (schofieldPolyLeft τ' B))) ∧
      ∀ B : CoordRep k Q b, schofieldPolyLeft τs B ≠ 0 →
        ∀ f, f ∣ schofieldPolyLeft τs B → IsUnit (φ f) → IsUnit f := by
  let y := fun i => ψ (X i)
  let φ := sourceBlockSubstitution y
  let V := fun U => (arrowCoords d d k).symm fun i => eval (arrowCoords a a k U) (y i)
  have hy (U) (i) : eval (arrowCoords a a k U) (y i) = arrowCoords d d k (V U) i :=
    by simp [V]
  refine ⟨φ, ?_, ?_⟩
  · intro B
    obtain ⟨ε, hε⟩ := schofieldDet_prod_left (k := k) τs τ τ'
    have he : φ (schofieldPolyLeft τs B) = C ((ε : ℤ) : k) *
        (schofieldPolyLeft τ B * ψ (schofieldPolyLeft τ' B)) := by
      refine MvPolynomial.funext fun x ↦ ?_
      let U : CoordRep k Q a := (arrowCoords a a k).symm x
      have hx : arrowCoords a a k U = x := LinearEquiv.apply_symm_apply _ _
      have hv : (eval (arrowCoords a a k U)).comp ψ.toRingHom =
          eval (arrowCoords d d k (V U)) := by
        apply ringHom_ext
        · intro c
          simp
        · intro i
          rw [RingHom.comp_apply, eval_X]
          exact hy U i
      have h := DFunLike.congr_fun hv (schofieldPolyLeft τ' B)
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h
      rw [← hx, map_mul, eval_C, map_mul, h, eval_schofieldPolyLeft τ U B,
        eval_schofieldPolyLeft τ' (V U) B]
      unfold φ
      rw [eval_sourceBlockSubstitution (V U) U y (hy U), eval_schofieldPolyLeft]
      simpa only [Units.smul_def, zsmul_eq_mul] using hε U (V U) B
    rw [he]
    exact (associated_unit_mul_right _ _ ((ε.isUnit.map (Int.castRingHom k)).map C)).symm
  · intro B hn f hf hu
    by_contra hf'
    have hz := zeroBlock_factor hQ (schofieldPolyLeft_mem_semiInvariants τs B) hn ha
      (V 0) hf hf'
    rw [← eval_sourceBlockSubstitution (V 0) 0 y (hy 0)] at hz
    exact (hu.map _).ne_zero hz

/-- A single substitution works simultaneously at all targets. Restriction
to identical source blocks gives powers and reflects units on divisors. -/
theorem exists_diagonal_source_restriction {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (ha : ∀ i, 0 < a i) (τ : AIdx a b ≃ VIdx a b) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    ∃ φ : MvPolynomial (RepVar (m • a)) k →ₐ[k] MvPolynomial (RepVar a) k,
      (∀ B : CoordRep k Q b, Associated (φ (schofieldPolyLeft τm B))
        (schofieldPolyLeft τ B ^ m)) ∧
      ∀ B : CoordRep k Q b, schofieldPolyLeft τm B ≠ 0 →
        ∀ f, f ∣ schofieldPolyLeft τm B → IsUnit (φ f) → IsUnit f := by
  induction m, hm using Nat.le_induction with
  | base =>
    revert τm
    rw [show Nat.succ 0 = 1 from rfl, one_smul]
    intro τm
    obtain ⟨c, hc, h⟩ := schofieldPolyLeft_changeIndex (k := k) τ τm
    refine ⟨AlgHom.id _ _, fun B => ?_, fun _ _ _ _ hu => hu⟩
    rw [AlgHom.id_apply, h, smul_eq_C_mul, pow_one]
    exact (associated_unit_mul_right _ _ (hc.isUnit.map C)).symm
  | succ m hm ih =>
    obtain ⟨τ'⟩ := exists_schofieldIndex_nsmul (eulerForm_eq_zero_of_schofieldIndex τ) m
    obtain ⟨ψ, he, _⟩ := ih τ'
    revert τm
    rw [succ_nsmul, add_comm]
    intro τm
    obtain ⟨φ, hφ, hu⟩ := diagonal_step hQ ha τ τ' τm ψ
    refine ⟨φ, fun B => (hφ B).trans ?_, hu⟩
    rw [pow_succ']
    exact Associated.mul_left _ (he B)

/-- Gcd one for the original determinant evaluations implies gcd one for
all positive multiples. No spanning hypothesis at the larger dimension is needed. -/
theorem isUnit_of_dvd_all_schofieldPolyLeft_nsmul {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (τ : AIdx a b ≃ VIdx a b)
    (hn : ∃ B : CoordRep k Q b, schofieldPolyLeft τ B ≠ 0)
    (hg : ∀ f : MvPolynomial (RepVar a) k, Irreducible f →
      ∃ B : CoordRep k Q b, ¬ f ∣ schofieldPolyLeft τ B)
    (m : ℕ) (hm : 0 < m) (τm : AIdx (m • a) b ≃ VIdx (m • a) b)
    (g : MvPolynomial (RepVar (m • a)) k)
    (hd : ∀ B : CoordRep k Q b, g ∣ schofieldPolyLeft τm B) : IsUnit g := by
  obtain ⟨φ, he, hu⟩ := exists_diagonal_source_restriction (k := k) hQ ha τ m hm τm
  obtain ⟨B, hB⟩ := hn
  have hn' := (he B).ne_zero_iff.mpr (pow_ne_zero _ hB)
  apply hu B (fun hz => hn' (by rw [hz, map_zero])) g (hd B)
  by_contra hnu
  obtain ⟨f, hf, hfg⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (ne_zero_of_dvd_ne_zero hn' (map_dvd φ (hd B)))
  obtain ⟨D, hD⟩ := hg f hf
  exact hD (hf.prime.dvd_of_dvd_pow ((hfg.trans (map_dvd φ (hd D))).trans (he D).dvd))

end Quiver.RepSpace
