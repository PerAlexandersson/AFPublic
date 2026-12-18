/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupport
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.UniversalExtension
public import Mathlib.CategoryTheory.Types.Basic

/-! # Source calculations for zero-support deletion -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w t t'

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- The arrow-entry coordinates remaining after deleting a zero vertex. -/
def deleteRepVarEquiv (a : Q → ℕ) (v : Q) (hv : a v = 0) :
    RepVar (fun i : DeletedVertex v ↦ a i.val) ≃ RepVar a := by
  classical
  refine Equiv.ofBijective
    (fun x ↦ ⟨⟨x.1.1.val, x.1.2.1.val, x.1.2.2⟩, x.2.1, x.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨i, j, e⟩, r, s⟩ ⟨⟨i', j', e'⟩, r', s'⟩ h
    cases i; cases j; cases i'; cases j'
    cases h
    rfl
  · rintro ⟨⟨i, j, e⟩, r, s⟩
    have hi : i ≠ v := by
      rintro rfl
      simpa [hv] using s.isLt
    have hj : j ≠ v := by
      rintro rfl
      simpa [hv] using r.isLt
    exact ⟨⟨⟨⟨i, hi⟩, ⟨j, hj⟩, e⟩, r, s⟩, rfl⟩

section CharacterSpaces

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q]
variable {a b : Q → ℕ} (v : Q) (hv : a v = 0)

/-- Restrict a change of bases to the remaining vertices. -/
def deleteGauge (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k)) :
    GaugeGroup k (DeletedVertex v) (fun i ↦ Fin (a i.val) → k) := fun i ↦ g i.val

/-- Extend a change of bases by the identity at the deleted vertex. -/
def extendGauge (g : GaugeGroup k (DeletedVertex v) (fun i ↦ Fin (a i.val) → k)) :
    GaugeGroup k Q (fun i ↦ Fin (a i) → k) :=
  fun i ↦ if hi : i ≠ v then g ⟨i, hi⟩ else LinearEquiv.refl k _

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
include hv in
private theorem weightCharacter_delete (θ : Q → ℤ)
    (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k)) :
    weightCharacter (fun i : DeletedVertex v ↦ θ i.val) (deleteGauge v g) =
      weightCharacter θ g := by
  have : Subsingleton (Fin (a v) → k) := coordinate_subsingleton_of_eq_zero a v hv
  have hg : g v = LinearEquiv.refl k _ := Subsingleton.elim _ _
  unfold weightCharacter deleteGauge
  rw [← Finset.prod_subtype (Finset.univ.erase v) (by simp)
    (fun i ↦ LinearEquiv.det (g i) ^ θ i)]
  simp [hg]

omit [DecidableEq Q] in
private theorem mem_semiInvariants_eval [Infinite k] (θ : Q → ℤ)
    (p : MvPolynomial (RepVar a) k) :
    p ∈ semiInvariants k a θ ↔
      ∀ (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k)) (A : CoordRep k Q a),
        MvPolynomial.eval (arrowCoords a a k (g⁻¹ • A)) p =
          (weightCharacter θ g : k) * MvPolynomial.eval (arrowCoords a a k A) p := by
  constructor
  · intro hp g A
    have he := congrArg (MvPolynomial.eval (arrowCoords a a k A)) (hp g)
    simpa [eval_polynomialGaugePullback, inverseGaugeCoords_apply] using he
  · intro hp g
    refine MvPolynomial.funext fun x ↦ ?_
    let A : CoordRep k Q a := (arrowCoords a a k).symm x
    have hx : arrowCoords a a k A = x := (arrowCoords a a k).apply_symm_apply x
    rw [← hx, eval_polynomialGaugePullback, inverseGaugeCoords_apply, MvPolynomial.smul_eval]
    exact hp g A

/-- Renaming arrow coordinates identifies the complete weight spaces, with no spanning input. -/
theorem deletePolynomial_mem_iff [Infinite k] (θ : Q → ℤ)
    (p : MvPolynomial (RepVar (fun i : DeletedVertex v ↦ a i.val)) k) :
    MvPolynomial.rename (deleteRepVarEquiv a v hv) p ∈ semiInvariants k a θ ↔
      p ∈ semiInvariants k (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ θ i.val) := by
  classical
  have : Subsingleton (Fin (a v) → k) := coordinate_subsingleton_of_eq_zero a v hv
  let R := deleteVertexEquiv (k := k) (V := fun i ↦ Fin (a i) → k) v
  have evalR (B : CoordRep k Q a) :
      MvPolynomial.eval (arrowCoords a a k B)
          (MvPolynomial.rename (deleteRepVarEquiv a v hv) p) =
        MvPolynomial.eval
          (arrowCoords (fun i : DeletedVertex v ↦ a i.val) _ k (R B)) p := by
    rw [MvPolynomial.eval_rename]
    rfl
  rw [mem_semiInvariants_eval, mem_semiInvariants_eval]
  constructor
  · intro hp g A
    let g' := extendGauge v g
    let A' : CoordRep k Q a := R.symm A
    have hg : deleteGauge v g' = g := by
      ext i x
      simp [deleteGauge, g', extendGauge, i.property]
    have ht : R (g'⁻¹ • A') = g⁻¹ • A := by
      change (deleteGauge v g')⁻¹ • R A' = _
      rw [hg, LinearEquiv.apply_symm_apply]
    calc
      _ = MvPolynomial.eval
          (arrowCoords (fun i : DeletedVertex v ↦ a i.val) _ k (R (g'⁻¹ • A'))) p :=
        congrArg (fun B : CoordRep k (DeletedVertex v) (fun i ↦ a i.val) ↦
          MvPolynomial.eval (arrowCoords _ _ k B) p) ht.symm
      _ = _ := (evalR (g'⁻¹ • A')).symm
      _ = _ := hp g' A'
      _ = _ := by
        rw [← weightCharacter_delete v hv θ g', hg, evalR A']
        exact congrArg (fun B : CoordRep k (DeletedVertex v) (fun i ↦ a i.val) ↦
          (weightCharacter (fun i : DeletedVertex v ↦ θ i.val) g : k) *
            MvPolynomial.eval (arrowCoords _ _ k B) p) (R.apply_symm_apply A)
  · intro hp g A
    calc
      _ = _ := evalR (g⁻¹ • A)
      _ = _ := hp (deleteGauge v g) (R A)
      _ = _ := by rw [weightCharacter_delete v hv θ g, ← evalR A]

/-- The linear equivalence of complete semi-invariant spaces under zero-support deletion. -/
def deleteSemiInvariantsEquiv [Infinite k] (θ : Q → ℤ) :
    semiInvariants k (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ θ i.val) ≃ₗ[k]
      semiInvariants k a θ := by
  let e := (MvPolynomial.renameEquiv k (deleteRepVarEquiv a v hv)).toLinearEquiv
  have he : (semiInvariants k (fun i : DeletedVertex v ↦ a i.val)
      (fun i ↦ θ i.val)).map e.toLinearMap = semiInvariants k a θ := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (deletePolynomial_mem_iff v hv θ q).mpr hq
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      apply (deletePolynomial_mem_iff v hv θ (e.symm p)).mp
      change e (e.symm p) ∈ _
      simpa only [e.apply_symm_apply] using hp
  exact e.ofSubmodules _ _ he

/-- The right Euler weight restricts correctly when the target dimension also vanishes. -/
theorem eulerWeightRight_deleteVertex (hb : b v = 0) (i : DeletedVertex v) :
    eulerWeightRight (fun j : DeletedVertex v ↦ b j.val) i = eulerWeightRight b i.val := by
  classical
  simp only [eulerWeightRight_apply]
  congr 1
  exact sum_deleteVertex v (fun j ↦ (Fintype.card (i.val ⟶ j) : ℤ) * b j) (by simp [hb])

include hv in
/-- Simultaneous zero support admits literal vertex deletion and preserves the circle pairing. -/
theorem circ_deleteVertex [Infinite k] (hb : b v = 0) :
    circ k (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) = circ k a b := by
  classical
  unfold circ
  rw [funext (eulerWeightRight_deleteVertex v hb)]
  exact (deleteSemiInvariantsEquiv (k := k) v hv (eulerWeightRight b)).finrank_eq

include hv in
/-- For a zero source vertex, determinantal spanning on the remaining quiver supplies a
nonnegative projected target with the same weight on the remaining source support.
The complete circle coefficient is preserved. -/
theorem exists_circ_deleteVertex_of_zero_source [Infinite k]
    (hDS : DeterminantalSpanning k (fun i : DeletedVertex v ↦ a i.val))
    (hpos : 0 < circ k a b) :
    ∃ b' : DeletedVertex v → ℕ,
      (∀ i : DeletedVertex v, a i.val ≠ 0 →
        eulerWeightRight b' i = eulerWeightRight b i.val) ∧
      circ k (fun i : DeletedVertex v ↦ a i.val) b' = circ k a b := by
  let θ : DeletedVertex v → ℤ := fun i ↦ eulerWeightRight b i.val
  have hθ : semiInvariants k (fun i : DeletedVertex v ↦ a i.val) θ ≠ ⊥ := by
    intro hbot
    have he := (deleteSemiInvariantsEquiv (k := k) v hv (eulerWeightRight b)).finrank_eq
    change Module.finrank k (semiInvariants k (fun i : DeletedVertex v ↦ a i.val) θ) =
      circ k a b at he
    rw [hbot, finrank_bot] at he
    lia
  obtain ⟨b', _, hw, _⟩ := hDS θ hθ
  refine ⟨b', fun i hi ↦ (hw i hi).symm, ?_⟩
  unfold circ
  rw [semiInvariants_eq_of_weight_eq_on_support _ _ _ (fun i hi ↦ (hw i hi).symm)]
  exact (deleteSemiInvariantsEquiv (k := k) v hv (eulerWeightRight b)).finrank_eq

end CharacterSpaces

end Quiver.RepSpace.Reduction
