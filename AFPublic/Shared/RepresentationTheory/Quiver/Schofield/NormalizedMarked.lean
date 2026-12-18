/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Prescribing the image block in a marked chart

On the marked open set the image block can be prescribed by solving for the
raw arrow entries. Algebraic independence of the resulting image coordinates
implies independence of the raw chart entries.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q k L : Type} [Quiver.{0} Q] [Field k] [Field L] [Algebra k L] {a b c : Q → ℕ}

/-- Invertibility of the marked matrices allows any prescribed image arrow block. -/
theorem exists_normalized_of_det_ne_zero (p : MarkedPt a b c L)
    (hM : ∀ i, (p.M i).det ≠ 0) :
    ∃ Z : ∀ i j, (i ⟶ j) → Matrix (Fin (b j)) (Fin (b i)) L,
      ({p with Z := Z}).BI = p.Z := by
  let Z (i j : Q) (e : i ⟶ j) :=
    (p.M j).det⁻¹ • ((p.M i).det⁻¹ • (p.Z i j e * p.M i))
  refine ⟨Z, ?_⟩
  funext i j e
  change (p.M j).det • (Z i j e * (p.M i).adjugate) = p.Z i j e
  simp only [Z, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, mul_assoc, inv_mul_cancel₀ (hM i), mul_one,
    mul_inv_cancel₀ (hM j), one_smul]

private theorem markedPtEquiv_symm_map {R S : Type} (p : MarkedPt a b c R) (f : R → S) :
    markedPtEquiv.symm (p.map f) = f ∘ markedPtEquiv.symm p := by
  funext t
  rcases t with t | (t | (t | (t | (t | (t | (t | t)))))) <;> rfl

private theorem algebraicIndependent_of_range_subset_adjoin {ι : Type} [Finite ι]
    {x y : ι → L} (hy : AlgebraicIndependent k y)
    (h : Set.range y ⊆ Algebra.adjoin k (Set.range x)) : AlgebraicIndependent k x := by
  let E := Algebra.adjoin k (Set.range x)
  let x₀ : ι → E := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let y₀ : ι → E := fun i => ⟨y i, h (Set.mem_range_self i)⟩
  have hy₀ : AlgebraicIndependent k y₀ := AlgebraicIndependent.of_comp E.val hy
  have hrange : Set.range x₀ = ((↑) : E → L) ⁻¹' Set.range x := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  have htop : Algebra.adjoin k (Set.range x₀) = ⊤ := by
    rw [hrange, Algebra.adjoin_adjoin_coe_preimage]
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x₀)) E := ⟨fun z => by
    have hz : z ∈ Algebra.adjoin k (Set.range x₀) := by
      rw [htop]
      exact Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : Algebra.adjoin k (Set.range x₀))⟩
  have hx₀ : AlgebraicIndependent k x₀ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x₀
      hy₀.cardinalMk_le_trdeg).1
  exact hx₀.map' (f := E.val) Subtype.val_injective

/-- Replacing the raw arrow block by an independent image block certifies that
the raw chart entries themselves are algebraically independent. -/
theorem algebraicIndependent_of_marked_BI [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (p : MarkedPt a b c L)
    (hp : AlgebraicIndependent k (markedPtEquiv.symm {p with Z := p.BI})) :
    AlgebraicIndependent k (markedPtEquiv.symm p) := by
  let x := markedPtEquiv.symm p
  let E := Algebra.adjoin k (Set.range x)
  let x₀ : MarkedVar a b c → E := fun i =>
    ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let p₀ := markedPtEquiv x₀
  have hp₀ : p₀.map E.val = p := by
    apply markedPtEquiv.symm.injective
    rw [markedPtEquiv_symm_map]
    change E.val ∘ markedPtEquiv.symm (markedPtEquiv x₀) = x
    rw [Equiv.symm_apply_apply]
    rfl
  have hBI : (fun i j e => (p₀.BI i j e).map E.val) = p.BI := by
    funext i j e
    exact (MarkedPt.BI_map E.val.toRingHom p₀ i j e).trans
      (congrArg (fun q : MarkedPt a b c L => q.BI i j e) hp₀)
  have hmap : ({p₀ with Z := p₀.BI}).map E.val = {p with Z := p.BI} := by
    change {p₀.map E.val with Z := fun i j e => (p₀.BI i j e).map E.val} = _
    rw [hp₀, hBI]
  apply algebraicIndependent_of_range_subset_adjoin hp
  rintro _ ⟨i, rfl⟩
  rw [← hmap, markedPtEquiv_symm_map]
  exact (markedPtEquiv.symm {p₀ with Z := p₀.BI} i).property

/-- Every marked vertex determinant is nonzero at an algebraically independent point. -/
theorem det_ne_zero_of_marked_independent (p : MarkedPt a b c L)
    (hp : AlgebraicIndependent k (markedPtEquiv.symm p)) (i : Q) : (p.M i).det ≠ 0 := by
  let P := MvPolynomial (MarkedVar a b c) k
  let m := (markedPtEquiv (X : MarkedVar a b c → P)).M i
  have he {K : Type} [Field K] [Algebra k K] (q : MarkedPt a b c K) :
      aeval (markedPtEquiv.symm q) m.det = (q.M i).det := by
    change (aeval (markedPtEquiv.symm q) : P →ₐ[k] K).toRingHom m.det = _
    rw [RingHom.map_det]
    congr 1
    ext r s
    exact aeval_X _ _
  have hne : m.det ≠ 0 := by
    let q : MarkedPt a b c k := ⟨0, 0, fun _ => 1, 0, 0, 0, 0, 0⟩
    intro hz
    have hh := he q
    rw [hz, map_zero] at hh
    exact zero_ne_one (by simpa only [q, Matrix.det_one] using hh)
  exact fun h => hne (hp.eq_zero_of_aeval_eq_zero _ ((he p).trans h))

end Quiver.RepSpace
