/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import all AFPublic.Shared.RepresentationTheory.Quiver.Schofield.NormalizedMarked
import Mathlib.Tactic.FieldSimp

/-!
# Prescribing the quotient block of a generic marked chart
-/

public section

namespace Quiver.RepSpace

variable {Q k L : Type} [Quiver.{0} Q] [Field k] [Field L] [Algebra k L] {a b c : Q → ℕ}

/-- A generic marked point can prescribe a generic source chart using its raw blocks. -/
theorem exists_source_marked [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (p : MarkedPt a b c L) (hp : AlgebraicIndependent k (markedPtEquiv.symm p)) :
    ∃ q : MarkedPt a b c L, AlgebraicIndependent k (markedPtEquiv.symm q) ∧
      q.srcPt = ⟨p.S, p.AK, p.Z, p.X⟩ := by
  let q : MarkedPt a b c L := {p with
    S := fun i ↦ -p.S i
    Z := fun i j e ↦ ((p.M i).det * (p.M j).det)⁻¹ • (p.M j * p.Z i j e) }
  have hM := det_ne_zero_of_marked_independent p hp
  have hAQ : q.AQ = p.Z := by
    funext i j e
    have hd : (p.M i).det * (((p.M i).det * (p.M j).det)⁻¹ * (p.M j).det) = 1 := by
      field_simp [hM i, hM j]
    simp only [q, MarkedPt.AQ, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, hd, one_smul]
  refine ⟨q, ?_, ?_⟩
  · let x := markedPtEquiv.symm q
    let E := Algebra.adjoin k (Set.range x)
    let x₀ : MarkedVar a b c → E := fun i ↦
      ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
    let q₀ := markedPtEquiv x₀
    have hq₀ : q₀.map E.val = q := by
      apply markedPtEquiv.symm.injective
      rw [markedPtEquiv_symm_map]
      change E.val ∘ markedPtEquiv.symm (markedPtEquiv x₀) = x
      rw [Equiv.symm_apply_apply]
      rfl
    let p₀ := {q₀ with S := fun i ↦ -q₀.S i, Z := q₀.AQ}
    have hS : (fun i ↦ (-q₀.S i).map E.val) = p.S := by
      funext i
      have hi := congrArg (fun r : MarkedPt a b c L ↦ r.S i) hq₀
      change (q₀.S i).map E.val = -p.S i at hi
      rw [Matrix.map_neg _ (map_neg E.val), hi, neg_neg]
    have hZ : (fun i j e ↦ (q₀.AQ i j e).map E.val) = p.Z := by
      funext i j e
      have h := MarkedPt.AQ_map E.val.toRingHom q₀ i j e
      change (q₀.AQ i j e).map E.val = (q₀.map E.val).AQ i j e at h
      rw [h, hq₀, hAQ]
    have hmap : p₀.map E.val = p := by
      change ({q₀.map E.val with
        S := fun i ↦ (-q₀.S i).map E.val
        Z := fun i j e ↦ (q₀.AQ i j e).map E.val}) = p
      rw [hq₀, hS, hZ]
    apply algebraicIndependent_of_range_subset_adjoin hp
    rintro _ ⟨i, rfl⟩
    rw [← hmap, markedPtEquiv_symm_map]
    exact (markedPtEquiv.symm p₀ i).property
  · exact ChartPt.ext (funext fun i ↦ neg_neg (p.S i)) rfl hAQ rfl

end Quiver.RepSpace
