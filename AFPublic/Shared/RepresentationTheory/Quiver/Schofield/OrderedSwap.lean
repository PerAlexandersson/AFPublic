/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedField
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.FieldTheory.OneRelation

/-!
# Independence of the second pair of flags

The two middle arrow blocks can be recovered from the second flags when
the middle frame matrices are invertible.
-/

public section

namespace Quiver.RepSpace.OrderedPt

variable {Q : Type} [Quiver.{0} Q] {a b c : Q → ℕ}

private def ofFlags {K : Type} [Field K]
    (M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (A : ChartPt a b K) (B : ChartPt b c K) : OrderedPt a b c K :=
  ⟨A, B, M, A.X, B.X, 0⟩

private theorem other_flags_twice {K : Type} [Field K] (p : OrderedPt a b c K)
    (hm : ∀ i, (p.M i).det ≠ 0) :
    (ofFlags p.M p.otherSrc p.otherTgt).otherSrc = { p.src with X := p.X } ∧
      (ofFlags p.M p.otherSrc p.otherTgt).otherTgt = { p.tgt with X := p.Y } := by
  have hu (i : Q) : IsUnit (p.M i).det := isUnit_iff_ne_zero.mpr (hm i)
  constructor
  · apply ChartPt.ext
    · rfl
    · rfl
    · funext i j h
      change (p.M j)⁻¹ * (p.M j * p.src.B i j h * (p.M i)⁻¹) * p.M i = _
      calc
        _ = ((p.M j)⁻¹ * p.M j) * p.src.B i j h * ((p.M i)⁻¹ * p.M i) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [Matrix.nonsing_inv_mul _ (hu j), Matrix.nonsing_inv_mul _ (hu i),
            Matrix.one_mul, Matrix.mul_one]
    · rfl
  · apply ChartPt.ext
    · rfl
    · funext i j h
      change p.M j * ((p.M j)⁻¹ * p.tgt.A i j h * p.M i) * (p.M i)⁻¹ = _
      calc
        _ = (p.M j * (p.M j)⁻¹) * p.tgt.A i j h * (p.M i * (p.M i)⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [Matrix.mul_nonsing_inv _ (hu j), Matrix.mul_nonsing_inv _ (hu i),
            Matrix.one_mul, Matrix.mul_one]
    · rfl
    · rfl

private theorem chartCoord_mem_of_map_eq {k K : Type} [Field k] [Field K] [Algebra k K]
    (L : IntermediateField k K) {r s : Q → ℕ} (u : ChartPt r s L) (v : ChartPt r s K)
    (h : u.map L.val.toRingHom = v) (t : ChartVar r s) : chartPtEquiv.symm v t ∈ L := by
  rw [← h]
  have he : chartPtEquiv.symm (u.map L.val.toRingHom) t =
      ((chartPtEquiv.symm u t : L) : K) := by
    rcases t with t | (t | (t | t)) <;> rfl
  rw [he]
  exact (chartPtEquiv.symm u t).property

/-- Independence of the two flags is preserved by exchanging the middle blocks,
provided they are independent together with the invertible middle frame. -/
theorem independent_other_flags {k K : Type} [Field k] [Field K] [Algebra k K]
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] (p : OrderedPt a b c K)
    (hm : ∀ i, (p.M i).det ≠ 0)
    (hi : AlgebraicIndependent k
      (Sum.elim (fun t : VIdx b b ↦ p.M t.1 t.2.1 t.2.2)
        (Sum.elim (chartPtEquiv.symm { p.src with X := p.X })
          (chartPtEquiv.symm { p.tgt with X := p.Y })))) :
    AlgebraicIndependent k (Sum.elim (chartPtEquiv.symm p.otherSrc)
      (chartPtEquiv.symm p.otherTgt)) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  let I := VIdx b b ⊕ ChartVar a b ⊕ ChartVar b c
  let m := fun t : VIdx b b ↦ p.M t.1 t.2.1 t.2.2
  let x : I → K := Sum.elim m (Sum.elim (chartPtEquiv.symm p.otherSrc)
    (chartPtEquiv.symm p.otherTgt))
  let y : I → K := Sum.elim m
    (Sum.elim (chartPtEquiv.symm { p.src with X := p.X })
      (chartPtEquiv.symm { p.tgt with X := p.Y }))
  let L := IntermediateField.adjoin k (Set.range x)
  let φ := L.val.toRingHom
  let z : I → L := fun t ↦ ⟨x t, IntermediateField.subset_adjoin k _ (Set.mem_range_self t)⟩
  let M (i : Q) : Matrix (Fin (b i)) (Fin (b i)) L := fun r s ↦ z (.inl ⟨i, r, s⟩)
  let A : ChartPt a b L := chartPtEquiv (fun t ↦ z (.inr (.inl t)))
  let B : ChartPt b c L := chartPtEquiv (fun t ↦ z (.inr (.inr t)))
  let q := ofFlags M A B
  let p' := ofFlags p.M p.otherSrc p.otherTgt
  have hM (i : Q) : (M i).map φ = p.M i := rfl
  have hA : A.map φ = p.otherSrc := by
    change chartPtEquiv (chartPtEquiv.symm p.otherSrc) = _
    exact Equiv.apply_symm_apply _ _
  have hB : B.map φ = p.otherTgt := by
    change chartPtEquiv (chartPtEquiv.symm p.otherTgt) = _
    exact Equiv.apply_symm_apply _ _
  have hsrc : q.otherSrc.map φ = p'.otherSrc := by
    apply ChartPt.ext
    · change (A.map φ).C = p.otherSrc.C
      exact congrArg ChartPt.C hA
    · change (A.map φ).A = p.otherSrc.A
      exact congrArg ChartPt.A hA
    · funext i j h
      have hB' : (B.A i j h).map φ = p.otherTgt.A i j h :=
        congrArg (fun w ↦ w.A i j h) hB
      change ((M j)⁻¹ * B.A i j h * M i).map φ = _
      simp only [p', ofFlags, otherSrc, Matrix.map_mul, map_matrix_inv, hM, hB']
    · change (A.map φ).X = p.otherSrc.X
      exact congrArg ChartPt.X hA
  have htgt : q.otherTgt.map φ = p'.otherTgt := by
    apply ChartPt.ext
    · change (B.map φ).C = p.otherTgt.C
      exact congrArg ChartPt.C hB
    · funext i j h
      have hA' : (A.B i j h).map φ = p.otherSrc.B i j h :=
        congrArg (fun w ↦ w.B i j h) hA
      change (M j * A.B i j h * (M i)⁻¹).map φ = _
      simp only [p', ofFlags, otherTgt, Matrix.map_mul, map_matrix_inv, hM, hA']
    · change (B.map φ).B = p.otherTgt.B
      exact congrArg ChartPt.B hB
    · change (B.map φ).X = p.otherTgt.X
      exact congrArg ChartPt.X hB
  have htwice := other_flags_twice p hm
  have hy (t : I) : y t ∈ L := by
    rcases t with t | (t | t)
    · exact (z (.inl t)).property
    · exact chartCoord_mem_of_map_eq L _ _ (hsrc.trans htwice.1) t
    · exact chartCoord_mem_of_map_eq L _ _ (htgt.trans htwice.2) t
  have hx : AlgebraicIndependent k x := by
    by_contra h
    have hc := (IntermediateField.independent_complement_of_adjoin x y hi hy
      (Nat.le_succ _) h).1
    exact (Nat.ne_of_lt (Nat.lt_succ_self _)) hc
  exact hx.comp Sum.inr Sum.inr_injective

end Quiver.RepSpace.OrderedPt
