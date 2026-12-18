/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import AFPublic.Shared.RingTheory.Derivation.CommonConstants
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import AFPublic.Shared.RingTheory.Derivation.IndependentValues

/-!
# Transcendence degree of a common constant field

Spanning derivation values on one family give a lower bound on the relative transcendence degree.
An upper bound on the whole extension then shows that the specified constants form a
transcendence basis of the common constant field.
-/

public section

namespace Derivation

/-- If the common constants `y` and the spanning coordinates `z` account for the available
transcendence degree, independence from `y` gives independence over all common constants. -/
theorem algebraicIndependent_over_commonConstants {k L δ ι τ σ : Type}
    [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [Fintype σ]
    (D : δ → Derivation k L L) (x : ι → L) (y : τ → L) (z : σ → L)
    (hxy : AlgebraicIndependent k (Sum.elim x y)) (hy : ∀ t i, D t (y i) = 0)
    (hz : ∀ u : σ → L, u ∈ Submodule.span L (Set.range fun t i => D t (z i)))
    (htr : Algebra.trdeg k L ≤ ↑(Fintype.card τ + Fintype.card σ)) :
    AlgebraicIndependent (commonConstants D) x := by
  let F := commonConstants D
  let : CharZero F := Algebra.charZero_of_charZero k F
  have hzF : AlgebraicIndependent F z :=
    algebraicIndependent_of_span_values D z
      (fun t c => (mem_commonConstants D (c : L)).mp c.property t) hz
  have hzCard : (Fintype.card σ : Cardinal) ≤ Algebra.trdeg F L := by
    simpa only [Cardinal.mk_fintype] using hzF.cardinalMk_le_trdeg
  have hBound : Algebra.trdeg k F + (Fintype.card σ : Cardinal) ≤
      (Fintype.card τ : Cardinal) + (Fintype.card σ : Cardinal) := by
    calc
      _ ≤ Algebra.trdeg k F + Algebra.trdeg F L := add_le_add_right hzCard _
      _ ≤ Algebra.trdeg k L := trdeg_add_le (R := k) (S := F) (A := L)
      _ ≤ _ := by simpa only [Nat.cast_add] using htr
  have hF : Algebra.trdeg k F ≤ Cardinal.mk τ := by
    rw [Cardinal.mk_fintype]
    exact (Cardinal.add_nat_le_add_nat_iff _).mp hBound
  have h := AlgebraicIndependent.sumElim_iff.mp hxy
  obtain ⟨w, hw, hw_eq⟩ := algebraicIndependent_commonConstants_lift D y h.1 hy
  have hBasis : IsTranscendenceBasis k w := hw.isTranscendenceBasis_of_trdeg_le_of_finite hF
  let E := Algebra.adjoin k (Set.range w)
  let G := E.map F.val
  have hG : G = Algebra.adjoin k (Set.range y) := by
    change (Algebra.adjoin k (Set.range w)).map F.val = _
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rw [show F.val ∘ w = y from funext hw_eq]
  have hGF : G ≤ F.toSubalgebra := by
    rw [hG]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact (mem_commonConstants D _).mpr fun t => hy t i
  let e := E.equivMapOfInjective F.val F.val.injective
  let : Algebra G F := (Subalgebra.inclusion hGF).toAlgebra
  let : Algebra E G := e.toRingHom.toAlgebra
  have : IsScalarTower E G F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower G F L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E F := hBasis.isAlgebraic
  have : Algebra.IsAlgebraic G F := .extendScalars e.injective
  have hx : AlgebraicIndependent G x := hG.symm ▸ h.2
  exact hx.extendScalars F

end Derivation
