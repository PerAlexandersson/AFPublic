/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.ChartClosure
import Mathlib.Tactic
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Fixed divisors of Schofield determinants are unstable -/

public section

namespace Quiver.RepSpace

open MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable [IsAlgClosed k] [CharZero k] {α β : Q → ℕ}

/-- Determinantal fixed-divisor lemma, strengthened to every zero of the divisor.
No determinantal spanning hypothesis is used. -/
theorem not_isSemistable_of_dvd_schofieldPolyLeft
    (τ : AIdx α β ≃ VIdx α β)
    (hαβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0)
    (hhom : genericHom α β k = 0) {f : MvPolynomial (RepVar α) k}
    (hf : Irreducible f) (hdiv : ∀ B : CoordRep k Q β, f ∣ schofieldPolyLeft τ B)
    (A : CoordRep k Q α) (hA : eval (arrowCoords α α k A) f = 0) :
    ¬ IsSemistable (eulerWeightRight β) A := by
  obtain ⟨γ, hγα, hγβ, hγ, hclosure⟩ :=
    exists_rankLocus_closure_eq_zeros_of_rankChartClosure rankChartClosure τ hhom hf hdiv
  have hle := eulerForm_sub_le_zero_of_rankChartClosure
    rankChartClosure hγα hγβ hγ hαβ hf hclosure
  exact not_isSemistable_of_closure_rankLocus hf hclosure hle A hA

/-- The companion's fixed-divisor lemma in determinantal form: a general zero of an
irreducible common divisor is unstable for the weight `−⟨·,β⟩`. -/
theorem exists_subrep_weight_pos_generallyOnZeros
    (τ : AIdx α β ≃ VIdx α β)
    (hαβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0)
    (hhom : genericHom α β k = 0) {f : MvPolynomial (RepVar α) k}
    (hf : Irreducible f) (hdiv : ∀ B : CoordRep k Q β, f ∣ schofieldPolyLeft τ B) :
    GenericallyOnZeros f fun y ↦
      ¬ IsSemistable (eulerWeightRight β) ((arrowCoords α α k).symm y) := by
  refine ⟨1, fun h ↦ hf.not_isUnit (isUnit_of_dvd_one h), fun y hy _ ↦ ?_⟩
  apply not_isSemistable_of_dvd_schofieldPolyLeft τ hαβ hhom hf hdiv
  rwa [(arrowCoords α α k).apply_symm_apply]

/-- An irreducible common divisor has a destabilizing subrepresentation at a general
zero, with the integral weight at least one, as in `fixed-lemma-divisor`. -/
theorem generallyOnZeros_exists_subrep_weight_ge_one
    (τ : AIdx α β ≃ VIdx α β)
    (hαβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0)
    (hhom : genericHom α β k = 0) {f : MvPolynomial (RepVar α) k}
    (hf : Irreducible f) (hdiv : ∀ B : CoordRep k Q β, f ∣ schofieldPolyLeft τ B) :
    GenericallyOnZeros f fun y ↦
      ∃ J : Subrep ((arrowCoords α α k).symm y),
        1 ≤ weight (eulerWeightRight β) (fun i ↦ Module.finrank k (J.carrier i)) := by
  apply (exists_subrep_weight_pos_generallyOnZeros τ hαβ hhom hf hdiv).mono
  intro y hy
  change ¬ ∀ J : Subrep ((arrowCoords α α k).symm y),
    weight (eulerWeightRight β) (fun i ↦ Module.finrank k (J.carrier i)) ≤ 0 at hy
  push Not at hy
  obtain ⟨J, hJ⟩ := hy
  exact ⟨J, by lia⟩

end Quiver.RepSpace
