/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CorankQuadratic
import AFPublic.Shared.LinearAlgebra.Matrix.KernelCoefficient
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomParameterLinear
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.CoordinateBases

/-!
# The linear term of a Schofield determinant in corank one

The first coefficient of a target line is a nonzero scalar times the induced map from the
one-dimensional kernel to the cokernel, in chosen bases.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Module

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- A target direction whose defect survives in the cokernel gives a nonzero linear
coefficient of the determinant in corank one. -/
theorem targetDetLine_linear_of_corank_one [Infinite k] (τ : AIdx a b ≃ VIdx a b)
    {A : CoordRep k Q a} {B : CoordRep k Q b} (hd : finrank k (homSpace A B) = 1)
    (f : homSpace A B) (Y : CoordRep k Q b)
    (hy : markedDifferential f.val (0, Y) ∉ LinearMap.range (homDifferential A B)) :
    (targetDetLine τ A B Y).coeff 1 ≠ 0 := by
  classical
  have he : eulerForm Q (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) = 0 := by
    rw [← card_VIdx_sub_card_AIdx, Fintype.card_congr τ]
    exact sub_self _
  have hext := finrank_homSpace_sub_finrank_extSpace A B
  simp only [Module.finrank_fin_fun, he] at hext
  have hdE : finrank k (extSpace A B) = 1 := by lia
  let F := finBasisOfFinrankEq k (homSpace A B) hd
  let G := finBasisOfFinrankEq k (extSpace A B) hdE
  obtain ⟨d, e, hde⟩ := exists_schofield_bases k τ
  obtain ⟨u, hu⟩ := LinearMap.exists_unit_kernel_coefficient d e (homDifferential A B) F G
  obtain ⟨_, hm⟩ := hu (homDifferential 0 Y) (targetDetLine τ A B Y) (fun z => by
    rw [eval_targetDetLine, hde, homDifferential_line])
  let D := homDifferential A B
  let T : homSpace A B →ₗ[k] extSpace A B :=
    D.range.mkQ.comp ((homDifferential 0 Y).comp (homSpace A B).subtype)
  intro hz
  have hdet : (LinearMap.toMatrix F G T).det = 0 :=
    (mul_eq_zero.mp (hm.symm.trans hz)).resolve_left u.ne_zero
  rw [Matrix.det_fin_one] at hdet
  have hT : T = 0 := by
    apply (LinearMap.toMatrix F G).map_eq_zero_iff.mp
    ext i j
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1), Matrix.zero_apply]
    exact hdet
  apply hy
  have hx := LinearMap.congr_fun hT f
  change D.range.mkQ (markedDifferential f.val (0, Y)) = 0 at hx
  exact (Submodule.Quotient.mk_eq_zero _).mp hx

end StretchedLRFiniteness.Skeleton
