/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySliceRestriction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import Mathlib.Algebra.CharZero.Infinite
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAffineSlice
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant

/-! # Injective slice restriction with an arbitrary finite vector space of parameters -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace MvPolynomial

variable {k σ ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- Evaluation gives the actual affine map, in every coordinate. -/
theorem eval_affineCoordinates (b : σ → k) (L : (ι → k) →ₗ[k] (σ → k))
    (z : ι → k) (c : σ) : eval z (affineCoordinates b L c) = b c + L z c := by
  have hL : L z = ∑ j, z j • L (Pi.single j 1) := by
    calc
      _ = L (∑ j, z j • Pi.single j 1) := by
        congr 1
        simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
          (Finset.univ_sum_single z).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  simp only [affineCoordinates, map_add, map_sum, map_mul, eval_C, eval_X]
  rw [hL]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end MvPolynomial

namespace Quiver.RepSpace.Reduction

variable {k Q V : Type} [Field k] [CharZero k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every complete semi-invariant space restricts injectively to a transverse affine family
with an arbitrary finite vector space of parameters. -/
theorem semiInvariant_affineRestriction_injective {b : Q → ℕ} (B : CoordRep k Q b)
    (L : V →ₗ[k] (RepVar b → k))
    (hL : ∀ v : RepVar b → k,
      ∃ (H : VertexMaps k Q (fun i ↦ Fin (b i) → k) (fun i ↦ Fin (b i) → k))
        (x : V), v = arrowCoords b b k (-(homDifferential B B H)) + L x)
    (θ : Q → ℤ) :
    Function.Injective (fun p : semiInvariants k b θ ↦
      fun x : V ↦ MvPolynomial.eval (arrowCoords b b k B + L x) p.val) := by
  classical
  let e := (Module.finBasis k V).equivFun
  let L' := L.comp e.symm.toLinearMap
  have hL' : ∀ v : RepVar b → k,
      ∃ (H : VertexMaps k Q (fun i ↦ Fin (b i) → k) (fun i ↦ Fin (b i) → k))
        (x : Fin (Module.finrank k V) → k),
        v = arrowCoords b b k (-(homDifferential B B H)) + L' x := by
    intro v
    obtain ⟨H, x, hx⟩ := hL v
    refine ⟨H, e x, ?_⟩
    change v = arrowCoords b b k (-(homDifferential B B H)) + L (e.symm (e x))
    rwa [e.symm_apply_apply]
  intro p q hpq
  apply affineSliceRestriction_injective B (Module.finrank k V) L' hL' θ
  change MvPolynomial.aeval (MvPolynomial.affineCoordinates (arrowCoords b b k B) L') p.val =
    MvPolynomial.aeval (MvPolynomial.affineCoordinates (arrowCoords b b k B) L') q.val
  refine MvPolynomial.funext fun z ↦ ?_
  have heval (a : MvPolynomial (RepVar b) k) :
      MvPolynomial.eval z
        (MvPolynomial.aeval (MvPolynomial.affineCoordinates (arrowCoords b b k B) L') a) =
      MvPolynomial.eval (arrowCoords b b k B + L' z) a := by
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply,
      MvPolynomial.aeval_eq_eval]
    apply congrArg (fun u : RepVar b → k ↦ MvPolynomial.eval u a)
    funext c
    simpa only [MvPolynomial.aeval_eq_eval, Pi.add_apply] using
      MvPolynomial.eval_affineCoordinates _ _ z c
  rw [heval, heval]
  exact congrFun hpq (e.symm z)

end Quiver.RepSpace.Reduction
