/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.VertexRational
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ArrowFrameGauge

/-! # Polynomial evaluation along an inverse vertex gauge -/

public section

namespace Quiver.RepSpace

open Matrix MvPolynomial
open TauCeti.Matrix.GeneralLinearGroup (rationalFunctions)

variable {Q : Type} [Quiver.{0} Q] [DecidableEq Q]

private theorem vertexGauge_arrow_mem (b : Q → ℕ) (i : Q) (W : CoordRep ℂ Q b)
    (u : RepVar b) :
    (fun g ↦ arrowCoords b b ℂ ((vertexGauge b i g)⁻¹ • W) u) ∈
      rationalFunctions ℂ (b i) := by
  obtain ⟨⟨s, t, a⟩, r, c⟩ := u
  let F := rationalFunctions ℂ (b i)
  have he :
      (fun g ↦ arrowCoords b b ℂ ((vertexGauge b i g)⁻¹ • W) ⟨⟨s, t, a⟩, r, c⟩) =
        ∑ v : Fin (b t), (fun g ↦ (vertexGauge b i g)⁻¹ t (Pi.single v 1) r) *
          ∑ l : Fin (b s), (fun _ ↦ W s t a (Pi.single l 1) v) *
            (fun g ↦ vertexGauge b i g s (Pi.single c 1) l) := by
    funext g
    change LinearMap.toMatrix' (((vertexGauge b i g)⁻¹ • W) s t a) r c = _
    rw [gaugeSmul_apply, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp]
    simp only [Matrix.mul_apply, LinearMap.toMatrix'_apply, Finset.sum_apply, Pi.mul_apply]
    rfl
  rw [he]
  refine F.sum_mem fun v _ ↦ F.mul_mem (vertexGauge_inv_apply_mem b i t (Pi.single v 1) r) ?_
  exact F.sum_mem fun l _ ↦ F.mul_mem (F.algebraMap_mem (W s t a (Pi.single l 1) v))
    (vertexGauge_apply_mem b i s (Pi.single c 1) l)

/-- Evaluating a polynomial after inverse change of basis at one vertex
gives a rational function of the changing matrix. -/
theorem vertexGauge_eval_mem (b : Q → ℕ) (i : Q) (W : CoordRep ℂ Q b)
    (p : MvPolynomial (RepVar b) ℂ) :
    (fun g ↦ eval (arrowCoords b b ℂ ((vertexGauge b i g)⁻¹ • W)) p) ∈
      rationalFunctions ℂ (b i) := by
  let F := rationalFunctions ℂ (b i)
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply] using
      F.algebraMap_mem c
  | add p q hp hq =>
    simpa only [eval_add, Pi.add_def] using F.add_mem hp hq
  | mul_X p u hp =>
    simpa only [eval_mul, eval_X, Pi.mul_def] using F.mul_mem hp (vertexGauge_arrow_mem b i W u)

end Quiver.RepSpace
