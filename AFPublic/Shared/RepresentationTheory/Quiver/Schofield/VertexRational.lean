/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.GaugeCompatibility
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Rational functions of a single vertex gauge -/

public section

namespace Quiver.RepSpace

open Matrix
open TauCeti.Matrix.GeneralLinearGroup (rationalFunctions polynomialFunctions_le_rationalFunctions
  entry_mem_polynomialFunctions entry_inv_mem_rationalFunctions det_zpow_mem_rationalFunctions)

variable {Q : Type} [DecidableEq Q]

/-- Include the general linear group at a single vertex into the gauge group. -/
@[expose] noncomputable def vertexGauge (b : Q → ℕ) (i : Q) :
    GL (Fin (b i)) ℂ →* GaugeGroup ℂ Q (fun j ↦ Fin (b j) → ℂ) :=
  (Moduli.linearGaugeEquiv b).toMonoidHom.comp
    (MonoidHom.mulSingle (fun j : Q ↦ GL (Fin (b j)) ℂ) i)

private theorem vertexGauge_mulVec (b : Q → ℕ) (i j : Q) (g : GL (Fin (b i)) ℂ)
    (x : Fin (b j) → ℂ) :
    vertexGauge b i g j x =
      (Pi.mulSingle (M := fun v ↦ GL (Fin (b v)) ℂ) i g j).val *ᵥ x := by
  let v : Moduli.GaugePoints b ℂ := Pi.mulSingle i g
  change Moduli.linearGaugeEquiv b v j x = (v j).val *ᵥ x
  rw [← Moduli.toMatrix_linearGauge b v j, LinearMap.toMatrix'_mulVec]
  rfl

private theorem vertexGauge_comp_mem (b : Q → ℕ) (i j : Q)
    (x : Fin (b j) → ℂ) (r : Fin (b j))
    (f : GL (Fin (b i)) ℂ → GL (Fin (b i)) ℂ)
    (hf : ∀ s t, (fun g ↦ (f g).val s t) ∈ rationalFunctions ℂ (b i)) :
    (fun g ↦ vertexGauge b i (f g) j x r) ∈ rationalFunctions ℂ (b i) := by
  by_cases h : j = i
  · subst j
    have he : (fun g ↦ vertexGauge b i (f g) i x r) =
        ∑ t : Fin (b i), fun g ↦ (f g).val r t * x t := by
      funext g
      simp only [vertexGauge_mulVec, Pi.mulSingle_eq_same, mulVec, dotProduct, Finset.sum_apply]
    rw [he]
    exact (rationalFunctions ℂ (b i)).sum_mem fun t _ ↦
      (rationalFunctions ℂ (b i)).mul_mem (hf r t)
        ((rationalFunctions ℂ (b i)).algebraMap_mem (x t))
  · have he : (fun g ↦ vertexGauge b i (f g) j x r) = fun _ ↦ x r := by
      funext g
      rw [vertexGauge_mulVec, Pi.mulSingle_eq_of_ne h, Units.val_one, one_mulVec]
    rw [he]
    exact (rationalFunctions ℂ (b i)).algebraMap_mem (x r)

/-- Coordinates of the action of a varying matrix at one vertex are rational. -/
theorem vertexGauge_apply_mem (b : Q → ℕ) (i j : Q) (x : Fin (b j) → ℂ) (r : Fin (b j)) :
    (fun g ↦ vertexGauge b i g j x r) ∈ rationalFunctions ℂ (b i) :=
  vertexGauge_comp_mem b i j x r id fun s t ↦
    polynomialFunctions_le_rationalFunctions (entry_mem_polynomialFunctions s t)

/-- The inverse vertex gauge has rational coordinates as well. -/
theorem vertexGauge_inv_apply_mem (b : Q → ℕ) (i j : Q) (x : Fin (b j) → ℂ)
    (r : Fin (b j)) :
    (fun g ↦ (vertexGauge b i g)⁻¹ j x r) ∈ rationalFunctions ℂ (b i) := by
  simpa only [map_inv] using
    vertexGauge_comp_mem b i j x r (fun g ↦ g⁻¹) entry_inv_mem_rationalFunctions

variable [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The target Euler character on a single vertex gauge is a determinant power. -/
theorem vertexGauge_character_mem (a b : Q → ℕ) (i : Q) :
    (fun g ↦ χ_right a (vertexGauge b i g)) ∈ rationalFunctions ℂ (b i) := by
  let e (j : Q) : ℤ := (∑ l, (Fintype.card (l ⟶ j) : ℤ) * a l) - a j
  have he (g : GL (Fin (b i)) ℂ) :
      χ_right a (vertexGauge b i g) = (GeneralLinearGroup.det g ^ e i : ℂˣ) := by
    rw [χ_right_eq_prod_zpow]
    change (↑(∏ j, LinearEquiv.det
      (Moduli.linearGaugeEquiv b (Pi.mulSingle i g) j) ^ e j) : ℂ) = _
    simp only [Moduli.linearGauge_det]
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one, one_zpow]
    · simp
  rw [funext he]
  exact det_zpow_mem_rationalFunctions (e i)

end Quiver.RepSpace
