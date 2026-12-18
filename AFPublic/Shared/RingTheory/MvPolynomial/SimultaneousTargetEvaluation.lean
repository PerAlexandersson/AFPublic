/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.ClosedPointWitness
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

/-!
# One closed target for finitely many independent residue witnesses

All target coordinates are shared. Source coordinates may include separate
blocks for every edge. The retained target polynomials can be chosen coefficients
of each reduced test equation, so their nonvanishing preserves the equations.
Source: `simp-P73/IDEAS.md`, route 2, necessary direction.
-/

public section

namespace MvPolynomial

variable {k L σ ν : Type*} [Field k] [Field L] [Algebra k L]

omit [Algebra k L] in
/-- Evaluation commutes with flattening the source/target polynomial ring. -/
theorem eval₂_flatten (θ : k →+* L) (x : σ → L) (w : ν → L)
    (P : MvPolynomial σ (MvPolynomial ν k)) :
    eval₂Hom θ (Sum.elim x w) ((sumAlgEquiv k σ ν).symm P) =
      eval₂Hom (eval₂Hom θ w) x P := by
  have hc : ((eval₂Hom θ (Sum.elim x w)).comp
      (sumAlgEquiv k σ ν).symm.toRingHom).comp C = eval₂Hom θ w := by
    apply ringHom_ext <;> simp
  have he : (eval₂Hom θ (Sum.elim x w)).comp (sumAlgEquiv k σ ν).symm.toRingHom =
      eval₂Hom (eval₂Hom θ w) x := by
    apply ringHom_ext
    · intro a
      simpa only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C] using
        RingHom.congr_fun hc a
    · intro i
      simp
  exact RingHom.congr_fun he P

/-- Finitely many polynomial witnesses over a field extension can be realized
at one closed target, while retaining every chosen target-only coefficient. -/
theorem exists_simultaneous_closed_target [IsAlgClosed k] [Finite σ] [Finite ν]
    {ι κ η : Type*} [Finite κ] [Finite η]
    (F : ι → MvPolynomial σ (MvPolynomial ν k))
    (N : κ → MvPolynomial σ (MvPolynomial ν k)) (c : η → MvPolynomial ν k)
    (x : σ → L) (w : ν → L)
    (hF : ∀ i, eval₂Hom (eval₂Hom (algebraMap k L) w) x (F i) = 0)
    (hN : ∀ j, eval₂Hom (eval₂Hom (algebraMap k L) w) x (N j) ≠ 0)
    (hc : ∀ j, eval₂Hom (algebraMap k L) w (c j) ≠ 0) :
    ∃ (w₀ : ν → k) (x₀ : σ → k),
      (∀ i, eval x₀ (map (eval w₀) (F i)) = 0) ∧
      (∀ j, eval x₀ (map (eval w₀) (N j)) ≠ 0) ∧ ∀ j, eval w₀ (c j) ≠ 0 := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let : Fintype η := Fintype.ofFinite η
  let flatten := (sumAlgEquiv k σ ν).symm
  let P : MvPolynomial (σ ⊕ ν) k :=
    (∏ j, flatten (N j)) * ∏ j, flatten (C (c j))
  have he (Q : MvPolynomial σ (MvPolynomial ν k)) :
      aeval (Sum.elim x w) (flatten Q) =
        eval₂Hom (eval₂Hom (algebraMap k L) w) x Q :=
    eval₂_flatten _ _ _ _
  have hP : aeval (Sum.elim x w) P ≠ 0 := by
    simp only [P, map_mul, map_prod, he, eval₂Hom_C]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hN j))
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hc j))
  obtain ⟨y, hy, hPy⟩ := exists_closed_point_of_extension_point
    (fun i => flatten (F i)) P (Sum.elim x w) (fun i => (he _).trans (hF i)) hP
  let x₀ : σ → k := fun i => y (Sum.inl i)
  let w₀ : ν → k := fun i => y (Sum.inr i)
  have hsplit : Sum.elim x₀ w₀ = y := by funext i; cases i <;> rfl
  have hey (Q : MvPolynomial σ (MvPolynomial ν k)) :
      eval y (flatten Q) = eval x₀ (map (eval w₀) Q) := by
    rw [← hsplit]
    have he := eval₂_flatten (RingHom.id k) x₀ w₀ Q
    have hw : eval₂Hom (RingHom.id k) w₀ = eval w₀ := rfl
    rw [hw] at he
    simpa only [coe_eval₂Hom, eval₂_eq_eval_map, map_id] using he
  have hprod := hPy
  simp only [P, map_mul, map_prod, hey, map_C, eval_C] at hprod
  obtain ⟨hnum, hcoeff⟩ := mul_ne_zero_iff.mp hprod
  exact ⟨w₀, x₀, fun i => (hey _).symm.trans (hy i),
    fun j => Finset.prod_ne_zero_iff.mp hnum j (Finset.mem_univ j),
    fun j => Finset.prod_ne_zero_iff.mp hcoeff j (Finset.mem_univ j)⟩

end MvPolynomial
