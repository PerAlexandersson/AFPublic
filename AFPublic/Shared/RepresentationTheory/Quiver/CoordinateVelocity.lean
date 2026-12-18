/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedVelocity
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianModPrime
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinate directions of pair velocities

Coordinate derivations realize independent arrow coordinates as independent
velocity directions, bounding the codimension of the space of pair velocities.
-/

public section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}

private def coordinateConnection (δ : Derivation ℤ k k) (n : ℕ) :
    Connection δ (Fin n → k) where
  toFun x i := δ (x i)
  map_zero' := by
    funext i
    exact map_zero δ
  map_add' x y := by
    funext i
    exact map_add δ _ _
  leibniz t x := by
    funext i
    change δ (t * x i) = δ t * x i + t * δ (x i)
    simpa only [smul_eq_mul, mul_comm (x i) (δ t), add_comm] using δ.leibniz t (x i)

private theorem coordinateConnection_apply (δ : Derivation ℤ k k) (n : ℕ)
    (x : Fin n → k) (i : Fin n) : coordinateConnection δ n x i = δ (x i) := by rfl

private theorem arrowCoords_arrowVelocity (δ : Derivation ℤ k k) (A : CoordRep k Q a) :
    arrowCoords a a k (arrowVelocity A (fun i => coordinateConnection δ (a i))) =
      δ ∘ arrowCoords a a k A := by
  funext t
  rcases t with ⟨⟨i, j, e⟩, r, s⟩
  have hz : coordinateConnection δ (a i) (Pi.single s 1) = 0 := by
    funext u
    by_cases h : s = u <;> simp [coordinateConnection_apply, h, eq_comm]
  change LinearMap.toMatrix' (arrowVelocity A (fun i => coordinateConnection δ (a i)) i j e)
    r s = δ (LinearMap.toMatrix' (A i j e) r s)
  simp only [arrowVelocity, LinearMap.toMatrix'_apply, Connection.diff_apply, Pi.sub_apply,
    coordinateConnection_apply, hz, map_zero, Pi.zero_apply, sub_zero]

private theorem coords_arrowVelocity (δ : Derivation ℤ k k)
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    coords (d := a) (e := b) (k := k) (arrowVelocity A (fun i => coordinateConnection δ (a i)))
      (arrowVelocity B (fun i => coordinateConnection δ (b i))) = δ ∘ coords A B := by
  funext z
  cases z <;> simp only [coords, Sum.elim_inl, Sum.elim_inr, arrowCoords_arrowVelocity,
    Function.comp_apply]

/-- Differentiating all arrow entries gives a pair velocity. -/
theorem coords_derivation_mem (A : CoordRep k Q a) (B : CoordRep k Q b)
    (δ : Derivation ℤ k k) :
    (pairCoordsEquiv a b k).symm (δ ∘ coords A B) ∈ pairVelocity A B := by
  apply (mem_pairVelocity _).mpr
  let d (i : Q) := coordinateConnection δ (a i)
  let e (i : Q) := coordinateConnection δ (b i)
  refine ⟨δ, d, e, (pairCoordsEquiv a b k).injective ?_⟩
  rw [LinearEquiv.apply_symm_apply, pairCoordsEquiv_apply]
  exact (coords_arrowVelocity δ A B).symm

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Every independent family of actual arrow coordinates accounts for that
many dimensions of the space of pair velocities. -/
theorem pairCodim_le_of_independent {K : Type} [Field K] [CharZero K] [Algebra K k]
    (A : CoordRep k Q a) (B : CoordRep k Q b) {ι : Type} [Fintype ι]
    (j : ι → RepVar a ⊕ RepVar b) (h : AlgebraicIndependent K (coords A B ∘ j)) :
    pairCodim A B + Fintype.card ι ≤ Fintype.card (RepVar a ⊕ RepVar b) := by
  classical
  let S := pairVelocity A B
  let coord := pairCoordsEquiv a b k
  let T : S →ₗ[k] (ι → k) := LinearMap.pi fun i =>
    (LinearMap.proj (j i)).comp (coord.toLinearMap.comp S.subtype)
  let : FiniteDimensional k (CoordRep k Q a × CoordRep k Q b) :=
    Module.Finite.of_surjective coord.symm.toLinearMap coord.symm.surjective
  have hsingle (i : ι) : (Pi.single i 1 : ι → k) ∈ LinearMap.range T := by
    obtain ⟨D, hD⟩ := exists_derivation_apply_eq_single h i
    let δ := D.restrictScalars ℤ
    let p := coord.symm (δ ∘ coords A B)
    refine ⟨⟨p, coords_derivation_mem A B δ⟩, ?_⟩
    funext l
    change coord (coord.symm (δ ∘ coords A B)) (j l) = (Pi.single i 1 : ι → k) l
    rw [LinearEquiv.apply_symm_apply]
    change D ((coords A B ∘ j) l) = (Pi.single i 1 : ι → k) l
    simpa [Pi.single_apply, eq_comm] using hD l
  have hsurj : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (Pi.basisFun k ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Pi.basisFun k ι i ∈ T.range
    rw [Pi.basisFun_apply]
    exact hsingle i
  have hspan : Fintype.card ι ≤ Module.finrank k S := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_surjective hsurj
  have htotal := S.finrank_quotient_add_finrank
  rw [coord.finrank_eq, Module.finrank_fintype_fun_eq_card] at htotal
  exact (Nat.add_le_add_left hspan _).trans_eq htotal

end Quiver.RepSpace
