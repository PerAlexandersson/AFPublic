/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.CoordinateVelocity
public import AFPublic.Shared.RingTheory.MvPolynomial.LineDerivation
public import Mathlib.RingTheory.Ideal.Height
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentHeight
import AFPublic.Shared.RingTheory.MvPolynomial.HeightIndependent
import AFPublic.Shared.RingTheory.MvPolynomial.StationaryPrime
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic

/-!
# A stationary line through a moving Hom line

In `local-lemma-4`, a direction fixing the morphism and lying outside
the pair velocities removes at least one relation over the rationals.
The line still lies in the determinant. After fixing the source,
irreducibility forces the specialized determinant to divide every
specialized line relation.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q k : Type} [Quiver.{0} Q] [Field k] [CharZero k] {a b : Q → ℕ}
  {A : CoordRep k Q a} {B : CoordRep k Q b}

local notation "Pairs" => CoordRep k Q a × CoordRep k Q b

/-- Rational equations of the line with a prescribed pair direction. -/
@[expose] def pairLine (A : CoordRep k Q a) (B : CoordRep k Q b) (p : Pairs) :
    MvPolynomial (RepVar a ⊕ RepVar b) ℚ →ₐ[ℚ] Polynomial k :=
  aeval (fun i ↦ Polynomial.C (coords A B i) +
    Polynomial.X * Polynomial.C (coords p.1 p.2 i))

theorem eval_pairLine (p : Pairs) (q : MvPolynomial (RepVar a ⊕ RepVar b) ℚ) (t : k) :
    (pairLine A B p q).eval t = aeval (coords (A + t • p.1) (B + t • p.2)) q := by
  have he : ((Polynomial.aeval t).restrictScalars ℚ).comp (pairLine A B p) =
      aeval (R := ℚ) (coords (A + t • p.1) (B + t • p.2)) := by
    apply algHom_ext
    intro i
    have hc : coords (A + t • p.1) (B + t • p.2) =
        coords A B + t • coords p.1 p.2 := by
      exact (map_add (pairCoordsEquiv a b k) (A, B) (t • p)).trans
        (congrArg (coords A B + ·) (map_smul (pairCoordsEquiv a b k) t p))
    simpa [pairLine, hc] using congrArg (coords A B i + ·) (mul_comm (coords p.1 p.2 i) t)
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] using
    DFunLike.congr_fun he q

/-- A direction outside the velocities strictly lowers the relation ideal. -/
theorem pairLine_ker_lt {p : Pairs} (hp : p ∉ pairVelocity A B) :
    RingHom.ker (pairLine A B p).toRingHom <
      RingHom.ker (aeval (R := ℚ) (coords A B)).toRingHom := by
  apply lt_of_le_not_ge
  · intro q hq
    change pairLine A B p q = 0 at hq
    change aeval (coords A B) q = 0
    simpa [hq] using (eval_pairLine (A := A) (B := B) p q 0).symm
  intro h
  obtain ⟨δ, hd⟩ := exists_derivation_of_line (coords A B) (coords p.1 p.2) h
  have he : δ ∘ coords A B = pairCoordsEquiv a b k p := funext hd
  have hm := coords_derivation_mem A B δ
  rw [he, LinearEquiv.symm_apply_apply] at hm
  exact hp hm

section
variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- The joint height bound over the rationals uses the independent
source, even when the target depends on it. -/
theorem joint_height_le_of_target_height {L : Type} [Field L] [CharZero L] [Algebra L k]
    {n : ℕ} (ha : AlgebraicIndependent ℚ (arrowCoords a a k A))
    (hb : Set.range (arrowCoords a a k A) ⊆ Set.range (algebraMap L k))
    (hh : (RingHom.ker (aeval (R := L) (arrowCoords b b k B)).toRingHom).height ≤ n) :
    (RingHom.ker (aeval (R := ℚ) (coords A B)).toRingHom).height ≤ n := by
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  obtain ⟨ι, _, d, hd, hc⟩ := exists_independent_of_height_le hh
  let e := Equiv.sumComm (RepVar a) ι
  have hi : AlgebraicIndependent ℚ (coords A B ∘ Sum.map id d) := by
    convert (ha.sumElim_of_tower hb hd).comp e e.injective using 1
    funext j
    cases j <;> rfl
  apply height_le_of_independent hi
  rw [Fintype.card_sum, Fintype.card_sum]
  lia

omit [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- The nonvelocity line controls all specializations taking the determinant
to an irreducible polynomial and the line relations to nonunits. -/
theorem pairLine_specialization [Finite (RepVar a ⊕ RepVar b)]
    {p : Pairs} (hp : p ∉ pairVelocity A B)
    (hh : (RingHom.ker (aeval (R := ℚ) (coords A B)).toRingHom).height ≤ 2)
    {R : Type} [CommRing R] (φ : MvPolynomial (RepVar a ⊕ RepVar b) ℚ →+* R)
    (hφ : ∀ q, aeval (coords A B) q = 0 → ¬IsUnit (φ q))
    {d : MvPolynomial (RepVar a ⊕ RepVar b) ℚ} (hd : pairLine A B p d = 0)
    (hi : Irreducible (φ d)) :
    ∀ q, pairLine A B p q = 0 → φ d ∣ φ q := by
  have hlt := pairLine_ker_lt hp
  have : (RingHom.ker (pairLine A B p).toRingHom).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker (aeval (R := ℚ) (coords A B)).toRingHom).IsPrime :=
    RingHom.ker_isPrime _
  exact specialization_dvd_of_prime_lt_two hlt hh φ (fun q hq ↦ hφ q (hlt.le hq)) hd hi

end

end Quiver.RepSpace
