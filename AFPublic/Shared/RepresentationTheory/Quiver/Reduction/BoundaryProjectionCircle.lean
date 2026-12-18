/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.BoundaryGeneratorMultiplication
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CompleteCharacterEulerOpen
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalReduction
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalDivisorRepair

/-! # Polynomial coefficient preservation for the exceptional source extension -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Additivity in a natural source dimension is literal additivity of integral characters. -/
theorem coordLeftEulerWeight_add_nsmul (a e : Q → ℕ) (n : ℕ) :
    coordLeftEulerWeight (a + n • e) = coordLeftEulerWeight a + n • coordLeftEulerWeight e := by
  funext v
  simp only [coordLeftEulerWeight, Pi.add_apply, Pi.smul_apply]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_mul, nsmul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have hs : (∑ i, (Fintype.card (i ⟶ v) : ℤ) * ((n : ℤ) * e i)) =
      (n : ℤ) * ∑ i, (Fintype.card (i ⟶ v) : ℤ) * e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs]
  ring

namespace EffectiveBoundaryCharacter

variable {a b : Q → ℕ} {F : SemiInvariantPrimePresentation (k := k) b}
variable (C : EffectiveBoundaryCharacter a b F)

omit [CharZero k] in
/-- This comparison concerns the fixed old target ring; it asserts no target dilation. -/
theorem circ_add_exceptional (hb : ∀ v, 0 < b v) (hR : CircleReciprocityInput k Q)
    {e : Q → ℕ} {p : MvPolynomial (RepVar b) k}
    (hp : Prime p) (hpε : p ∈ semiInvariants k b (coordLeftEulerWeight e))
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • C.character), p ∣ s)
    (n : ℕ) : circ k (a + n • e) b = circ k a b := by
  let E := C.omitted_prime_mul_pow_equiv hb hp hpε hdiv 1 n
  have hs : semiInvariants k b ((1 : ℕ) • coordLeftEulerWeight a) =
      semiInvariants k b (coordLeftEulerWeight a) := by simp
  have ht : semiInvariants k b ((1 : ℕ) • coordLeftEulerWeight a +
      n • coordLeftEulerWeight e) =
      semiInvariants k b (coordLeftEulerWeight a + n • coordLeftEulerWeight e) := by simp
  let E' := (LinearEquiv.ofEq _ _ hs.symm).trans (E.trans (LinearEquiv.ofEq _ _ ht))
  rw [hR, hR, coordLeftEulerWeight_add_nsmul]
  exact E'.finrank_eq.symm

omit [CharZero k] in
/-- A boundary witness supplies the actual prime Schofield polynomial for this comparison. -/
theorem circ_add_boundary (hb : ∀ v, 0 < b v) (hR : CircleReciprocityInput k Q)
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B)
    {f : MvPolynomial (RepVar b) k} (hf : Irreducible f)
    (hmiss : ∀ B ∈ (C.presentingOpen hstable).points,
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (W : ExceptionalDivisorWitness b (C.presentingOpen hstable).points f) (n : ℕ) :
    circ k (a + n • W.e) b = circ k a b := by
  apply C.circ_add_exceptional hb hR
    (W.determinant_component.symm.prime hf.prime)
    (schofieldPolyRight_mem_semiInvariants W.indexing W.E)
  intro N hN s hs
  exact W.determinant_component.dvd.trans (dvd_of_principalChart hf hmiss
    (fun B hv ↦ ⟨N, hN, s, hs, hv⟩))

/-- The old source need not lie in the perpendicular lattice. Exact boundary multiplication
first replaces it by the universal-extension dimension, then DW compares the two cones. -/
theorem perpendicularProjection_circ {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hD : ∀ d : Q → ℕ, DeterminantalSpanning k d)
    (hDop : ∀ d : Qᵒᵖ → ℕ, DeterminantalSpanning k d)
    (hb : ∀ v, 0 < b v) (hcoeff : 0 < circ k a b)
    (hEuler : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B)
    {f : MvPolynomial (RepVar b) k} (hf : Irreducible f)
    (hmiss : ∀ B ∈ (C.presentingOpen hstable).points,
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (W : ExceptionalDivisorWitness b (C.presentingOpen hstable).points f)
    (L : PerpendicularLatticeData k W.e) (a' b' : L.reduced.Vertex → ℕ) (n : ℕ)
    (ha' : L.dimMap a' = a + n • W.e) (hb' : L.dimMap b' = b) :
    PerpendicularProjectionCirc L a b a' b' := by
  classical
  have hR := circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop
  have hc := C.circ_add_boundary hb hR hstable hf hmiss W n
  have hEuler' := projected_pair_euler_zero L a' b' n ha' hb' hEuler
  have hOldEuler : eulerForm Q (fun v ↦ ((a + n • W.e) v : ℤ))
      (fun v ↦ (b v : ℤ)) = 0 := by
    simpa only [ha', hb'] using (L.euler_map a' b').symm.trans hEuler'
  have hd := card_VIdx_sub_card_AIdx (a + n • W.e) b
  rw [hOldEuler] at hd
  let tau : AIdx (a + n • W.e) b ≃ VIdx (a + n • W.e) b :=
    Fintype.equivOfCardEq (by lia)
  have hHom : genericHom a' b' k = 0 := by
    rw [L.genericHom_map, ha', hb']
    apply (circ_pos_iff (hD _) tau).mp
    rwa [hc]
  change circ k a' b' = circ k a b
  rw [L.circ_map_pair a' b' hEuler' hHom, ha', hb', hc]

end EffectiveBoundaryCharacter

end Quiver.RepSpace.Reduction
