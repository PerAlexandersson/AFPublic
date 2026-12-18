/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalEulerCharacter
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalReduction
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.BoundaryProjectionCircle
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Tactic

/-! # Fixed-target circle comparison from numerical pole cancellation -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

namespace NumericalEulerCharacter

variable {a b : Q → ℕ} (C : NumericalEulerCharacter (k := k) a b)
variable (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B)
variable {f : MvPolynomial (RepVar b) k}
variable (W : ExceptionalDivisorWitness b (C.presentingOpen hstable).points f)

/-- The actual determinant, rather than only its associated boundary prime, is invertible on O. -/
theorem determinant_nonvanishing
    (hmiss : ∀ B ∈ (C.presentingOpen hstable).points,
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) :
    ∀ x ∈ numericalLocus C.character,
      MvPolynomial.eval x (schofieldPolyRight W.indexing W.E) ≠ 0 := by
  intro x hx
  have h := hmiss ((arrowCoords b b k).symm x) hx
  have ha := W.determinant_component.map (MvPolynomial.eval x)
  exact ha.ne_zero_iff.mpr (by simpa only [LinearEquiv.apply_symm_apply] using h)

/-- No target dimension is dilated. The multiplication exponent is M*n. -/
theorem circ_add_boundary_source_ray (hR : CircleReciprocityInput k Q)
    (hf : Irreducible f)
    (hmiss : ∀ B ∈ (C.presentingOpen hstable).points,
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0) (M n : ℕ) :
    circ k (M • a + (M * n) • W.e) b = circ k (M • a) b := by
  classical
  have hp0 : schofieldPolyRight W.indexing W.E ≠ 0 :=
    (W.determinant_component.ne_zero_iff).mpr hf.ne_zero
  let E := numerical_boundary_pow_equiv C.section_ne_zero hp0 M (M * n) C.degree
    C.degree_pos C.section_mem (schofieldPolyRight_mem_semiInvariants W.indexing W.E)
    C.sign_condition (C.determinant_nonvanishing hstable W hmiss)
  have hσ : leftEulerWeight a = coordLeftEulerWeight a := by
    funext v
    exact (coordLeftEulerWeight_eq_eulerForm a v).symm
  rw [hR, hR, coordLeftEulerWeight_add_nsmul, coordLeftEulerWeight_nsmul, hσ]
  exact E.finrank_eq.symm

/-- The universal-extension dimension is in the perpendicular cone, so the existing
inside-cone comparison applies there. The old source itself need not belong to it. -/
theorem perpendicularProjection_circ
    (hD : ∀ d : Q → ℕ, DeterminantalSpanning k d)
    (hR : CircleReciprocityInput k Q) (hcoeff : 0 < circ k a b)
    (hEuler : eulerForm Q (fun v ↦ (a v : ℤ)) (fun v ↦ (b v : ℤ)) = 0)
    (hf : Irreducible f)
    (hmiss : ∀ B ∈ (C.presentingOpen hstable).points,
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (L : PerpendicularLatticeData k W.e) (a' b' : L.reduced.Vertex → ℕ) (n : ℕ)
    (ha' : L.dimMap a' = a + n • W.e) (hb' : L.dimMap b' = b) :
    PerpendicularProjectionCirc L a b a' b' := by
  have hc : circ k (a + n • W.e) b = circ k a b := by
    simpa only [one_smul, one_mul] using C.circ_add_boundary_source_ray hstable W hR hf hmiss 1 n
  have he := projected_pair_euler_zero L a' b' n ha' hb' hEuler
  have heOld : eulerForm Q (fun v ↦ ((a + n • W.e) v : ℤ))
      (fun v ↦ (b v : ℤ)) = 0 := by
    simpa only [ha', hb'] using (L.euler_map a' b').symm.trans he
  have hd := card_VIdx_sub_card_AIdx (a + n • W.e) b
  rw [heOld] at hd
  let τ : AIdx (a + n • W.e) b ≃ VIdx (a + n • W.e) b :=
    Fintype.equivOfCardEq (by lia)
  have hHom : genericHom a' b' k = 0 := by
    rw [L.genericHom_map, ha', hb']
    apply (circ_pos_iff (hD _) τ).mp
    rwa [hc]
  change circ k a' b' = circ k a b
  rw [L.circ_map_pair a' b' he hHom, ha', hb', hc]

end NumericalEulerCharacter

end Quiver.RepSpace.Reduction
