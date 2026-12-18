/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalBoundaryCircle
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineSemiInvariants
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeDeleteVertex
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.BoundaryProjectionCircle
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineCircle
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEulerIsometry
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# Transport of a fixed covering level for the left Euler character

Source: companion `models-proposition-1` and `moduli-theorem-4`.
We use multiplication by powers of the omitted divisor and restriction
along the affine Ext family. Both maps preserve the relative grading.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

section

variable (k : Type) [Field k] {Q : Type} [Fintype Q] [Quiver.{0} Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- At every prime where some positive level is nonzero, level `m` is nonzero. -/
@[expose] def EulerLevelCover (a b : Q → ℕ) (m : ℕ) : Prop :=
  ∀ I : Ideal (MvPolynomial (RepVar b) k), I.IsPrime →
    ∀ n : ℕ, 0 < n → ∀ f ∈ semiInvariants k b (n • coordLeftEulerWeight a), f ∉ I →
      ∃ g ∈ semiInvariants k b (m • coordLeftEulerWeight a), g ∉ I

variable {k}

/-- Removing an empty vertex just renames the target coordinates. -/
theorem EulerLevelCover.deleteVertex [Infinite k] [DecidableEq Q] {a b : Q → ℕ} {m : ℕ}
    (h : EulerLevelCover k a b m) (v : Q) (ha : a v = 0) (hb : b v = 0) :
    EulerLevelCover k (fun i : DeletedVertex v => a i.val)
      (fun i : DeletedVertex v => b i.val) m := by
  let e := MvPolynomial.renameEquiv k (deleteRepVarEquiv b v hb)
  have hw (n : ℕ) : n • coordLeftEulerWeight (fun i : DeletedVertex v => a i.val) =
      fun i : DeletedVertex v => (n • coordLeftEulerWeight a) i.val := by
    funext i
    exact congrArg (n • ·) (coordLeftEulerWeight_deleteVertex a v ha i)
  intro I hI n hn f hf hne
  rw [hw] at hf
  have hf' := (deletePolynomial_mem_iff v hb _ f).mpr hf
  obtain ⟨g, hg, hgn⟩ := h (I.comap e.symm.toRingHom) (Ideal.IsPrime.comap _) n hn (e f) hf'
    (by change e.symm (e f) ∉ I; rwa [e.symm_apply_apply])
  refine ⟨e.symm g, ?_, hgn⟩
  rw [hw]
  apply (deletePolynomial_mem_iff v hb _ _).mp
  change e (e.symm g) ∈ _
  rwa [e.apply_symm_apply]

end

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Finite Q] [Quiver.{0} Q] [∀ i j : Q, Finite (i ⟶ j)]

private theorem reciprocity {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    CircleReciprocityInput k Q :=
  circleReciprocityInput_of_determinantalSpanning_acyclic hQ
    (fun x => Spanning.determinantalSpanning_charZero_of_acyclic x hQ)
    (fun x => Spanning.determinantalSpanning_charZero_of_acyclic x (isAcyclicBy_opposite hQ))

namespace PerpendicularBasicPresentation

variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}
  (P : PerpendicularBasicPresentation E T)
  (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧ Subsingleton (extSpace E (T v).total))
  {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- Restricting the target variables identifies the two complete systems
of the left Euler weight for a balanced pair in the perpendicular category. -/
theorem affineExtFamily_target_map (x y : P.Vertex → ℕ)
    (hxy : eulerForm P.Vertex (fun v => (x v : ℤ)) (fun v => (y v : ℤ)) = 0) :
    (semiInvariants k (P.simpleDimensionMap hT hQ y)
      (coordLeftEulerWeight (P.simpleDimensionMap hT hQ x))).map
        (P.affineExtFamily_restrictionLinear hT hQ y) =
      semiInvariants k y (coordLeftEulerWeight x) := by
  classical
  let A := P.simpleDimensionMap hT hQ x
  let B := P.simpleDimensionMap hT hQ y
  let L := P.affineExtFamily_restrictionLinear hT hQ y
  let S := semiInvariants k B (coordLeftEulerWeight A)
  let S' := semiInvariants k y (coordLeftEulerWeight x)
  have hi := P.simpleDimensionMapZ_euler_isometry hT hQ
    (fun v => (x v : ℤ)) (fun v => (y v : ℤ))
  rw [P.simpleDimensionMap_map_nat, P.simpleDimensionMap_map_nat] at hi
  let τ := schofieldIndexOfEulerZero x y hxy
  let σ := schofieldIndexOfEulerZero A B (hi.symm.trans hxy)
  obtain ⟨u, hu⟩ := P.affineExtFamily_schofieldDet hT hQ x y τ σ
  have ht := targetDeterminantalSpanningInput_of_acyclic (P.acyclicBy hT hQ)
    (fun a => Spanning.determinantalSpanning_charZero_of_acyclic (k := k) a
      (isAcyclicBy_opposite (P.acyclicBy hT hQ)))
  have hle : S' ≤ S.map L := by
    rw [show S' = _ from ht x y τ]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, rfl⟩
    refine ⟨(↑u⁻¹ : k) • schofieldPolyRight σ (P.affineExtFamily hT hQ x X),
      Submodule.smul_mem S _ (schofieldPolyRight_mem_semiInvariants σ _), ?_⟩
    refine MvPolynomial.funext fun z ↦ ?_
    let Y : CoordRep k P.Vertex y := (arrowCoords y y k).symm z
    have hz : arrowCoords y y k Y = z := LinearEquiv.apply_symm_apply _ z
    rw [← hz]
    change MvPolynomial.eval (arrowCoords y y k Y)
      (P.affineExtFamily_restrictionLinear hT hQ y _) = _
    rw [P.affineExtFamily_restriction_eval, MvPolynomial.smul_eval,
      eval_schofieldPolyRight, eval_schofieldPolyRight, hu]
    exact Units.inv_mul_cancel_left u _
  have hL : Function.Injective (L.domRestrict S) :=
    P.affineExtFamily_restriction_injective hT hQ y (coordLeftEulerWeight A)
  let eqv := (LinearEquiv.ofInjective (L.domRestrict S) hL).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict S L))
  let : FiniteDimensional k S :=
    (Spanning.determinantalSpanning_charZero_of_acyclic (k := k) B hQ).finiteDimensional _
  let : FiniteDimensional k (S.map L) := Module.Finite.equiv eqv
  have hrank : Module.finrank k S' = Module.finrank k (S.map L) := by
    refine Eq.trans ?_ eqv.finrank_eq
    exact ((reciprocity (k := k) (P.acyclicBy hT hQ) x y).symm.trans
      (P.affineExtFamily_circ hT hQ x y hxy).symm).trans (reciprocity hQ A B)
  exact (Submodule.eq_of_le_of_finrank_eq hle hrank).symm

/-- A covering level descends along the actual target family. -/
theorem affineExtFamily_levelCover (x y : P.Vertex → ℕ)
    (hxy : eulerForm P.Vertex (fun v => (x v : ℤ)) (fun v => (y v : ℤ)) = 0)
    {m : ℕ} (h : EulerLevelCover k (P.simpleDimensionMap hT hQ x)
      (P.simpleDimensionMap hT hQ y) m) : EulerLevelCover k x y m := by
  let L := P.affineExtFamily_restrictionLinear hT hQ y
  let φ := MvPolynomial.aeval (R := k) (P.affineExtFamily_polynomials hT hQ y)
  have he (n : ℕ) :
      (semiInvariants k (P.simpleDimensionMap hT hQ y)
        (n • coordLeftEulerWeight (P.simpleDimensionMap hT hQ x))).map L =
          semiInvariants k y (n • coordLeftEulerWeight x) := by
    have hz : eulerForm P.Vertex (fun v => ((n • x) v : ℤ)) (fun v => (y v : ℤ)) = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      rw [eulerForm_mul_left, hxy, mul_zero]
    have hh := P.affineExtFamily_target_map hT hQ (n • x) y hz
    rw [map_nsmul, coordLeftEulerWeight_nsmul, coordLeftEulerWeight_nsmul] at hh
    have hw {I : Type} [Fintype I] [Quiver.{0} I] [∀ i j : I, Fintype (i ⟶ j)] (a : I → ℕ) :
        leftEulerWeight a = coordLeftEulerWeight a := by
      classical
      funext i
      exact (coordLeftEulerWeight_eq_eulerForm a i).symm
    rwa [hw, hw] at hh
  intro I hI n hn f hf hne
  rw [← he n] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨s, hs, hsi⟩ := h (I.comap φ.toRingHom) (Ideal.IsPrime.comap _) n hn g hg hne
  rw [← he m]
  exact ⟨L s, ⟨s, hs, rfl⟩, hsi⟩

end PerpendicularBasicPresentation

namespace NumericalEulerCharacter

variable {a b : Q → ℕ} (C : NumericalEulerCharacter (k := k) a b)
  (hstable : ∃ B : CoordRep k Q b, IsDimensionStable (coordLeftEulerWeight a) B)
  {f : MvPolynomial (RepVar b) k}
  (W : ExceptionalDivisorWitness b (C.presentingOpen hstable).points f)

omit [CharZero k] in
/-- Multiplication by the fixed boundary determinant at the corresponding
power carries a cover to the new Euler character with the same level. -/
theorem levelCover_add_boundary (hf : Irreducible f)
    (hmiss : ∀ B ∈ (C.presentingOpen hstable).points,
      MvPolynomial.eval (arrowCoords b b k B) f ≠ 0)
    (t : ℕ) {m : ℕ} (h : EulerLevelCover k a b m) :
    EulerLevelCover k (a + t • W.e) b m := by
  let F := schofieldPolyRight W.indexing W.E
  have hF : F ≠ 0 := W.determinant_component.ne_zero_iff.mpr hf.ne_zero
  have hmem := schofieldPolyRight_mem_semiInvariants W.indexing W.E
  have hw (n : ℕ) : n • coordLeftEulerWeight (a + t • W.e) =
      n • coordLeftEulerWeight a + (n * t) • coordLeftEulerWeight W.e := by
    rw [coordLeftEulerWeight_add_nsmul, smul_add, mul_smul]
  intro I hI n hn s hs hne
  rw [hw] at hs
  obtain ⟨u, hu, he⟩ := numerical_multiplication_surjective C.section_ne_zero
    (pow_ne_zero (n * t) hF) n C.degree C.degree_pos C.section_mem
    (pow_mem_semiInvariants hmem (n * t)) C.sign_condition
    (fun x hx ↦ by
      rw [map_pow]
      exact pow_ne_zero _ (C.determinant_nonvanishing hstable W hmiss x hx)) s hs
  rw [he] at hne
  obtain ⟨g, hg, hgn⟩ := h I hI n hn u hu (fun hu' => hne (I.mul_mem_left _ hu'))
  rw [hw]
  refine ⟨g * F ^ (m * t), mul_mem_semiInvariants hg (pow_mem_semiInvariants hmem _),
    fun hm ↦ ?_⟩
  have hz := (hI.mem_or_mem hm).resolve_left hgn
  rw [mul_comm, pow_mul] at hz
  rw [mul_comm n t, pow_mul] at hne
  exact hne (I.mul_mem_right _ (I.pow_mem_of_mem (hI.mem_of_pow_mem _ hz) n hn))

end NumericalEulerCharacter

end Quiver.RepSpace.Reduction
