/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayBlockMatrices
import Mathlib.Data.Option.Defs
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayPrincipalSections
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayFiniteTraces
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Inverse Schofield word traces and same-ray polynomial numerators -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- Universal target arrows over the Schofield principal-open coordinate ring. -/
def localArrowMatrices {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (i j : Q) (e : i ⟶ j) :
    Matrix (Fin (b j)) (Fin (b i)) (SchofieldPrincipalRing tau A) :=
  fun r c ↦ algebraMap (MvPolynomial (RepVar b) k) (SchofieldPrincipalRing tau A)
    (MvPolynomial.X (⟨⟨i, j, e⟩, r, c⟩ : RepVar b))

open Classical in
/-- All copy-indexed inverse generators over the single principal-open ring. -/
def localTraceGenerators {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) : StableRayGeneratorIndex a →
      Matrix (VertexCopy b) (VertexCopy b) (SchofieldPrincipalRing tau A) :=
  blockMatrixGenerators (SchofieldPrincipalRing tau A) tau
    (localSchofieldUnit tau A) (localArrowMatrices tau A)

open Classical in
/-- The trace of a word in the universal inverse-Schofield generators. -/
def localWordTrace {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (w : List (StableRayGeneratorIndex a)) :
    SchofieldPrincipalRing tau A := Matrix.trace (w.map (localTraceGenerators tau A)).prod

open Classical in
omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Standard total-vertex coordinates preserve the ordinary linear trace. -/
theorem trace_totalVertexMatrix {b : Q → ℕ}
    (T : Module.End k (∀ i : Q, Fin (b i) → k)) :
    Matrix.trace (totalVertexMatrix k b T) = LinearMap.trace k _ T := by
  rw [← Matrix.trace_toLin'_eq]
  change LinearMap.trace k _ (Matrix.toLin' (LinearMap.toMatrix'
    ((totalVertexCoords k b).conj T))) = _
  rw [Matrix.toLin'_toMatrix']
  exact LinearMap.trace_conj' T _

open Classical in
/-- Principal-open generator values agree with the concrete stable-point family. -/
theorem principalEval_localTraceGenerators {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hs : schofieldDet tau A B ≠ 0) (j : StableRayGeneratorIndex a) :
    (localTraceGenerators tau A j).map
      (MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
        (by rwa [eval_schofieldPolyRight])) =
      totalVertexMatrix k b (stableRayGenerator B (schofieldColumnEquiv tau A B hs) j) := by
  let E := MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
    (by rwa [eval_schofieldPolyRight])
  let U := Matrix.GeneralLinearGroup.map E.toRingHom (localSchofieldUnit tau A)
  have hU : U.val = (diffMatrix A B).submatrix id tau := eval_localSchofieldUnit tau A B hs
  have hX (i j : Q) (e : i ⟶ j) : (localArrowMatrices tau A i j e).map E.toRingHom =
      LinearMap.toMatrix' (B i j e) := by
    refine Matrix.ext fun r c ↦ ?_
    exact (MvPolynomial.principalEval_algebraMap (schofieldPolyRight tau A)
      (arrowCoords b b k B) (by rwa [eval_schofieldPolyRight])
      (MvPolynomial.X (⟨⟨i, j, e⟩, r, c⟩ : RepVar b))).trans (by rw [MvPolynomial.eval_X]; rfl)
  change (localTraceGenerators tau A j).map E.toRingHom = _
  rw [localTraceGenerators, map_blockMatrixGenerators E.toRingHom]
  simp only [hX]
  rw [blockMatrixGenerators, blockEndGenerators_eq_of_matrix tau A B hs U hU]

open Classical in
/-- Principal-open trace evaluation agrees with the actual Schofield inverse
at every point of the same principal open. -/
theorem principalEval_localWordTrace {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (hs : schofieldDet tau A B ≠ 0)
    (w : List (StableRayGeneratorIndex a)) :
    MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
        (by rwa [eval_schofieldPolyRight]) (localWordTrace tau A w) =
      LinearMap.trace k (∀ i : Q, Fin (b i) → k)
        (w.map (stableRayGenerator B (schofieldColumnEquiv tau A B hs))).prod := by
  let E := MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
    (by rwa [eval_schofieldPolyRight])
  have hG (j : StableRayGeneratorIndex a) : (localTraceGenerators tau A j).map E.toRingHom =
      totalVertexMatrix k b (stableRayGenerator B (schofieldColumnEquiv tau A B hs) j) :=
    principalEval_localTraceGenerators tau A B hs j
  change E (Matrix.trace (w.map (localTraceGenerators tau A)).prod) = _
  rw [AddMonoidHom.map_trace]
  change Matrix.trace (E.mapMatrix ((w.map (localTraceGenerators tau A)).prod)) = _
  rw [map_list_prod, List.map_map]
  change Matrix.trace (w.map (fun j ↦
    (localTraceGenerators tau A j).map E.toRingHom)).prod = _
  simp only [hG]
  rw [show (w.map (fun j ↦ totalVertexMatrix k b
      (stableRayGenerator B (schofieldColumnEquiv tau A B hs) j))).prod =
      totalVertexMatrix k b (w.map
        (stableRayGenerator B (schofieldColumnEquiv tau A B hs))).prod by
    rw [map_list_prod, List.map_map]; rfl]
  exact trace_totalVertexMatrix _

open Classical in
/-- The word traces are invariant on the common semi-invariant principal open. -/
theorem localWordTrace_gauge_invariant {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a)
    (w : List (StableRayGeneratorIndex a))
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) (x : RepVar b → k)
    (hx : MvPolynomial.eval x (schofieldPolyRight tau A) ≠ 0)
    (hx' : MvPolynomial.eval (inverseGaugeCoords b g x) (schofieldPolyRight tau A) ≠ 0) :
    MvPolynomial.principalEval _ (inverseGaugeCoords b g x) hx' (localWordTrace tau A w) =
      MvPolynomial.principalEval _ x hx (localWordTrace tau A w) := by
  let B : CoordRep k Q b := (arrowCoords b b k).symm x
  have hB : arrowCoords b b k B = x := LinearEquiv.apply_symm_apply _ _
  have hgB : arrowCoords b b k (g⁻¹ • B) = inverseGaugeCoords b g x := by
    rw [← hB, inverseGaugeCoords_apply]
  have hs : schofieldDet tau A B ≠ 0 := by rwa [← eval_schofieldPolyRight, hB]
  have hs' : schofieldDet tau A (g⁻¹ • B) ≠ 0 := by
    rwa [← eval_schofieldPolyRight, hgB]
  have h1 := principalEval_localWordTrace tau A (g⁻¹ • B) hs' w
  have h2 := principalEval_localWordTrace tau A B hs w
  have h := h1.trans ((trace_word_stableRayGenerator_gauge tau A B g⁻¹ hs hs' w).trans
    h2.symm)
  simpa only [hB, hgB] using h

open Classical in
/-- Finitely many invariant traces have polynomial numerators of one common
positive character weight. The additional numerator is the same denominator power. -/
theorem exists_same_ray_trace_numerators [Infinite k] {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a)
    (hs0 : schofieldPolyRight tau A ≠ 0)
    (S : Finset (List (StableRayGeneratorIndex a))) :
    ∃ (M : ℕ) (p : Option S → MvPolynomial (RepVar b) k), 0 < M ∧
      p none = schofieldPolyRight tau A ^ M ∧
      (∀ j, p j ∈ semiInvariants k b (M • coordLeftEulerWeight a)) ∧
      ∀ j : S, algebraMap _ (SchofieldPrincipalRing tau A) (p (some j)) =
        algebraMap _ (SchofieldPrincipalRing tau A) (schofieldPolyRight tau A) ^ M *
          localWordTrace tau A j := by
  obtain ⟨M, p, hM, hp⟩ := MvPolynomial.exists_common_principal_denominator
    (schofieldPolyRight tau A) (fun j : S ↦ localWordTrace tau A j)
  refine ⟨M, Option.elim' (schofieldPolyRight tau A ^ M) p, hM, rfl, ?_, hp⟩
  intro j
  cases j with
  | none => exact pow_mem_semiInvariants (schofieldPolyRight_mem_semiInvariants tau A) M
  | some j =>
    exact semiInvariant_of_principal_invariant hs0
      (schofieldPolyRight_mem_semiInvariants tau A) M _ (hp j)
      (localWordTrace_gauge_invariant tau A j)

open Classical in
/-- The evaluated matrix generators are full at a stable point. -/
theorem adjoin_principalEval_localTraceGenerators_eq_top [IsAlgClosed k]
    {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a)
    (B : CoordRep k Q b) (hB : IsDimensionStable (leftEulerWeight a) B)
    (hs : schofieldDet tau A B ≠ 0) :
    Algebra.adjoin k (Set.range fun j ↦ (localTraceGenerators tau A j).map
      (MvPolynomial.principalEval (schofieldPolyRight tau A) (arrowCoords b b k B)
        (by rwa [eval_schofieldPolyRight]))) = ⊤ := by
  simp only [principalEval_localTraceGenerators tau A B hs]
  have hgen := adjoin_stableRayGenerator_eq_top A B hB
    (schofieldColumnEquiv tau A B hs) (schofieldColumnEquiv_apply tau A B hs)
  rw [Set.range_comp']
  change Algebra.adjoin k ((totalVertexMatrix k b).toAlgHom ''
    Set.range (stableRayGenerator B (schofieldColumnEquiv tau A B hs))) = ⊤
  rw [Algebra.adjoin_image, hgen, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr (totalVertexMatrix k b).surjective

open Classical in
/-- Arrow first jets are the embedded arrow variations; inverse blocks do not
need to be differentiated explicitly. -/
theorem principalJetEval_localTraceGenerators_arrow {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B dB : CoordRep k Q b)
    (hs : schofieldDet tau A B ≠ 0) (i j : Q) (e : i ⟶ j) :
    (localTraceGenerators tau A (.inr (.inl ⟨i, j, e⟩))).map
      (MvPolynomial.principalJetEval (schofieldPolyRight tau A) (arrowCoords b b k B)
        (arrowCoords b b k dB) (by rwa [eval_schofieldPolyRight])) =
      Matrix.firstJet (arrowBlockMatrix k b i j (LinearMap.toMatrix' (B i j e)))
        (arrowBlockMatrix k b i j (LinearMap.toMatrix' (dB i j e))) := by
  let E := MvPolynomial.principalJetEval (schofieldPolyRight tau A) (arrowCoords b b k B)
    (arrowCoords b b k dB) (by rwa [eval_schofieldPolyRight])
  have hX : (localArrowMatrices tau A i j e).map E.toRingHom =
      Matrix.firstJet (LinearMap.toMatrix' (B i j e)) (LinearMap.toMatrix' (dB i j e)) := by
    refine Matrix.ext fun r c ↦ ?_
    change MvPolynomial.principalJetEval (schofieldPolyRight tau A)
      (arrowCoords b b k B) (arrowCoords b b k dB) (by rwa [eval_schofieldPolyRight])
      (algebraMap (MvPolynomial (RepVar b) k) (SchofieldPrincipalRing tau A)
        (MvPolynomial.X (⟨⟨i, j, e⟩, r, c⟩ : RepVar b))) = _
    rw [MvPolynomial.principalJetEval_algebraMap, MvPolynomial.jetEval_X]
    rfl
  change (localTraceGenerators tau A (.inr (.inl ⟨i, j, e⟩))).map E.toRingHom = _
  rw [localTraceGenerators, map_blockMatrixGenerators E.toRingHom]
  change arrowBlockMatrix (DualNumber k) b i j
    ((localArrowMatrices tau A i j e).map E.toRingHom) = _
  rw [hX, arrowBlockMatrix_firstJet]

end Quiver.RepSpace.Reduction
