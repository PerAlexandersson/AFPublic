/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ReducibleDetector
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Testing generic trace weights at complex sources -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

private theorem targetBaseChange_eq_map :
    targetBaseChange a b = map (algebraMap ℂ (TwoSourceField a)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    suffices algebraMap (MvPolynomial (RepVar a ⊕ RepVar a) ℂ) (TwoSourceField a) (C c) =
        algebraMap ℂ (TwoSourceField a) c by
      simpa [targetBaseChange, genericOuter, genericRight] using this
    exact (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (RepVar a ⊕ RepVar a) ℂ)
      (TwoSourceField a) c).symm
  · intro i
    simp [targetBaseChange, genericOuter, genericRight]

open Classical in
private theorem eval_sourceExtensionBlock_eq {F K : Type} [Field F] [Field K]
    (f : F →+* K) (τ : AIdx a b ≃ VIdx a b) (U : CoordRep F Q.Vertex a)
    (y : RepVar b → K) :
    (sourceExtensionBlock τ U).map ((eval y).comp (map f)) =
      (rightSchofieldMatrix τ U).map ((eval (0 : RepVar b → K)).comp (map f)) := by
  have h := eval_rightSchofieldMatrix τ U (0 : CoordRep F Q.Vertex b)
  rw [show arrowCoords b b F (0 : CoordRep F Q.Vertex b) = 0 from map_zero _] at h
  have h0 : (eval (0 : RepVar b → K)).comp (map f) =
      f.comp (eval (0 : RepVar b → F)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  rw [h0]
  ext i j
  change eval y (map f (C ((diffMatrix U (0 : CoordRep F Q.Vertex b)).submatrix id τ i j))) =
    f (eval 0 (rightSchofieldMatrix τ U i j))
  rw [map_C, eval_C]
  exact congrArg f (congrFun (congrFun h i) j).symm

open Classical in
/-- Complex tests of every source contraction suffice for the generic trace weight. -/
theorem mem_traceWeightSpace_of_complex (τ : AIdx a b ≃ VIdx a b) (n : ℕ)
    (G : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ))
    (hG : ∀ U V ξ : CoordRep ℂ Q.Vertex a,
      Matrix.trace ((rightSchofieldMatrix τ U).adjugate * sourceExtensionBlock τ ξ *
        (rightSchofieldMatrix τ V).adjugate * G) ∈
          semiInvariants ℂ b (n • eulerWeightLeft a)) :
    G.map (targetBaseChange a b) ∈ traceWeightSpace τ n := by
  let K := TwoSourceField a
  let ι := algebraMap ℂ K
  let : Infinite K := Infinite.of_injective ι ι.injective
  let P := G.map (targetBaseChange a b)
  let σ := RepVar a ⊕ (RepVar a ⊕ RepVar a)
  let i₁ : RepVar a → σ := Sum.inl
  let i₂ : RepVar a → σ := Sum.inr ∘ Sum.inl
  let i₃ : RepVar a → σ := Sum.inr ∘ Sum.inr
  let M (i : RepVar a → σ) (y : RepVar b → K) :
      Matrix (AIdx a b) (AIdx a b) (MvPolynomial σ K) :=
    ((diffMatrixPoly a b).submatrix id τ).map
      (eval₂Hom (Int.castRingHom _) (Sum.elim (X ∘ i) (C ∘ y)))
  have hM {F : Type} [Field F] (f : F →+* K) (i : RepVar a → σ) (y : RepVar b → K)
      (z : σ → K) (U : CoordRep F Q.Vertex a)
      (hz : ∀ r, z (i r) = f (arrowCoords a a F U r)) :
      (M i y).map (eval z) = (rightSchofieldMatrix τ U).map ((eval y).comp (map f)) := by
    have he : (eval z).comp (eval₂Hom (Int.castRingHom (MvPolynomial σ K))
        (Sum.elim (X ∘ i) (C ∘ y))) =
        ((eval y).comp (map f)).comp (rightSpecialization (b := b) U) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [rightSpecialization]
      · rintro (r | r)
        · simp [rightSpecialization, hz]
        · simp [rightSpecialization]
    ext r s
    exact DFunLike.congr_fun he (((diffMatrixPoly a b).submatrix id τ) r s)
  let F (y : RepVar b → K) : MvPolynomial σ K :=
    Matrix.trace ((M i₁ y).adjugate * M i₃ 0 * (M i₂ y).adjugate * (P.map (eval y)).map C)
  have hF {L : Type} [Field L] (f : L →+* K)
      (H : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) L))
      (hH : H.map (map f) = P) (y : RepVar b → K)
      (z : σ → K) (U V ξ : CoordRep L Q.Vertex a)
      (h₁ : ∀ r, z (i₁ r) = f (arrowCoords a a L U r))
      (h₂ : ∀ r, z (i₂ r) = f (arrowCoords a a L V r))
      (h₃ : ∀ r, z (i₃ r) = f (arrowCoords a a L ξ r)) :
      eval z (F y) = eval y (map f (Matrix.trace ((rightSchofieldMatrix τ U).adjugate *
        sourceExtensionBlock τ ξ * (rightSchofieldMatrix τ V).adjugate * H))) := by
    let e := (eval y).comp (map f)
    change eval z (F y) = e (Matrix.trace _)
    have hp : ((P.map (eval y)).map (C : K →+* MvPolynomial σ K)).map (eval z) = H.map e := by
      rw [← hH]
      ext r s
      exact eval_C _
    have hadj {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
        (A : Matrix (AIdx a b) (AIdx a b) R) :
        A.adjugate.map φ = (A.map φ).adjugate := φ.map_adjugate A
    simp only [F, AddMonoidHom.map_trace, Matrix.map_mul, hadj]
    rw [hM f i₁ y z U h₁, hM f i₂ y z V h₂, hM f i₃ 0 z ξ h₃,
      ← eval_sourceExtensionBlock_eq f τ ξ y, hp]
  intro ξ g
  apply MvPolynomial.funext
  intro x
  let y := inverseGaugeCoords b g x
  let c : K := weightCharacter (n • eulerWeightLeft a) g
  have hpoly : F y = C c * F x := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range ι)
      (fun _ ↦ Set.infinite_range_of_injective ι.injective)
    intro z hz
    choose u hu using fun r ↦ hz r (Set.mem_univ _)
    let U : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm (u ∘ i₁)
    let V : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm (u ∘ i₂)
    let η : CoordRep ℂ Q.Vertex a := (arrowCoords a a ℂ).symm (u ∘ i₃)
    have hP : G.map (map ι) = P := by
      change G.map (map ι) = G.map (targetBaseChange a b)
      rw [targetBaseChange_eq_map]
    have he (w : RepVar b → K) := hF ι G hP
      w z U V η (fun r ↦ by simpa [U] using (hu (i₁ r)).symm)
      (fun r ↦ by simpa [V] using (hu (i₂ r)).symm)
      (fun r ↦ by simpa [η] using (hu (i₃ r)).symm)
    have h := Spanning.map_mem_semiInvariants (K := K) (hG U V η)
    have hg := congrArg (eval x) (h g)
    rw [eval_polynomialGaugePullback, smul_eq_C_mul, map_mul, eval_C] at hg
    rw [map_mul, eval_C, he y, he x]
    exact hg
  let U := sourcePoint a Sum.inl
  let V := sourcePoint a Sum.inr
  let z : σ → K := Sum.elim (arrowCoords a a K U)
    (Sum.elim (arrowCoords a a K V) (arrowCoords a a K ξ))
  have hP : P.map (map (RingHom.id K)) = P := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.map_id (P i j)
  have he (w : RepVar b → K) := hF (RingHom.id K) P hP w z U V ξ
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h := congrArg (eval z) hpoly
  rw [map_mul, eval_C, he y, he x, MvPolynomial.map_id] at h
  change eval x (polynomialGaugePullback b g (oppositeTrace τ P ξ)) =
    eval x (c • oppositeTrace τ P ξ)
  rw [eval_polynomialGaugePullback, smul_eq_C_mul, map_mul, eval_C]
  simpa only [oppositeTrace, LinearMap.coe_mk, AddHom.coe_mk, genericSourceMatrix_eq, U, V, y]
    using h

end StretchedLRFiniteness.Skeleton
