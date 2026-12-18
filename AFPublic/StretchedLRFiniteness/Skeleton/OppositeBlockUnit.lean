/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayBlockMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters

/-! # Covariant opposite matrix units -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial
open scoped Matrix

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- The map from the vertex to the arrow term associated to an opposite block. -/
@[expose] public def oppositeBlockApply (τ : AIdx a b ≃ VIdx a b)
    (G : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ))
    (W : CoordRep ℂ Q.Vertex b)
    (F : VertexMaps ℂ Q.Vertex (fun v ↦ Fin (a v) → ℂ) (fun v ↦ Fin (b v) → ℂ)) :
    ArrowMaps ℂ Q.Vertex (fun v ↦ Fin (a v) → ℂ) (fun v ↦ Fin (b v) → ℂ) :=
  (arrowCoords a b ℂ).symm
    (G.map (eval (arrowCoords b b ℂ W)) *ᵥ
      (LinearEquiv.funCongrLeft ℂ ℂ τ) (vertexCoords a b ℂ F))

private def arrowCopyOf (p : AIdx a b) : ArrowCopy a := ⟨p.1, p.2.2⟩

private def arrowTargetOf (p : AIdx a b) : VertexCopy b := ⟨p.1.2.1, p.2.1⟩

private def vertexCopyOf (p : VIdx a b) : VertexCopy a := ⟨p.1, p.2.2⟩

private def vertexTargetOf (p : VIdx a b) : VertexCopy b := ⟨p.1, p.2.1⟩

private theorem arrow_index_eq {p q : AIdx a b}
    (hc : arrowCopyOf p = arrowCopyOf q) (ht : arrowTargetOf p = arrowTargetOf q) : p = q := by
  rcases p with ⟨e, r, s⟩
  rcases q with ⟨f, t, u⟩
  obtain rfl : e = f := congrArg Sigma.fst hc
  have hrs : r = t := by simpa [arrowTargetOf] using ht
  have hsu : s = u := by simpa [arrowCopyOf] using hc
  subst t
  subst u
  rfl

private theorem vertex_index_eq {p q : VIdx a b}
    (hc : vertexCopyOf p = vertexCopyOf q) (ht : vertexTargetOf p = vertexTargetOf q) :
    p = q := by
  rcases p with ⟨v, r, s⟩
  rcases q with ⟨w, t, u⟩
  obtain rfl : v = w := congrArg Sigma.fst hc
  have hrs : r = t := by simpa [vertexTargetOf] using ht
  have hsu : s = u := by simpa [vertexCopyOf] using hc
  subst t
  subst u
  rfl

open Classical in
private def projectOpposite (τ : AIdx a b ≃ VIdx a b) (d : ArrowCopy a) (c : VertexCopy a)
    (P : Matrix (VertexCopy b) (VertexCopy b) (MvPolynomial (RepVar b) ℂ)) :
    Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ) :=
  fun p q ↦ if arrowCopyOf p = d ∧ vertexCopyOf (τ q) = c then
    P (arrowTargetOf p) (vertexTargetOf (τ q)) else 0

open Classical in
private theorem projectOpposite_apply (τ : AIdx a b ≃ VIdx a b)
    (d : ArrowCopy a) (c : VertexCopy a)
    (P : Matrix (VertexCopy b) (VertexCopy b) (MvPolynomial (RepVar b) ℂ))
    (W : CoordRep ℂ Q.Vertex b)
    (F : VertexMaps ℂ Q.Vertex (fun v ↦ Fin (a v) → ℂ) (fun v ↦ Fin (b v) → ℂ))
    (v w : Q.Vertex) (e : v ⟶ w) (u : Fin (a v)) :
    oppositeBlockApply τ (projectOpposite τ d c P) W F v w e (Pi.single u 1) =
      if (⟨⟨v, w, e⟩, u⟩ : ArrowCopy a) = d then
        (totalVertexMatrix ℂ b).symm (P.map (eval (arrowCoords b b ℂ W)))
          (Pi.single c.1 (F c.1 (Pi.single c.2 1))) w
      else 0 := by
  funext r
  let evalW := eval (arrowCoords b b ℂ W)
  let p : AIdx a b := ⟨⟨v, w, e⟩, r, u⟩
  change arrowCoords a b ℂ (oppositeBlockApply τ (projectOpposite τ d c P) W F) p = _
  rw [oppositeBlockApply, LinearEquiv.apply_symm_apply]
  change (∑ q : AIdx a b, evalW (projectOpposite τ d c P p q) *
      vertexCoords a b ℂ F (τ q)) = _
  by_cases hd : (⟨⟨v, w, e⟩, u⟩ : ArrowCopy a) = d
  · rw [ite_eq_left hd]
    let x : ∀ z : Q.Vertex, Fin (b z) → ℂ := Pi.single c.1 (F c.1 (Pi.single c.2 1))
    change (∑ q : AIdx a b, evalW (projectOpposite τ d c P p q) *
        vertexCoords a b ℂ F (τ q)) =
      ∑ t : VertexCopy b, evalW (P ⟨w, r⟩ t) * x t.1 t.2
    rw [← τ.symm.sum_comp (fun q ↦ evalW (projectOpposite τ d c P p q) *
      vertexCoords a b ℂ F (τ q))]
    have hdp : arrowCopyOf p = d := hd
    simp only [projectOpposite, hdp, true_and, Equiv.apply_symm_apply, apply_ite, map_zero,
      ite_mul, zero_mul, Fintype.sum_sigma, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro t _
    rcases c with ⟨c, s⟩
    by_cases hz : z = c
    · subst z
      simp [x, p, arrowTargetOf, vertexCopyOf, vertexTargetOf, vertexCoords,
        LinearMap.toMatrix'_apply]
    · have hne (s' : Fin (a z)) : (⟨z, s'⟩ : VertexCopy a) ≠ ⟨c, s⟩ :=
        fun h ↦ hz (congrArg Sigma.fst h)
      simp [x, vertexCopyOf, hne, Pi.single_eq_of_ne hz]
  · have hdp : arrowCopyOf p ≠ d := hd
    simp [projectOpposite, hdp, hd]

open Classical in
/-- Each matrix unit in the opposite block has a polynomial lift of the common
covariance weight whenever all total-vertex matrix values do. -/
public theorem exists_covariant_oppositeBlock_units (τ : AIdx a b ≃ VIdx a b)
    (B : CoordRep ℂ Q.Vertex b) (n : ℕ)
    (hP : ∀ T : Module.End ℂ (∀ v : Q.Vertex, Fin (b v) → ℂ),
      ∃ P : Matrix (VertexCopy b) (VertexCopy b) (MvPolynomial (RepVar b) ℂ),
        P.map (eval (arrowCoords b b ℂ B)) = totalVertexMatrix ℂ b T ∧
        ∀ (W : CoordRep ℂ Q.Vertex b)
          (g : GaugeGroup ℂ Q.Vertex (fun v ↦ Fin (b v) → ℂ))
          (x : ∀ v : Q.Vertex, Fin (b v) → ℂ),
          (totalVertexMatrix ℂ b).symm (P.map (eval (arrowCoords b b ℂ (g • W))))
            (fun v ↦ g v (x v)) =
          fun v ↦ (χ_right a g ^ n) •
            g v ((totalVertexMatrix ℂ b).symm (P.map (eval (arrowCoords b b ℂ W))) x v))
    (i j : AIdx a b) :
    ∃ G : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ),
      G.map (eval (arrowCoords b b ℂ B)) = Matrix.single i j 1 ∧
      ∀ (W : CoordRep ℂ Q.Vertex b) (g : GaugeGroup ℂ Q.Vertex (fun v ↦ Fin (b v) → ℂ))
        (F : VertexMaps ℂ Q.Vertex (fun v ↦ Fin (a v) → ℂ) (fun v ↦ Fin (b v) → ℂ)),
        oppositeBlockApply τ G (g • W) (familyChange 1 g F) =
          (χ_right a g ^ n) • arrowChange 1 g (oppositeBlockApply τ G W F) := by
  let T := (totalVertexMatrix ℂ b).symm
    (Matrix.single (arrowTargetOf i) (vertexTargetOf (τ j)) 1)
  obtain ⟨P, hB, hCov⟩ := hP T
  have hUnit : P.map (eval (arrowCoords b b ℂ B)) =
      Matrix.single (arrowTargetOf i) (vertexTargetOf (τ j)) 1 :=
    hB.trans ((totalVertexMatrix ℂ b).apply_symm_apply _)
  let d := arrowCopyOf i
  let c := vertexCopyOf (τ j)
  refine ⟨projectOpposite τ d c P, ?_, ?_⟩
  · apply Matrix.ext
    intro p q
    change eval (arrowCoords b b ℂ B) (projectOpposite τ d c P p q) = _
    by_cases hp : arrowCopyOf p = d
    · by_cases hq : vertexCopyOf (τ q) = c
      · simp only [projectOpposite, hp, hq, and_self, ite_true]
        change P.map (eval (arrowCoords b b ℂ B)) (arrowTargetOf p) (vertexTargetOf (τ q)) = _
        rw [hUnit]
        have he : (arrowTargetOf i = arrowTargetOf p ∧
            vertexTargetOf (τ j) = vertexTargetOf (τ q)) ↔ i = p ∧ j = q :=
          and_congr
            ⟨fun h ↦ (arrow_index_eq hp h.symm).symm, congrArg arrowTargetOf⟩
            ⟨fun h ↦ (τ.injective (vertex_index_eq hq h.symm)).symm,
              fun h ↦ congrArg (fun x ↦ vertexTargetOf (τ x)) h⟩
        simp only [Matrix.single_apply, he]
      · have hne : j ≠ q := fun h ↦ hq (congrArg (fun x ↦ vertexCopyOf (τ x)) h.symm)
        simp [projectOpposite, hq, hne]
    · have hne : i ≠ p := fun h ↦ hp (congrArg arrowCopyOf h.symm)
      simp [projectOpposite, hp, hne]
  · intro W g F
    funext v w e
    apply (Pi.basisFun ℂ (Fin (a v))).ext
    intro u
    rw [Pi.basisFun_apply]
    change oppositeBlockApply τ (projectOpposite τ d c P) (g • W) (familyChange 1 g F)
        v w e (Pi.single u 1) =
      (χ_right a g ^ n) • g w (oppositeBlockApply τ (projectOpposite τ d c P) W F
        v w e (Pi.single u 1))
    rw [projectOpposite_apply, projectOpposite_apply]
    by_cases hd : (⟨⟨v, w, e⟩, u⟩ : ArrowCopy a) = d
    · rw [ite_eq_left hd, ite_eq_left hd]
      let x : ∀ z : Q.Vertex, Fin (b z) → ℂ := Pi.single c.1 (F c.1 (Pi.single c.2 1))
      have hx : (Pi.single c.1 (familyChange 1 g F c.1 (Pi.single c.2 1)) :
          ∀ z : Q.Vertex, Fin (b z) → ℂ) = fun z ↦ g z (x z) := by
        funext z
        by_cases hz : z = c.1
        · subst z
          simp [x]
        · simp [x, Pi.single_eq_of_ne hz]
      rw [hx]
      exact congrFun (hCov W g x) w
    · simp [hd]

end StretchedLRFiniteness.Skeleton
