/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ChartFiberDerivations
public import AFPublic.StretchedLRFiniteness.Skeleton.GraphPoint
public import AFPublic.StretchedLRFiniteness.Skeleton.GraphRank
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import AFPublic.StretchedLRFiniteness.Skeleton.GraphDisplacement
import AFPublic.StretchedLRFiniteness.Skeleton.FrameSections
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MovingRank
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDerivation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FrameDerivation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeFrame
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Graph and frame directions at the generic target

The graph moves by a morphism to the quotient. The upper-right block
is constant, and the two diagonal velocities cancel the graph terms.
We vary the source frame independently to supply the orbit tangent.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ} {L : Type} [Field L] [Algebra ℂ L]

local notation "R" => ChartDiagonalField ℂ a c
local notation "P" => MvPolynomial (AIdx c a) R
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "G" => VIdx a c
local notation "A" => diagonalSubrep a c
local notation "B" => diagonalQuotient a c
local notation "H" => VertexMaps L Q.Vertex (fun i => Fin (a i) → L) (fun i => Fin (a i) → L)

section
variable [Algebra (ChartDiagonalField ℂ a c) L]

private theorem graph_matrices (φ : Ω →ₐ[ℂ] L) (g : G → L)
    (hφ : ∀ r : R, algebraMap R L r = φ (ρ (C r))) :
    let p := chartPtEquiv (graphPoint φ g)
    let ξ := (arrowCoords c a L).symm fun i => φ (ρ (X i))
    (∀ i j e, LinearMap.toMatrix' (extendRep L A i j e) = p.A i j e) ∧
    (∀ i j e, LinearMap.toMatrix' (extendRep L B i j e) = p.B i j e) ∧
    (∀ i j e, LinearMap.toMatrix' (ξ i j e) = p.X i j e) := by
  intro p ξ
  refine ⟨?_, ?_, ?_⟩
  · intro i j e
    rw [toMatrix'_extendRep]
    ext r s
    rw [Matrix.map_apply, hφ]
    simp only [diagonalSubrep, arrowCoords, LinearEquiv.coe_symm_mk,
      LinearMap.toMatrix'_toLin']
    rfl
  · intro i j e
    rw [toMatrix'_extendRep]
    ext r s
    rw [Matrix.map_apply, hφ]
    simp only [diagonalQuotient, arrowCoords, LinearEquiv.coe_symm_mk,
      LinearMap.toMatrix'_toLin']
    rfl
  · intro i j e
    exact LinearMap.toMatrix'_toLin' _

/-- The diagonal displacements attached to a morphism fix the target.
The source velocity represents its connecting class. -/
theorem graph_velocity (φ : Ω →ₐ[ℂ] L) (g : G → L)
    (hφ : ∀ r : R, algebraMap R L r = φ (ρ (C r)))
    (f : homSpace A B) (E : Derivation ℂ L L) :
    let p := chartPtEquiv (graphPoint φ g)
    let ξ := (arrowCoords c a L).symm fun i => φ (ρ (X i))
    let u := fun i => LinearMap.toMatrix' ((extendHom L f).val i)
    (∀ i, E (g i) = vertexCoords a c L (extendHom L f).val i) →
    (∀ i j e, (p.A i j e).map E = p.X i j e * u i) →
    (∀ i j e, (p.B i j e).map E = -(u j * p.X i j e)) →
    (∀ i j e, (p.X i j e).map E = 0) →
    (∀ i, E (chartMap (graphPoint φ g) i) = 0) ∧
      ∀ i, E (arrowCoords a a L (extendRep L A) i) =
        arrowCoords a a L (targetExtensionDifferential ξ (extendHom L f).val) i := by
  intro p ξ u hg ha hb hx
  obtain ⟨hA, hB, hX⟩ := graph_matrices φ g hφ
  constructor
  · apply derivation_chartMap_eq_zero E _ u _ ha hb hx
    · intro i j e
      have hh := (mem_homSpace _ _ _).mp (extendHom L f).property i j e
      have he := congrArg (fun q => LinearMap.toMatrix' q) hh.symm
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, hA, hB] at he
      exact he
    · intro i
      ext r s
      exact hg ⟨i, r, s⟩
  · rintro ⟨⟨i, j, e⟩, r, s⟩
    change E (LinearMap.toMatrix' (extendRep L A i j e) r s) =
      LinearMap.toMatrix' ((ξ i j e).comp ((extendHom L f).val i)) r s
    rw [hA, LinearMap.toMatrix'_comp, show LinearMap.toMatrix' (ξ i j e) = _ from hX i j e]
    exact congrFun (congrFun (ha i j e) r) s

end

section
variable [Algebra (ChartDiagonalField ℂ a c) L]

private theorem graph_frame_derivation
    (φ : Ω →ₐ[ℂ] L) (g : G → L)
    (hφ : ∀ r : R, algebraMap R L r = φ (ρ (C r)))
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) L)
    (hlift : ∀ (D : Derivation ℂ Ω Ω) (w : G → L)
      (N : ∀ i, Matrix (Fin (a i)) (Fin (a i)) L),
      ∃ E : Derivation ℂ L L, (∀ z, E (φ z) = φ (D z)) ∧ (∀ i, E (g i) = w i) ∧
        (∀ i, (U i).val.map E = N i * (U i).val))
    (t : homSpace A B × H) :
    let ξ := (arrowCoords c a L).symm fun i => φ (ρ (X i))
    let e := (arrowCoords a a L).trans (inverseGaugeCoords a (linearGaugeOfMatrices U))
    ∃ (D : Derivation ℂ Ω Ω) (E : Derivation ℂ L L),
      (∀ z, E (φ z) = φ (D z)) ∧
      (∀ r : R, ∃ q : P, q.totalDegree ≤ 1 ∧ D (ρ (C r)) = ρ q) ∧
      (∀ i : AIdx c a, D (ρ (X i)) = 0) ∧
      (∀ i, E (chartMap (graphPoint φ g) i) = 0) ∧
      ∀ i, E (e (extendRep L A) i) =
        e (targetExtensionDifferential ξ (extendHom L t.1).val +
          homDifferential (extendRep L A) (extendRep L A) t.2) i := by
  intro ξ e
  obtain ⟨D, hd, hx, h⟩ :=
    exists_graph_displacement φ g (fun i => LinearMap.toMatrix' (t.1.val i))
  obtain ⟨E, hD, hg, hU⟩ := hlift D (vertexCoords a c L (extendHom L t.1).val)
    (fun i => LinearMap.toMatrix' (t.2 i))
  obtain ⟨ha, hb, hz⟩ := h E hD
  have hu (i) : LinearMap.toMatrix' ((extendHom L t.1).val i) =
      (LinearMap.toMatrix' (t.1.val i)).map (fun r => φ (ρ (C r))) := by
    rw [toMatrix'_extendHom]
    exact congrArg (Matrix.map _) (funext hφ)
  have hvel := graph_velocity φ g hφ t.1 E hg
  simp only [hu] at hvel
  obtain ⟨hy, hv⟩ := hvel ha hb hz
  exact ⟨D, E, hD, hd, hx, hy, derivation_inverseGaugeCoords E U (extendRep L A)
    (targetExtensionDifferential ξ (extendHom L t.1).val) t.2 hU hv⟩

end

/-- Moving a subrepresentation at fixed target and changing its frame gives
the required fiber coordinates in every injective chart without interior components. -/
theorem chartFiberCoordinates_of_no_interior
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) : ChartFiberCoordinates a c := by
  classical
  let _ : Nonempty (RepVar a) := nonempty_repVar_of_reduced _ hp
  obtain ⟨K, _, _, φ, g, U, hg, hlift⟩ :=
    @exists_free_graph_frame ℂ Ω Q.Vertex _ _ _ a c
  let _ : Algebra R K := (φ.toRingHom.comp ((ρ).comp C)).toAlgebra
  have hφ (r : R) : algebraMap R K r = φ (ρ (C r)) := rfl
  let z := fun i : AIdx c a => φ (ρ (X i))
  have hz : AlgebraicIndependent R z := graph_extension_independent φ.toRingHom hφ
  obtain ⟨n, bH, hd, hlin⟩ := graph_connecting_independent hp hi hExt z hz
  let ξ := (arrowCoords c a K).symm z
  let e := (arrowCoords a a K).trans (inverseGaugeCoords a (linearGaugeOfMatrices U))
  have hr := moving_rank_of_independent A B bH ξ hd hlin e
  choose D E hD hdeg hZ hfix hval using graph_frame_derivation φ g hφ U hlift
  obtain ⟨hy, ht⟩ := graphPoint_generic hExt φ g hg
  obtain ⟨u, hs⟩ := exists_frame_scalar φ hφ U
  refine ChartFiberCoordinates.of_derivations φ.toRingHom D E hD hdeg hZ
    (chartMap (graphPoint φ g)) hy hfix (e (extendRep K A)) ?_ ht u hs
  have he : (fun t i => E t (e (extendRep K A) i)) =
      (fun t => e (targetExtensionDifferential ξ (extendHom K t.1).val +
        homDifferential (extendRep K A) (extendRep K A) t.2)) :=
    funext fun t => funext (hval t)
  rw [he]
  exact hr

/-- On an Ext-zero injective chart without interior components the source
degree is bounded by the coefficient alone. -/
theorem sourceDegree_le_of_injective_no_interior
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hi : ¬ InteriorMixedComponent ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ (Pair.coeff ⟨Q, a, a + c⟩ - 1) ^ 2 + 1 :=
  (chartFiberCoordinates_of_no_interior hp hi hExt).sourceDegree_le hp hi hExt

/-- If both degrees exceed the graph bound, at least one orientation has
a mixed component with nonzero kernel, image and cokernel. -/
theorem interior_of_choose_two_lt (p : Pair) (hp : p.IsReduced)
    (hd : (p.coeff - 1).choose 2 + 1 < min p.sourceDegree p.targetDegree) :
    InteriorMixedComponent p ∨ InteriorMixedComponent (reciprocalPair p) := by
  have hcase (q : Pair) (hq : q.IsReduced)
      (hl : (q.coeff - 1).choose 2 + 1 < q.sourceDegree)
      (ho : DerivativeObstruction q) : InteriorMixedComponent q := by
    by_contra hn
    obtain ⟨b, hb, he, _⟩ := ho
    rcases q with ⟨Q', s, t⟩
    change Q'.Vertex → ℕ at b
    change t = s + b at hb
    subst t
    have hs := (chartFiberCoordinates_of_no_interior hq hn he).separatesOnFiber hq hn
    exact hl.not_ge (sourceDegree_le_choose_two_of_separatesOnFiber hq hn he hs)
  have hsmall : p.coeff - 1 < min p.sourceDegree p.targetDegree := by
    refine lt_of_le_of_lt ?_ hd
    generalize p.coeff - 1 = n
    rw [Nat.choose_two_right]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one]
      have : n * 2 ≤ (n + 1) * n := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
      lia
  rcases interiorMixedComponent_or_derivativeObstruction p hp hsmall with hi | ho | ho
  · exact Or.inl hi
  · exact Or.inl (hcase p hp (hd.trans_le (min_le_left _ _)) ho)
  · refine Or.inr (hcase _ (reciprocalPair_reduced p hp) ?_ ho)
    rw [reciprocalPair_coeff, reciprocalPair_sourceDegree]
    exact hd.trans_le (min_le_right _ _)

/-- If both degrees exceed the graph bound, at least one orientation has
a mixed component with nonzero kernel, image and cokernel. -/
theorem interior_of_large_degrees (p : Pair) (hp : p.IsReduced)
    (hd : (p.coeff - 1) ^ 2 + 1 < min p.sourceDegree p.targetDegree) :
    InteriorMixedComponent p ∨ InteriorMixedComponent (reciprocalPair p) := by
  exact interior_of_choose_two_lt p hp
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.choose_le_pow _ _) 1) hd)

end StretchedLRFiniteness.Skeleton
