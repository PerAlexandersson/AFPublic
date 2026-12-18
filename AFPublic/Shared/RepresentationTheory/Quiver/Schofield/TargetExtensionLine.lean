/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnectingDeterminant
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Tactic

/-! # Schofield lines in extension coordinates -/

public section

noncomputable section

namespace Quiver.RepSpace

open Module Reduction

variable {Q k : Type} [Quiver.{0} Q] [Field k] (a c : Q → ℕ)

local notation "U" => fun i => Fin (a i) → k
local notation "D" => fun i => Fin (c i) → k
local notation "Y" => fun i => Fin ((a + c) i) → k
local notation "V" => VertexMaps k Q U U × VertexMaps k Q U D
local notation "W" => ArrowMaps k Q U U × ArrowMaps k Q U D

private def glue {m n : ℕ} {X : Type} [AddCommGroup X] [Module k X]
    (p : X →ₗ[k] (Fin m → k)) (q : X →ₗ[k] (Fin n → k)) :
    X →ₗ[k] (Fin (m + n) → k) :=
  (coordinatePairEquiv m n).toLinearMap.comp (p.prod q)

private def glueV : V ≃ₗ[k] VertexMaps k Q U Y where
  toFun x i := glue (x.1 i) (x.2 i)
  invFun y :=
    (fun i => (LinearMap.fst k _ _).comp
      ((coordinatePairEquiv _ _).symm.toLinearMap.comp (y i)),
     fun i => (LinearMap.snd k _ _).comp
      ((coordinatePairEquiv _ _).symm.toLinearMap.comp (y i)))
  left_inv x := by ext <;> simp [glue]
  right_inv y := by ext; simp [glue]
  map_add' x y := by ext; simp [glue, ← Prod.mk_add_mk]
  map_smul' t x := by ext; simp [glue, ← Prod.smul_mk]

private def glueW : W ≃ₗ[k] ArrowMaps k Q U Y where
  toFun x i j r := glue (x.1 i j r) (x.2 i j r)
  invFun y :=
    (fun i j r => (LinearMap.fst k _ _).comp
      ((coordinatePairEquiv _ _).symm.toLinearMap.comp (y i j r)),
     fun i j r => (LinearMap.snd k _ _).comp
      ((coordinatePairEquiv _ _).symm.toLinearMap.comp (y i j r)))
  left_inv x := by ext <;> simp [glue]
  right_inv y := by ext; simp [glue]
  map_add' x y := by ext; simp [glue, ← Prod.mk_add_mk]
  map_smul' t x := by ext; simp [glue, ← Prod.smul_mk]

variable {a c}

/-- The actual target representation with graph zero. -/
@[expose] def extensionTarget (x : RepVar a → k) (y : RepVar c → k) (z : AIdx c a → k) :
    CoordRep k Q (a + c) :=
  (arrowCoords _ _ k).symm (chartMap (α := a) (β := c)
    (Sum.elim 0 (Sum.elim x (Sum.elim y z))))

/-- The extension target acts by the upper block matrix in the paired coordinates. -/
theorem extensionTarget_apply (x : RepVar a → k) (y : RepVar c → k)
    (z : AIdx c a → k) (i j : Q) (r : i ⟶ j) (u : Fin (a i) → k) (v : Fin (c i) → k) :
    extensionTarget x y z i j r (coordinatePairEquiv _ _ (u, v)) =
      coordinatePairEquiv _ _
        (((arrowCoords a a k).symm x i j r) u + ((arrowCoords c a k).symm z i j r) v,
          ((arrowCoords c c k).symm y i j r) v) := by
  let p : ChartPt a c k := chartPtEquiv (Sum.elim 0 (Sum.elim x (Sum.elim y z)))
  change Matrix.toLin' ((chartBlock p i j r).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm) _ = coordinatePairEquiv _ _
      (Matrix.toLin' (p.A i j r) u + Matrix.toLin' (p.X i j r) v, Matrix.toLin' (p.B i j r) v)
  have hc : p.C = 0 := rfl
  rw [Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv]
  have he : (coordinatePairEquiv (a i) (c i) (u, v)) ∘ finSumFinEquiv = Sum.elim u v := by
    funext l
    cases l <;> simp [Equiv.sumArrowEquivProdArrow, coordinatePairEquiv,
      LinearEquiv.sumArrowLequivProdArrow]
  simp only [Equiv.symm_symm, he, chartBlock, hc, Pi.zero_apply, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, add_zero, Matrix.fromBlocks_mulVec, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, zero_add]
  rfl

private def splitDiff (A : CoordRep k Q a) (Y' : CoordRep k Q (a + c)) : V →ₗ[k] W :=
  (glueW a c).symm.toLinearMap.comp ((homDifferential A Y').comp (glueV a c).toLinearMap)

private theorem splitDiff_target (x : RepVar a → k) (y : RepVar c → k)
    (z : AIdx c a → k) (v : V) :
    let A : CoordRep k Q a := (arrowCoords a a k).symm x
    let B : CoordRep k Q c := (arrowCoords c c k).symm y
    splitDiff A (extensionTarget x y z) v =
      (homDifferential A A v.1 + targetExtensionDifferential ((arrowCoords c a k).symm z) v.2,
        homDifferential A B v.2) := by
  intro A B
  apply (glueW a c).symm_apply_eq.mpr
  funext i j r
  refine LinearMap.ext fun u ↦ ?_
  change extensionTarget x y z i j r (coordinatePairEquiv _ _ (v.1 i u, v.2 i u)) -
    coordinatePairEquiv _ _ (v.1 j (A i j r u), v.2 j (A i j r u)) =
    coordinatePairEquiv _ _
      (homDifferential A A v.1 i j r u +
        targetExtensionDifferential ((arrowCoords c a k).symm z) v.2 i j r u,
       homDifferential A B v.2 i j r u)
  rw [extensionTarget_apply, ← map_sub]
  congr 1
  apply Prod.ext
  · simp [A, homDifferential, targetExtensionDifferential]
    abel
  · rfl

private theorem splitDiff_source (A d : CoordRep k Q a) :
    splitDiff (c := c) d 0 ((homSpaceId A).val, 0) = (-d, 0) := by
  apply (glueW a c).symm_apply_eq.mpr
  funext i j r
  refine LinearMap.ext fun u ↦ ?_
  change (0 : (Fin ((a + c) j) → k)) - coordinatePairEquiv _ _ (d i j r u, 0) =
    coordinatePairEquiv _ _ (-d i j r u, 0)
  rw [zero_sub, ← map_neg]
  simp

private theorem splitDiff_line (A d : CoordRep k Q a) (Y' : CoordRep k Q (a + c)) (t : k) :
    splitDiff (A + t • d) Y' = splitDiff A Y' + t • splitDiff d 0 := by
  have he : homDifferential (A + t • d) Y' =
      homDifferential A Y' + t • homDifferential d (0 : CoordRep k Q (a + c)) := by
    refine LinearMap.ext fun v ↦ ?_
    funext i j r
    refine LinearMap.ext fun u ↦ ?_
    simp [homDifferential_apply, sub_eq_add_neg, add_assoc, add_comm]
  refine LinearMap.ext fun v ↦ ?_
  simp [splitDiff, he]

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

private theorem splitDiff_det (τ : AIdx a (a + c) ≃ VIdx a (a + c))
    [DecidableEq (AIdx a (a + c))]
    (A : CoordRep k Q a) (Y' : CoordRep k Q (a + c)) :
    schofieldDet τ A Y' =
      (LinearMap.toMatrix
        (((Pi.basisFun k _).reindex τ.symm).map
          ((vertexCoords a (a + c) k).symm.trans (glueV a c).symm))
        ((Pi.basisFun k _).map ((arrowCoords a (a + c) k).symm.trans (glueW a c).symm))
        (splitDiff A Y')).det := by
  classical
  unfold schofieldDet
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, splitDiff, diffMatrix, LinearMap.toMatrix'_apply]

/-- Line evaluations of the original Schofield determinant in the graph-zero chart
suffice for the exact minor span, in the full extension coordinate basis. -/
theorem range_schofield_extension_standard [Infinite k] {n : ℕ}
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) (x : RepVar a → k) (y : RepVar c → k)
    (A : CoordRep k Q a) (B : CoordRep k Q c)
    (hx : A = (arrowCoords a a k).symm x) (hy : B = (arrowCoords c c k).symm y)
    (hid : homSpaceId A ≠ 0) (hd : finrank k (homSpace A A) = 1)
    (hs : Function.Surjective (homDifferential A B))
    (h : Basis (Fin n) k (homSpace A B)) (e : Basis (Fin (n + 1)) k (extSpace A A))
    (P : (RepVar a → k) → MvPolynomial (AIdx c a) k)
    (hP : ∀ w z, ∃ p : Polynomial k, MvPolynomial.eval z (P w) = p.coeff 1 ∧
      ∀ t : k, let d : CoordRep k Q a := (arrowCoords a a k).symm w
               p.eval t = schofieldDet τ (A + t • d) (extensionTarget x y z)) :
    ∃ bZ : Basis (AIdx c a) k (ArrowMaps k Q D U),
      bZ = (Pi.basisFun k (AIdx c a)).map (arrowCoords c a k).symm ∧ Set.range P =
      (Submodule.span k (Set.range (Matrix.signedMaximalMinor
        (targetConnectingMatrix A B h e bZ))) : Set (MvPolynomial (AIdx c a) k)) := by
  classical
  let bZ := (Pi.basisFun k (AIdx c a)).map (arrowCoords c a k).symm
  let b := ((Pi.basisFun k _).reindex τ.symm).map
    ((vertexCoords a (a + c) k).symm.trans (glueV a c).symm)
  let d := (Pi.basisFun k _).map ((arrowCoords a (a + c) k).symm.trans (glueW a c).symm)
  refine ⟨bZ, rfl, range_target_connecting A B _ hid hd hs b d h e bZ
    (fun w => -(arrowCoords a a k).symm w) ?_ P ?_⟩
  · intro δ
    exact ⟨arrowCoords a a k (-δ), by simp⟩
  intro w z
  obtain ⟨p, hp, ht⟩ := hP w z
  let Δ : CoordRep k Q a := (arrowCoords a a k).symm w
  refine ⟨splitDiff A (extensionTarget x y z), splitDiff Δ 0, p, hp, ?_, ?_,
    splitDiff_source A Δ⟩
  · intro t
    rw [← splitDiff_line, ht, splitDiff_det]
  · intro v
    have hz : (∑ i, z i • bZ i) = (arrowCoords c a k).symm z := by
      have hh := congrArg (arrowCoords c a k).symm ((Pi.basisFun k (AIdx c a)).sum_repr z)
      simpa only [map_sum, map_smul, Pi.basisFun_repr, bZ, Basis.map_apply] using hh
    rw [hz, hx, hy]
    exact splitDiff_target x y z v

/-- Line evaluations of the original Schofield determinant in the graph-zero chart
suffice for the exact minor span, in the full extension coordinate basis. -/
theorem range_schofield_extension [Infinite k] {n : ℕ}
    (τ : AIdx a (a + c) ≃ VIdx a (a + c)) (x : RepVar a → k) (y : RepVar c → k)
    (A : CoordRep k Q a) (B : CoordRep k Q c)
    (hx : A = (arrowCoords a a k).symm x) (hy : B = (arrowCoords c c k).symm y)
    (hid : homSpaceId A ≠ 0) (hd : finrank k (homSpace A A) = 1)
    (hs : Function.Surjective (homDifferential A B))
    (h : Basis (Fin n) k (homSpace A B)) (e : Basis (Fin (n + 1)) k (extSpace A A))
    (P : (RepVar a → k) → MvPolynomial (AIdx c a) k)
    (hP : ∀ w z, ∃ p : Polynomial k, MvPolynomial.eval z (P w) = p.coeff 1 ∧
      ∀ t : k, let d : CoordRep k Q a := (arrowCoords a a k).symm w
               p.eval t = schofieldDet τ (A + t • d) (extensionTarget x y z)) :
    ∃ bZ : Basis (AIdx c a) k (ArrowMaps k Q D U), Set.range P =
      (Submodule.span k (Set.range (Matrix.signedMaximalMinor
        (targetConnectingMatrix A B h e bZ))) : Set (MvPolynomial (AIdx c a) k)) := by
  obtain ⟨bZ, _, hb⟩ :=
    range_schofield_extension_standard τ x y A B hx hy hid hd hs h e P hP
  exact ⟨bZ, hb⟩

end Quiver.RepSpace
