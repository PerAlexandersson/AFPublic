/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ScalarHom
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnecting
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ConnectingDerivative
import Mathlib.Tactic

/-!
# Target connecting maps after scalar extension

We keep the chosen coordinates of Hom and self Ext when passing to the
function field of a component of the locus where the connecting map loses rank.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open Module MvPolynomial

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a c : Q → ℕ}
  (L : Type) [Field L] [Algebra k L] (A : CoordRep k Q a) (B : CoordRep k Q c)

local notation "U" => fun i => Fin (a i) → k
local notation "W" => fun i => Fin (c i) → k

private def extendSelfArrow : ArrowMaps k Q U U →ₗ[k]
    ArrowMaps L Q (fun i => Fin (a i) → L) (fun i => Fin (a i) → L) where
  toFun := extendArrow L
  map_add' x y := by
    funext i j e
    apply LinearMap.toMatrix'.injective
    simp only [Pi.add_apply, map_add, toMatrix'_extendArrow]
    ext r s
    simp
  map_smul' t x := by
    funext i j e
    apply LinearMap.toMatrix'.injective
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [← IsScalarTower.algebraMap_smul L t (extendArrow L x i j e),
      toMatrix'_extendArrow, map_smul, toMatrix'_extendArrow, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, map_smul]
    ext r s
    simp

private theorem extendSelfArrow_range :
    LinearMap.range (homDifferential A A) ≤
      LinearMap.ker (((LinearMap.range (homDifferential (extendRep L A)
        (extendRep L A))).mkQ.restrictScalars k).comp (extendSelfArrow (a := a) L)) := by
  rintro _ ⟨f, rfl⟩
  let g := fun i ↦ Matrix.toLin' ((LinearMap.toMatrix' (f i)).map (algebraMap k L))
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨g, ?_⟩
  funext i j e
  apply LinearMap.toMatrix'.injective
  change _ = LinearMap.toMatrix' (extendArrow L (homDifferential A A f) i j e)
  simp only [homDifferential_apply, map_sub, LinearMap.toMatrix'_comp, toMatrix'_extendRep,
    toMatrix'_extendArrow, g, LinearMap.toMatrix'_toLin']
  ext r s
  simp [Matrix.mul_apply]

/-- Extend self-extension classes by mapping all coefficients. -/
def extendSelfExt : extSpace A A →ₗ[k] extSpace (extendRep L A) (extendRep L A) :=
  (LinearMap.range (homDifferential A A)).liftQ _ (extendSelfArrow_range L A)

theorem extendSelfExt_connecting (ξ : ArrowMaps k Q W U) (g : homSpace A B) :
    extendSelfExt L A (targetConnectingLinear A B ξ g) =
      targetConnectingLinear (extendRep L A) (extendRep L B)
        (extendArrow L ξ) (extendHom L g) := by
  rw [targetConnectingLinear_apply, targetConnectingLinear_apply]
  change (LinearMap.range _).mkQ (extendArrow L _) = _
  congr 1
  funext i j e
  apply LinearMap.toMatrix'.injective
  simp only [toMatrix'_extendArrow, LinearMap.toMatrix'_comp, toMatrix'_extendHom]
  ext r s
  simp [Matrix.mul_apply]

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] {n : ℕ}

private theorem finrank_self_le :
    finrank k (extSpace A A) ≤ finrank L (extSpace (extendRep L A) (extendRep L A)) := by
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite _
  have h :=
    (extendHom_linearIndependent L (Module.finBasis k (homSpace A A))).fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  have hk := finrank_homSpace_sub_finrank_extSpace A A
  have hL := finrank_homSpace_sub_finrank_extSpace (extendRep L A) (extendRep L A)
  simp only [finrank_pi, Fintype.card_fin] at hk hL
  lia

variable (bE : Basis (Fin (n + 1)) k (extSpace A A))

omit [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] in
private theorem extendSelfExt_eq_sum (v : extSpace A A) :
    extendSelfExt L A v =
      ∑ i, algebraMap k L (bE.repr v i) • extendSelfExt L A (bE i) := by
  conv_lhs => rw [← bE.sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, IsScalarTower.algebraMap_smul]

private theorem extendSelfExt_surjective :
    Function.Surjective (Fintype.linearCombination L (fun i ↦ extendSelfExt L A (bE i))) := by
  let T := Fintype.linearCombination L (fun i ↦ extendSelfExt L A (bE i))
  intro w
  let P := LinearMap.range (homDifferential (extendRep L A) (extendRep L A))
  obtain ⟨z, rfl⟩ := P.mkQ_surjective w
  change P.mkQ z ∈ LinearMap.range T
  let b := Module.finBasis k (ArrowMaps k Q U U)
  have htop : ⊤ ≤ (LinearMap.range T).comap P.mkQ := by
    rw [← extendArrow_span L b]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let v := (LinearMap.range (homDifferential A A)).mkQ (b i)
    exact ⟨_, (extendSelfExt_eq_sum L A bE v).symm⟩
  exact htop (Submodule.mem_top)

/-- Scalar extension preserves the self Ext dimension given by the chosen basis. -/
theorem finrank_extend_selfExt_eq (bE : Basis (Fin (n + 1)) k (extSpace A A)) :
    finrank L (extSpace (extendRep L A) (extendRep L A)) = n + 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_surjective (extendSelfExt_surjective L A bE)
  · have h := finrank_self_le L A
    rwa [Module.finrank_eq_card_basis bE, Fintype.card_fin] at h

/-- Coordinates in a self Ext basis remain independent over the larger field. -/
theorem extendSelfExt_injective :
    Function.Injective (Fintype.linearCombination L (fun i ↦ extendSelfExt L A (bE i))) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (extendSelfExt_surjective L A bE)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_extend_selfExt_eq L A bE]

variable (bH : Basis (Fin n) k (homSpace A B))
  {Z : Type} [Fintype Z]

omit [Fintype Z] [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] in
/-- The extended connecting slice gives the connecting class in the extended self Ext basis. -/
theorem connectingSlice_eq (bZ : Module.Basis Z k (ArrowMaps k Q W U)) (z : Z) (x : Fin n → L) :
    Fintype.linearCombination L (fun i ↦ extendSelfExt L A (bE i))
      ((connectingSlice A B bH bE bZ (algebraMap k L) z).mulVec x) =
    targetConnectingLinear (extendRep L A) (extendRep L B) (extendArrow (k := k) L (bZ z))
      (∑ j, x j • extendHom (k := k) L (bH j)) := by
  let M := connectingSlice A B bH bE bZ (algebraMap k L) z
  have he : M.mulVec x = ∑ j, x j • M.col j := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
  change Fintype.linearCombination L _ (M.mulVec x) = _
  rw [he, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, ← extendSelfExt_connecting, extendSelfExt_eq_sum L A bE]
  rfl

/-- A singular vector of the specialized matrix with a common tangent annihilator
yields an actual morphism to the quotient. It lifts, and all its connecting
classes lie in one proper hyperplane. -/
theorem exists_singular_connecting_hom (bZ : Module.Basis Z k (ArrowMaps k Q W U))
    (w : Z → L) (x : Fin n → L)
    (D : (Fin (n + 1) → L) →ₗ[L] L) (hx : x ≠ 0) (hD : D ≠ 0)
    (hker : (∑ z, w z • (connectingSlice A B bH bE bZ (algebraMap k L) z).mulVec x) = 0)
    (htan : ∀ z : Z, D ((connectingSlice A B bH bE bZ (algebraMap k L) z).mulVec x) = 0) :
    let A' := extendRep L A
    let B' := extendRep L B
    ∃ (g : homSpace A' B') (l : extSpace A' A' →ₗ[L] L),
      g ≠ 0 ∧ l ≠ 0 ∧
        targetConnectingLinear A' B' (∑ z, w z • extendArrow (k := k) L (bZ z)) g = 0 ∧
        ∀ ξ, l (targetConnectingLinear A' B' ξ g) = 0 := by
  let T := Fintype.linearCombination L (fun i ↦ extendSelfExt L A (bE i))
  obtain ⟨P, hP⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (extendSelfExt_injective L A bE))
  have hid (y) : P (T y) = y := LinearMap.congr_fun hP y
  let g := ∑ j, x j • extendHom (k := k) L (bH j)
  refine ⟨g, D.comp P, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hx
    apply (extendHom_linearIndependent L bH).fintypeLinearCombination_injective
    rwa [map_zero]
  · intro h
    apply hD
    refine LinearMap.ext fun y ↦ ?_
    have := LinearMap.congr_fun h (T y)
    rwa [LinearMap.comp_apply, hid, LinearMap.zero_apply] at this
  · have := congrArg T hker
    simp only [map_sum, map_smul, map_zero, T, connectingSlice_eq] at this
    rw [map_sum (targetConnectingLinear (extendRep L A) (extendRep L B)), LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, g, map_sum]
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  · let G := (targetConnectingLinear (extendRep L A) (extendRep L B)).flip g
    have h : ⊤ ≤ LinearMap.ker ((D.comp P).comp G) := by
      rw [← extendArrow_span L bZ]
      apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      change D (P (targetConnectingLinear _ _ (extendArrow (k := k) L (bZ z)) g)) = 0
      unfold g
      rw [← connectingSlice_eq L A B bE bH bZ z x]
      exact (congrArg D (hid _)).trans (htan z)
    exact fun ξ ↦ h Submodule.mem_top

/-- The extension basis used in the determinant presentation remains the standard
coordinate basis over any field extension. -/
theorem sum_extendArrow_basis [Fintype (AIdx c a)] (z : AIdx c a → L) :
    let b := (Pi.basisFun k (AIdx c a)).map (arrowCoords c a k).symm
    (∑ i, z i • extendArrow (k := k) L (b i)) = (arrowCoords c a L).symm z := by
  classical
  intro b
  apply (arrowCoords c a L).injective
  rw [map_sum, LinearEquiv.apply_symm_apply]
  have hb (i : AIdx c a) : arrowCoords c a L (extendArrow (k := k) L (b i)) =
      (Pi.basisFun L (AIdx c a)) i := by
    funext j
    have hj : arrowCoords c a L (extendArrow (k := k) L (b i)) j =
        algebraMap k L (arrowCoords c a k (b i) j) := by
      change LinearMap.toMatrix'
        (extendArrow (k := k) L (b i) j.1.1 j.1.2.1 j.1.2.2) j.2.1 j.2.2 = _
      rw [toMatrix'_extendArrow]
      rfl
    rw [hj]
    simp [b, Pi.basisFun_apply, Pi.single_apply, apply_ite]
  simp only [map_smul, hb]
  simpa only [Pi.basisFun_repr] using (Pi.basisFun L (AIdx c a)).sum_repr z

end Quiver.RepSpace
