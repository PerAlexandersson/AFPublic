/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetConnectingCoordinates
public import AFPublic.Shared.LinearAlgebra.Matrix.ConnectingBasis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # Determinant of the deformed triangular Hom differential -/

public section

noncomputable section

namespace Quiver.RepSpace

open Module Polynomial

variable {k Q ι : Type} [Field k] [Quiver.{0} Q]
variable {U C : Q → Type}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
variable [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]

private theorem exists_scalar_equiv {V : Type} [AddCommGroup V] [Module k V]
    (x : V) (hne : x ≠ 0) (hd : finrank k V = 1) :
    ∃ e : k ≃ₗ[k] V, e 1 = x := by
  let f := LinearMap.toSpanSingleton k V x
  have hb : Function.Bijective f := by
    constructor
    · intro a b hab
      exact smul_left_injective k hne hab
    · exact (finrank_eq_one_iff_of_ne_zero' x hne).mp hd
  exact ⟨LinearEquiv.ofBijective f hb, show (1 : k) • x = x from one_smul k x⟩

private theorem differentialSource_apply {V W : Type}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (d : V →ₗ[k] W) (x : LinearMap.ker d) (r : LinearMap.range d) :
    d (d.differentialSourceCoordinates (x, r)) = r.val := by
  change d (x.val + d.differentialRangeSection r) = r.val
  rw [map_add, show d x.val = 0 from x.property, zero_add]
  exact congrArg Subtype.val (d.differentialRangeSection_spec r)

private theorem differentialSource_zero {V W : Type}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (d : V →ₗ[k] W) (x : LinearMap.ker d) :
    d.differentialSourceCoordinates (x, 0) = x.val := by
  change x.val + d.differentialRangeSection 0 = x.val
  rw [map_zero, add_zero]

private def shuffle (H R S : Type) [AddCommGroup H] [Module k H]
    [AddCommGroup R] [Module k R] [AddCommGroup S] [Module k S] :
    (((H × k) × R) × S) ≃ₗ[k] ((k × R) × H × S) where
  toFun x := ((x.1.1.2, x.1.2), x.1.1.1, x.2)
  invFun x := (((x.2.1, x.1.1), x.1.2), x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι] [DecidableEq ι] [Infinite k] {n : ℕ}
variable [Finite Q]
variable [∀ i, FiniteDimensional k (U i)] [∀ i, FiniteDimensional k (C i)]

local notation "V" => VertexMaps k Q U U × VertexMaps k Q U C
local notation "W" => ArrowMaps k Q U U × ArrowMaps k Q U C

/-- For every extension and source variation the coefficient of the
determinant line is the signed maximal-minor expansion in the self-Ext
class of the deformed inclusion. The scalar is uniform in both parameters. -/
theorem exists_unit_target_connecting (A : RepSpace k Q U) (B : RepSpace k Q C)
    (idA : homSpace A A) (hid : idA ≠ 0) (hd : finrank k (homSpace A A) = 1)
    (hs : Function.Surjective (homDifferential A B))
    (b : Basis ι k V) (c : Basis ι k W)
    (h : Basis (Fin n) k (homSpace A B)) (e : Basis (Fin (n + 1)) k (extSpace A A)) :
    ∃ u : kˣ, ∀ (ξ : ArrowMaps k Q C U) (δ : ArrowMaps k Q U U)
      (f g : V →ₗ[k] W) (p : k[X]),
      (∀ t : k, p.eval t = (LinearMap.toMatrix b c (f + t • g)).det) →
      (∀ x, f x = (homDifferential A A x.1 + targetExtensionDifferential ξ x.2,
        homDifferential A B x.2)) →
      g (idA.val, 0) = (δ, 0) →
      p.coeff 1 = u.val * ∑ i, e.repr ((LinearMap.range (homDifferential A A)).mkQ δ) i *
        Matrix.signedMaximalMinor (LinearMap.toMatrix h e (targetConnectingLinear A B ξ)) i := by
  obtain ⟨l, hl⟩ := exists_scalar_equiv idA hid hd
  let d := homDifferential A A
  let q := homDifferential A B
  let j : LinearMap.range q ≃ₗ[k] ArrowMaps k Q U C :=
    LinearEquiv.ofBijective (LinearMap.range q).subtype
      ⟨Subtype.val_injective, fun y => ⟨⟨y, hs y⟩, rfl⟩⟩
  let α := (shuffle (k := k) (homSpace A B) (LinearMap.range d) (LinearMap.range q)).trans
    (((l.prodCongr (LinearEquiv.refl k _)).trans d.differentialSourceCoordinates).prodCongr
      q.differentialSourceCoordinates)
  let β := (selfExtCoordinates A).prodCongr j
  obtain ⟨u, hu⟩ := LinearMap.exists_unit_coeff_one_split
    (b.map α.symm) (c.map β.symm) h e
  refine ⟨u, ?_⟩
  intro ξ δ f g p hp hf hg
  have hα (x : homSpace A B) (t : k) (r : LinearMap.range d) (s : LinearMap.range q) :
      α (((x, t), r), s) =
        (d.differentialSourceCoordinates (l t, r), q.differentialSourceCoordinates (x, s)) :=
    rfl
  have h₀ : α (((0, 1), 0), 0) = (idA.val, 0) := by
    erw [hα, hl, differentialSource_zero, differentialSource_zero]
    rfl
  have hh (x : homSpace A B) : α (((x, 0), 0), 0) = (0, x.val) := by
    erw [hα, map_zero, differentialSource_zero, differentialSource_zero]
    rfl
  have hβ (x : W) : β.symm x = ((selfExtCoordinates A).symm x.1, j.symm x.2) := rfl
  refine hu (β.symm.toLinearMap.comp (f.comp α.toLinearMap))
    (β.symm.toLinearMap.comp (g.comp α.toLinearMap)) p (targetConnectingLinear A B ξ)
    ((LinearMap.range d).mkQ δ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    rw [LinearMap.toMatrix_conjugate_line, hp]
  all_goals simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  · rw [h₀, hf, show homDifferential A A idA.val = 0 from idA.property,
      map_zero, map_zero, add_zero]
    exact map_zero _
  · intro x
    rw [hh, hf, map_zero, zero_add, hβ]
    exact targetConnecting_eq_residual A B ξ x
  · intro x
    rw [hh, hf, hβ]
    exact (congrArg j.symm (show q x.val = 0 from x.property)).trans (map_zero _)
  · intro r
    change β.symm (f (α (((0, 0), r), 0))) = _
    erw [hα, map_zero, differentialSource_zero, hf]
    change β.symm (d (d.differentialSourceCoordinates (0, r)) +
      targetExtensionDifferential ξ 0, q 0) = _
    rw [differentialSource_apply, map_zero, add_zero, map_zero]
    apply β.symm_apply_eq.mpr
    change (r.val, 0) = (selfExtCoordinates A (0, r), j 0)
    rw [map_zero]
    change (r.val, (0 : ArrowMaps k Q U C)) = (r.val + selfExtSection A 0, 0)
    rw [map_zero, add_zero]
  · intro s
    change (β.symm (f (α (((0, 0), 0), s)))).2 = s
    rw [hα, hf, hβ]
    change j.symm (q (q.differentialSourceCoordinates (0, s))) = s
    rw [differentialSource_apply]
    exact j.symm_apply_apply s
  · rw [h₀, hg, hβ]
    rfl
  · rw [h₀, hg, hβ]
    exact map_zero _

variable {Z T : Type} [Fintype Z]

omit [Infinite k] [Fintype Z] in
private theorem eval_signedMinor (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial Z k))
    (z : Z → k) (i : Fin (n + 1)) :
    MvPolynomial.eval z (Matrix.signedMaximalMinor M i) =
      Matrix.signedMaximalMinor (M.map (MvPolynomial.eval z)) i := by
  rw [Matrix.signedMaximalMinor, Matrix.signedMaximalMinor, map_mul, map_pow, map_neg,
    map_one, RingHom.map_det]
  rfl

/-- If the evaluated lines are the triangular differentials in fixed bases
and the inclusion derivatives cover the self-arrow space, their first
coefficients fill precisely the span of the universal connecting minors. -/
theorem range_target_connecting (A : RepSpace k Q U) (B : RepSpace k Q C)
    (idA : homSpace A A) (hid : idA ≠ 0) (hd : finrank k (homSpace A A) = 1)
    (hs : Function.Surjective (homDifferential A B))
    (b : Basis ι k V) (c : Basis ι k W)
    (h : Basis (Fin n) k (homSpace A B)) (e : Basis (Fin (n + 1)) k (extSpace A A))
    (bZ : Basis Z k (ArrowMaps k Q C U)) (δ : T → ArrowMaps k Q U U)
    (hδ : Function.Surjective δ) (P : T → MvPolynomial Z k)
    (hline : ∀ (w : T) (z : Z → k), ∃ (f g : V →ₗ[k] W) (p : k[X]),
      MvPolynomial.eval z (P w) = p.coeff 1 ∧
      (∀ t : k, p.eval t = (LinearMap.toMatrix b c (f + t • g)).det) ∧
      (∀ x, f x = (homDifferential A A x.1 +
        targetExtensionDifferential (∑ i, z i • bZ i) x.2, homDifferential A B x.2)) ∧
      g (idA.val, 0) = (δ w, 0)) :
    Set.range P = (Submodule.span k (Set.range
      (Matrix.signedMaximalMinor (targetConnectingMatrix A B h e bZ))) :
        Set (MvPolynomial Z k)) := by
  classical
  obtain ⟨u, hu⟩ := exists_unit_target_connecting A B idA hid hd hs b c h e
  let M := targetConnectingMatrix A B h e bZ
  let q := (LinearMap.range (homDifferential A A)).mkQ
  let v : T → Fin (n + 1) → k := fun w => u.val • e.equivFun (q (δ w))
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨a, ha⟩ := e.equivFun.surjective (u.val⁻¹ • x)
    obtain ⟨y, hy⟩ := (LinearMap.range (homDifferential A A)).mkQ_surjective a
    obtain ⟨w, hw⟩ := hδ y
    refine ⟨w, ?_⟩
    dsimp only [v, q]
    rw [hw, hy, ha, smul_inv_smul₀ u.ne_zero]
  let L := Fintype.linearCombination k (Matrix.signedMaximalMinor M)
  have he : P = L ∘ v := by
    funext w
    refine MvPolynomial.funext fun z ↦ ?_
    obtain ⟨f, g, p, hp, ht, hf, hg⟩ := hline w z
    simp only [Function.comp_apply, L, Fintype.linearCombination_apply, map_sum]
    rw [hp, hu _ _ f g p ht hf hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_signedMinor]
    have hm : M.map (MvPolynomial.eval z) =
        LinearMap.toMatrix h e (targetConnectingLinear A B (∑ i, z i • bZ i)) := by
      unfold M
      rw [eval_targetConnectingMatrix]
      ext i j
      rw [LinearMap.toMatrix_apply]
    rw [hm, ← mul_assoc]
    rfl
  rw [he, Set.range_comp, hv.range_eq, Set.image_univ]
  exact congrArg SetLike.coe (Fintype.range_linearCombination k (Matrix.signedMaximalMinor M))

end Quiver.RepSpace
