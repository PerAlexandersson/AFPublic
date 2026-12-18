/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.LinearDisjoint
public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
import Mathlib.RingTheory.TensorProduct.Maps
import AFPublic.Shared.RingTheory.Derivation.ChartBound
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-! # Extending derivations while fixing new constants -/

public section

namespace Derivation

open scoped TensorProduct

/-- Relative derivations extend to a linearly disjoint compositum by fixing
the other field. These extensions preserve brackets. -/
theorem exists_constant_extension {k F E : Type} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    (T : IntermediateField k E) (hd : T.LinearDisjoint F)
    (ht : IntermediateField.adjoin F (T : Set E) = ⊤) :
    ∃ D : Derivation ℤ F F → Derivation ℤ E E,
      (∀ X ∈ relative k F, ∀ a, D X (algebraMap F E a) = algebraMap F E (X a)) ∧
      (∀ X ∈ relative k F, ∀ w ∈ T, D X w = 0) ∧
      ∀ X ∈ relative k F, ∀ Y ∈ relative k F, D ⁅X, Y⁆ = ⁅D X, D Y⁆ := by
  classical
  let P := T ⊗[k] F
  let g := IsScalarTower.toAlgHom k F E
  let μ : P →ₐ[k] E := Algebra.TensorProduct.lift T.val g fun _ _ ↦ Commute.all _ _
  have hμ (t : T) (a : F) : μ (t ⊗ₜ[k] a) = (t : E) * algebraMap F E a := rfl
  have hμinj : Function.Injective μ := by
    let e : P ≃ₐ[k] T ⊗[k] g.range :=
      Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[k] T) (AlgEquiv.ofInjectiveField g)
    have hcomp : μ = (T.toSubalgebra.mulMap g.range).comp e.toAlgHom := by
      refine Algebra.TensorProduct.ext' fun t a ↦ ?_
      simp only [hμ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
      rfl
    rw [hcomp]
    exact (show T.toSubalgebra.LinearDisjoint g.range from hd).injective.comp e.injective
  let : Algebra P E := μ.toRingHom.toAlgebra
  let : IsScalarTower k P E := IsScalarTower.of_algHom μ
  let : FaithfulSMul P E := (faithfulSMul_iff_algebraMap_injective _ _).mpr hμinj
  let : IsDomain P := hd.isDomain
  let S : Subalgebra F E :=
    { μ.range.toSubring with
      algebraMap_mem' := fun a ↦ ⟨(1 : T) ⊗ₜ[k] a, by
        change μ ((1 : T) ⊗ₜ[k] a) = algebraMap F E a
        rw [hμ]
        simp⟩ }
  have hS : Algebra.adjoin F (T : Set E) ≤ S := by
    refine Algebra.adjoin_le fun t ht ↦ ?_
    refine ⟨(⟨t, ht⟩ : T) ⊗ₜ[k] (1 : F), ?_⟩
    change μ ((⟨t, ht⟩ : T) ⊗ₜ[k] (1 : F)) = t
    rw [hμ]
    simp
  let : IsFractionRing P E := IsFractionRing.of_field P E fun z ↦ by
    have hz : z ∈ IntermediateField.adjoin F (T : Set E) := by
      rw [ht]
      exact IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    obtain ⟨p, hp⟩ := hS ha
    obtain ⟨q, hq⟩ := hS hb
    refine ⟨p, q, ?_⟩
    change z = μ.toRingHom p / μ.toRingHom q
    rwa [hp, hq]
  have hext (X : Derivation ℤ F F) (hx : X ∈ relative k F) :
      ∃ Z : Derivation ℤ E E,
        (∀ a, Z (algebraMap F E a) = algebraMap F E (X a)) ∧
          (∀ w ∈ T, Z w = 0) := by
    let Xk : Derivation k F F :=
      { toLinearMap :=
          { toFun := X
            map_add' := X.map_add
            map_smul' := fun a z ↦ by
              change X (a • z) = a • X z
              rw [Algebra.smul_def a z, leibniz, (mem_relative X).mp hx a, smul_zero, add_zero,
                smul_eq_mul, Algebra.smul_def a (X z)] }
        map_one_eq_zero' := X.map_one_eq_zero
        leibniz' := X.leibniz }
    let X' : Derivation k F E := (Algebra.linearMap F E).compDer Xk
    let ψ : F →ₐ[k] TrivSqZeroExt E E :=
      (TauCeti.derivationToTrivSqZeroExtEquivLift k F E X').val
    let η : T →ₐ[k] TrivSqZeroExt E E := (TrivSqZeroExt.inlAlgHom k E E).comp T.val
    let θ : P →ₐ[k] TrivSqZeroExt E E :=
      Algebra.TensorProduct.lift η ψ fun _ _ ↦ Commute.all _ _
    have hθT (t : T) : θ (t ⊗ₜ[k] (1 : F)) = TrivSqZeroExt.inl (t : E) := by
      rw [show θ (t ⊗ₜ[k] (1 : F)) = η t * ψ 1 from rfl, map_one, mul_one]
      rfl
    have hθF (a : F) : θ ((1 : T) ⊗ₜ[k] a) = ψ a := by
      rw [show θ ((1 : T) ⊗ₜ[k] a) = η 1 * ψ a from rfl, map_one, one_mul]
    have hfst : (TrivSqZeroExt.fstHom k E E).comp θ = IsScalarTower.toAlgHom k P E := by
      apply Algebra.TensorProduct.ext
      · refine AlgHom.ext fun t ↦ ?_
        change (θ (t ⊗ₜ[k] (1 : F))).fst = μ (t ⊗ₜ[k] (1 : F))
        rw [hθT, TrivSqZeroExt.fst_inl, hμ, map_one, mul_one]
      · refine AlgHom.ext fun a ↦ ?_
        change (θ ((1 : T) ⊗ₜ[k] a)).fst = μ ((1 : T) ⊗ₜ[k] a)
        rw [hθF, TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst, hμ]
        simp
    let U : Derivation k P E :=
      (TauCeti.derivationToTrivSqZeroExtEquivLift k P E).symm ⟨θ, hfst⟩
    let Z : Derivation k E E := U.extendOfIsLocalization (nonZeroDivisors P)
    have hZ (q : P) : Z (μ q) = (θ q).snd :=
      (extendOfIsLocalization_algebraMap (T := E) (nonZeroDivisors P) U q).trans
        (TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply ⟨θ, hfst⟩ q)
    refine ⟨Z.restrictScalars ℤ, fun a ↦ ?_, fun w hw ↦ ?_⟩
    · have ha : μ ((1 : T) ⊗ₜ[k] a) = algebraMap F E a := by rw [hμ]; simp
      change Z (algebraMap F E a) = _
      rw [← ha, hZ, hθF]
      exact TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd X' a
    · let t : T := ⟨w, hw⟩
      have hw' : μ (t ⊗ₜ[k] (1 : F)) = w := by rw [hμ]; simp [t]
      change Z w = 0
      rw [← hw', hZ, hθT, TrivSqZeroExt.snd_inl]
  let D (X : Derivation ℤ F F) :=
    if h : X ∈ relative k F then Classical.choose (hext X h) else 0
  have hD (X : Derivation ℤ F F) (hX : X ∈ relative k F) :
      (∀ a, D X (algebraMap F E a) = algebraMap F E (X a)) ∧
        ∀ w ∈ T, D X w = 0 := by
    simpa only [D, dite_eq_left hX] using Classical.choose_spec (hext X hX)
  refine ⟨D, fun X hX ↦ (hD X hX).1, fun X hX ↦ (hD X hX).2, ?_⟩
  have huniq {X Y : Derivation ℤ E E}
      (hF : ∀ a, X (algebraMap F E a) = Y (algebraMap F E a))
      (hT : ∀ w ∈ T, X w = Y w) : X = Y := by
    ext z
    apply sub_eq_zero.mp
    change (X - Y) z = 0
    refine apply_eq_zero_of_mem_adjoin (x := fun t : T ↦ (t : E))
      ((mem_relative (X - Y)).mpr fun a ↦ sub_eq_zero.mpr (hF a))
      (fun t ↦ sub_eq_zero.mpr (hT t t.property)) ?_
    have hr : Set.range (fun t : T ↦ (t : E)) = (T : Set E) := by
      ext w
      exact ⟨fun ⟨t, he⟩ ↦ he ▸ t.property, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
    rw [hr, ht]
    exact IntermediateField.mem_top
  intro X hX Y hY
  have hXY : ⁅X, Y⁆ ∈ relative k F := vertical_bracket ⊥ X hX Y hY
  apply huniq
  · intro a
    rw [(hD _ hXY).1]
    simp only [commutator_apply, (hD X hX).1, (hD Y hY).1, _root_.map_sub]
  · intro w hw
    rw [(hD _ hXY).2 w hw, commutator_apply, (hD X hX).2 w hw, (hD Y hY).2 w hw,
      map_zero, map_zero, sub_zero]

end Derivation
