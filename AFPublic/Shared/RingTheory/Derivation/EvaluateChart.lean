/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Evaluation of an integral curve chart at a marked parameter -/

public section

namespace ParameterCurve

/-- If the parameter has a marked value in the constant field, all integral functions on its
affine chart are defined at that mark and have values in the constant field. -/
theorem evaluate_chart {K F E : Type} [Field K] [IsAlgClosed K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (T : IntermediateField K E) (t : T) (P : Subring E) [IsDedekindDomain P] [IsFractionRing P E]
    (ρ : P →+* F) (hf : ∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x)
    (x : K) (h : ∃ y : P, (y : E) = (t : E) ∧ ρ y = algebraMap K F x) :
    let U := ((integralClosure (Algebra.adjoin K {t}) T).restrictScalars K).map T.val
    ∀ a ∈ U, ∃ y : P, (y : E) = a ∧ ∃ c : K, ρ y = algebraMap K F c := by
  let B : Subalgebra K E :=
    { toSubsemiring := P.toSubsemiring
      algebraMap_mem' := fun c ↦ by
        obtain ⟨y, hy, _⟩ := hf (algebraMap K F c)
        change algebraMap K E c ∈ P
        rw [IsScalarTower.algebraMap_apply K F E, ← hy]
        exact y.property }
  let r : B →ₐ[K] F :=
    { toRingHom := ρ
      commutes' := fun c ↦ by
        obtain ⟨y, hy, hρ⟩ := hf (algebraMap K F c)
        have he : (algebraMap K B c : P) = y := Subtype.ext
          ((IsScalarTower.algebraMap_apply K F E c).trans hy.symm)
        change ρ (algebraMap K B c) = _
        rw [he, hρ] }
  let C := (Algebra.ofId K F).range
  let Q : Subalgebra K B := C.comap r
  let A := Algebra.adjoin K ({t} : Set T)
  have ht : (t : E) ∈ Q.map B.val := by
    obtain ⟨y, hy, hρ⟩ := h
    exact ⟨y, ⟨x, hρ.symm⟩, hy⟩
  have hA : A ≤ (Q.map B.val).comap T.val :=
    Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ht)
  have hAQ (a : A) : T.val a.val ∈ Q.map B.val := hA a.property
  let g : A →ₐ[K] B := (T.val.comp A.val).codRestrict B fun a ↦ by
    obtain ⟨b, _, hb⟩ := Subalgebra.mem_map.mp (hAQ a)
    change T.val a.val ∈ B
    rw [← hb]
    exact b.property
  have hg (a : A) : g a ∈ Q := by
    obtain ⟨b, hb, he⟩ := Subalgebra.mem_map.mp (hAQ a)
    have hgb : g a = b := Subtype.ext he.symm
    rwa [hgb]
  let gQ := g.codRestrict Q hg
  have hgQ : (algebraMap Q E).comp gQ.toRingHom = T.val.toRingHom.comp (algebraMap A T) :=
    RingHom.ext fun _ ↦ rfl
  let e := AlgEquiv.ofInjective (Algebra.ofId K F) (algebraMap K F).injective
  let rQ : Q →ₐ[K] C := (r.comp Q.val).codRestrict C (fun q ↦ q.property)
  let ψ := e.symm.toAlgHom.comp rQ
  have hψ : (algebraMap K F).comp ψ.toRingHom = ρ.comp (algebraMap Q P) := by
    ext q
    exact congrArg Subtype.val (e.apply_symm_apply (rQ q))
  dsimp only
  intro a ha
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp ha
  have hQ : IsIntegral Q (T.val z) := IsIntegral.map_of_comp_eq gQ.toRingHom T.val.toRingHom hgQ hz
  have hP : IsIntegral P (T.val z) := hQ.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hP
  refine ⟨y, hy, ?_⟩
  have hyQ : IsIntegral Q y :=
    (isIntegral_algebraMap_iff (R := Q) (A := P) (B := E)).mp (by rw [hy]; exact hQ)
  have hyK : IsIntegral K (ρ y) := IsIntegral.map_of_comp_eq ψ.toRingHom ρ hψ hyQ
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)
  have hm : ρ y ∈ (⊥ : IntermediateField K F) := by
    rw [← hbot]
    exact mem_algebraicClosure_iff'.mpr hyK
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
  exact ⟨c, hc.symm⟩

end ParameterCurve
