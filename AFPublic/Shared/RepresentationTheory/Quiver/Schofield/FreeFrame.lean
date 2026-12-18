/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
import Mathlib.Algebra.MvPolynomial.Rename
import AFPublic.Shared.RingTheory.Derivation.RationalExtension

/-!
# A frame with freely prescribed derivatives

We put the graph entries and the entries of the vertex frames in disjoint sets of variables
of a rational function field. Specialization to the identity proves that each vertex frame
is invertible. Derivations can then prescribe graph velocities and left frame velocities
independently over any derivation of the coefficient field.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {k Ω Q : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- A purely transcendental extension carries independent graph coordinates and invertible
vertex frames with arbitrarily prescribed infinitesimal variations. -/
theorem exists_free_graph_frame (a c : Q → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : Ω →ₐ[k] L) (g : VIdx a c → L)
      (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) L),
      Function.Injective (eval₂Hom φ.toRingHom g) ∧
        ∀ (D : Derivation k Ω Ω) (w : VIdx a c → L)
          (H : ∀ i, Matrix (Fin (a i)) (Fin (a i)) L),
          ∃ E : Derivation k L L, (∀ z, E (φ z) = φ (D z)) ∧ (∀ i, E (g i) = w i) ∧
            (∀ i, (U i).val.map E = H i * (U i).val) := by
  classical
  let P := MvPolynomial (VIdx a c ⊕ VIdx a a) Ω
  let L := FractionRing P
  let ι := algebraMap P L
  let φ : Ω →ₐ[k] L := IsScalarTower.toAlgHom k Ω L
  have hφ (z : Ω) : φ z = ι (C z) := by
    change algebraMap Ω L z = _
    rw [IsScalarTower.algebraMap_apply Ω P L, MvPolynomial.algebraMap_eq]
  let g (j : VIdx a c) : L := ι (X (Sum.inl j))
  let M (i : Q) : Matrix (Fin (a i)) (Fin (a i)) P :=
    fun r s ↦ X (Sum.inr ⟨i, r, s⟩)
  let e : VIdx a c ⊕ VIdx a a → Ω :=
    Sum.elim (fun _ ↦ 0) (fun j ↦ if j.2.1 = j.2.2 then 1 else 0)
  have he (i : Q) : (M i).map (eval e) = 1 := by
    ext r s
    change eval e (X (Sum.inr ⟨i, r, s⟩)) = (1 : Matrix (Fin (a i)) (Fin (a i)) Ω) r s
    simp [e, Matrix.one_apply]
  have hdet (i : Q) : (M i).det ≠ 0 := by
    intro hz
    have hh := congrArg (eval e) hz
    rw [RingHom.map_det, map_zero] at hh
    change ((M i).map (eval e)).det = 0 at hh
    rw [he, Matrix.det_one] at hh
    exact one_ne_zero hh
  have hdet' (i : Q) : ((M i).map ι).det ≠ 0 := by
    intro hz
    apply hdet i
    apply IsFractionRing.injective P L
    rwa [map_zero, RingHom.map_det]
  let U (i : Q) := Matrix.GeneralLinearGroup.mkOfDetNeZero ((M i).map ι) (hdet' i)
  have hU (i : Q) (r s : Fin (a i)) : (U i).val r s = ι (X (Sum.inr ⟨i, r, s⟩)) := rfl
  have hg : eval₂Hom φ.toRingHom g =
      ι.comp (rename Sum.inl : MvPolynomial (VIdx a c) Ω →ₐ[Ω] P).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [eval₂Hom_C, RingHom.comp_apply]
      change φ z = ι (rename Sum.inl (C z))
      rw [rename_C]
      exact hφ z
    · intro i
      rw [eval₂Hom_X', RingHom.comp_apply]
      change g i = ι (rename Sum.inl (X i))
      rw [rename_X]
  refine ⟨L, inferInstance, inferInstance, φ, g, U, ?_, ?_⟩
  · rw [hg]
    exact (IsFractionRing.injective P L).comp (rename_injective _ Sum.inl_injective)
  · intro D w H
    let v (j : VIdx a a) : L := (H j.1 * (U j.1).val) j.2.1 j.2.2
    obtain ⟨E, hcoef, hvar⟩ := Derivation.exists_rational_extension D (Sum.elim w v)
    refine ⟨E, ?_, ?_, ?_⟩
    · intro z
      simpa only [hφ] using hcoef z
    · intro i
      exact hvar (Sum.inl i)
    · intro i
      ext r s
      change E ((U i).val r s) = _
      rw [hU]
      exact hvar (Sum.inr ⟨i, r, s⟩)

end Quiver.RepSpace
