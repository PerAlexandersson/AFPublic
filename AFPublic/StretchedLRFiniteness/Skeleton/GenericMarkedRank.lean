/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorPoint
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChartCover
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # The prescribed marked rank at the generic point -/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial AlgebraicGeometry Quiver.RepSpace

/-- The generic pair on the closure of a nonzero rank stratum admits a morphism
of the prescribed vertex ranks over a field extension. -/
theorem exists_generic_marked_rank {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ}
    (hb : b ≠ 0) {f : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ}
    (hf : Irreducible f) (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x f = 0}) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K)
      (z : RepVar (a + b) ⊕ RepVar (b + c) → K) (v : VIdx (a + b) (b + c) → K),
      (∀ g, aeval z g = 0 ↔ f ∣ g) ∧ v ≠ 0 ∧
      (evalMatrix (homDifferentialPoly (a + b) (b + c) K) z).mulVec v = 0 ∧
      ∀ i, (Matrix.of fun r s ↦ v ⟨i, r, s⟩).rank = b i := by
  classical
  let R := MvPolynomial (MarkedVar a b c) ℂ
  let K := FractionRing R
  let y : MarkedVar a b c → K := algebraMap R K ∘ X
  have hy : AlgebraicIndependent ℂ y :=
    (algebraicIndependent_X _ ℂ).map' (f := IsScalarTower.toAlgHom ℂ R K)
      (IsFractionRing.injective R K)
  let p := markedPtEquiv y
  let p₀ : MarkedPt a b c ℂ := ⟨0, 0, fun _ ↦ 1, 0, 0, 0, 0, 0⟩
  have hm (i : Q.Vertex) : (p.M i).det ≠ 0 := by
    let q := (markedPtEquiv (X : MarkedVar a b c → R)).M i
    let y₀ := markedPtEquiv.symm p₀
    have he := (markedPtEquiv_map_eval y₀).trans (markedPtEquiv.apply_symm_apply p₀)
    have he' : (q.map (eval y₀)).det = 1 :=
      (congrArg (fun p : MarkedPt a b c ℂ ↦ (p.M i).det) he).trans Matrix.det_one
    have hq : q.det ≠ 0 := by
      intro hq
      change ((eval y₀).mapMatrix q).det = 1 at he'
      rw [← RingHom.map_det, hq, map_zero] at he'
      exact zero_ne_one he'
    change ((algebraMap R K).mapMatrix q).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hq
  let z := markedMap y
  let v := vertexCoords (a + b) (b + c) K p.vertexHom
  have hrank : vertexRank p.toHom = b :=
    (show IsStdMarked p.toHom.val from p.isStdMarked hm).vertexRank
  have hr (i : Q.Vertex) : (Matrix.of fun r s ↦ v ⟨i, r, s⟩).rank = b i := by
    change (LinearMap.toMatrix' (p.vertexHom i)).rank = b i
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    exact congrFun hrank i
  have hv : v ≠ 0 := by
    intro h
    apply hb
    funext i
    rw [← hr i, h]
    exact Matrix.rank_zero
  have hpair : (pairCoordsEquiv (a + b) (b + c) K).symm z = (p.srcRep, p.tgtRep) := by
    apply (pairCoordsEquiv (a + b) (b + c) K).injective
    rw [LinearEquiv.apply_symm_apply, pairCoordsEquiv_apply, MarkedPt.coords_srcRep_tgtRep]
    simp only [p, z, Equiv.symm_apply_apply]
  refine ⟨K, inferInstance, inferInstance, z, v, marked_aeval_eq_zero_iff hf hcl hy, hv, ?_, hr⟩
  apply (kernelPoint_iff z v).mpr
  simpa only [hpair, v, LinearEquiv.symm_apply_apply] using p.vertexHom_mem

end StretchedLRFiniteness.Skeleton
