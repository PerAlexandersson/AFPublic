/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.AffineModel
public import AFPublic.Shared.RingTheory.Branch.LocalRegularity
import AFPublic.Shared.RingTheory.Branch.DivisorHeight
import AFPublic.Shared.RingTheory.Branch.LocalModel
import AFPublic.Shared.RingTheory.Branch.LocalNormalization
import AFPublic.Shared.RingTheory.Branch.ColumnGenerator

/-! # The branches tested by the logarithmic classes -/

public section

namespace MvPolynomial

/-- Each branch of the normalized local hypersurface gives a prime of height
at most one on the affine normalization. The same entry generates the column
there and on the branch, and the prime has a smooth principal neighborhood. -/
theorem normalized_branch {σ K F I : Type} [Finite σ] [Field K] [CharZero K]
    [Field F] [Algebra K F] [Fintype I] (f : MvPolynomial σ K) (hf : f ≠ 0)
    (φ : MvPolynomial σ K →+* F) (hC : ∀ a, φ (C a) = algebraMap K F a)
    (hker : ∀ a, φ a = 0 ↔ f ∣ a) (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] (hp : P.height ≤ 2) (hfp : f ∈ P)
    (S : Subring F) (hS : ∀ x, x ∈ S ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y)
    (w : I → F) (c : F) (hw : ∀ i, IsIntegral S (c * w i))
    (hr : ∃ r : I → F, (∀ i, IsIntegral S (r i)) ∧ ∑ i, r i * (c * w i) = 1) :
    let R := Algebra.adjoin K (Set.range fun i ↦ φ (X i))
    let A := (integralClosure R F).restrictScalars K
    let D := (integralClosure S F).toSubring
    ∀ (m : Ideal D) [m.IsMaximal], ∃ (g : A →+* D) (l : I),
      (∀ a, (g a : F) = a) ∧ (∀ z : D, ∃ d : A, IsUnit (g d) ∧ (d : F) * z ∈ A) ∧
      (m.comap g).height ≤ 1 ∧
      ValuationRing (Localization.AtPrime (m.comap g)) ∧
      (∃ t : A, t ∉ m.comap g ∧ Algebra.Smooth K (Localization.Away t)) ∧
      w l ≠ 0 ∧ (∃ z : D, (z : F) = c * w l ∧ z ∉ m) ∧
      ∀ i, ∃ a : A, a ∉ m.comap g ∧ (a : F) * (w i / w l) ∈ A := by
  intro R A D m hm
  obtain ⟨ft, fr, π, hs, he⟩ := φ.affine_model hC hφ
  have hk : RingHom.ker π ≤ P := by
    intro x hx
    apply Ideal.mem_of_dvd P _ hfp
    rw [← hker, ← he, RingHom.mem_ker.mp hx, Subalgebra.coe_zero]
  have hS' (x : F) : x ∈ S ↔ ∃ u ∉ P, ∃ y, (π u : F) * x = (π y : F) := by
    simp only [he, hS]
  obtain ⟨q, hq, _, hπ, hsc, loc⟩ := π.affine_localization hs P hk S hS'
  obtain ⟨g, hg, hc⟩ := R.local_normalization S q
  obtain ⟨l, hl⟩ := A.column_generator D g hg hc m w c hw hr
  let q' : Ideal (integralClosure R F) := m.comap g
  let : q'.IsPrime := Ideal.comap_isPrime g m
  have hle : (q'.under R).comap π ≤ P := by
    rw [← hπ]
    apply Ideal.comap_mono
    intro a ha
    by_contra hn
    have hu := IsLocalization.map_units S (⟨a, hn⟩ : q.primeCompl)
    have hu' := hu.map (algebraMap S (integralClosure S F))
    have heq : g (algebraMap R (integralClosure R F) a) =
        algebraMap S (integralClosure S F) (algebraMap R S a) := by
      apply Subtype.ext
      exact (hg _).trans (IsScalarTower.algebraMap_apply R S F a)
    apply hm.ne_top
    exact m.eq_top_of_isUnit_mem (show g (algebraMap R (integralClosure R F) a) ∈ m from ha)
      (heq.symm ▸ hu')
  have hz : π f = 0 := Subtype.ext ((he f).trans ((hker f).mpr dvd_rfl))
  have hh : (m.comap g).height ≤ 1 := π.branch_height hs hf hz q' ((Ideal.height_mono hle).trans hp)
  obtain ⟨_, _, _⟩ := R.normalized_affine
  exact ⟨g, l, hg, hc, hh, (Ideal.smooth_of_height_le_one (K := K) _ hh).2,
    Ideal.exists_smooth_away_of_height_le_one _ hh, hl⟩

end MvPolynomial
