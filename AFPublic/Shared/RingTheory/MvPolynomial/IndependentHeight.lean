/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic

/-!
# Height bound from independent coordinates

In the common-base argument in `local-extension-blocks-and-residues`,
localize the independent coordinates to a field. Only the remaining
variables contribute to the dimension bound.
-/

public section

namespace MvPolynomial

open scoped nonZeroDivisors

variable {K k σ ι β : Type} [Field K] [Field k] [Algebra K k]

attribute [local instance] algebraMvPolynomial in
private theorem height_le_card_of_disjoint [Fintype β]
    (P : Ideal (MvPolynomial β (MvPolynomial ι K))) [P.IsPrime]
    (h : ∀ p : MvPolynomial ι K, C p ∈ P → p = 0) :
    P.height ≤ Fintype.card β := by
  let R := MvPolynomial ι K
  let S := MvPolynomial β (FractionRing R)
  let M := (R⁰).map (C (σ := β))
  have hd : Disjoint (M : Set (MvPolynomial β R)) (P : Set (MvPolynomial β R)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ hP
    exact nonZeroDivisors.ne_zero hp (h p hP)
  have he := IsLocalization.height_map_of_disjoint (S := S) M P hd
  have hp := IsLocalization.isPrime_of_isPrime_disjoint M S P inferInstance hd
  have hu := Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top
  rw [he] at hu
  apply WithBot.coe_le_coe.mp
  simpa [S, ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card] using hu

private theorem height_le_card_of_equiv [Fintype β] {x : σ → k}
    (e : β ⊕ ι ≃ σ) (hx : AlgebraicIndependent K (fun i ↦ x (e (.inr i)))) :
    (RingHom.ker (aeval (R := K) x).toRingHom).height ≤ Fintype.card β := by
  let E := ((renameEquiv K e.symm).trans (sumAlgEquiv K β ι)).toRingEquiv
  let P := RingHom.ker (aeval (R := K) x).toRingHom
  rw [← E.height_map P]
  have : P.IsPrime := RingHom.ker_isPrime _
  have : (P.map E).IsPrime := Ideal.map_isPrime_of_equiv E
  apply height_le_card_of_disjoint
  intro p hp
  have hP : E.symm (C p) ∈ P := by
    rw [Ideal.mem_map_iff_of_surjective E E.surjective] at hp
    obtain ⟨q, hq, he⟩ := hp
    rwa [← he, E.symm_apply_apply]
  have he : (aeval (R := K) x).toRingHom.comp
      (E.symm.toRingHom.comp (C (σ := β))) =
      (aeval (R := K) (fun i ↦ x (e (.inr i)))).toRingHom := by
    apply ringHom_ext
    · intro a
      simp [E]
    intro i
    simp [E]
  apply algebraicIndependent_iff_injective_aeval.mp hx
  rw [map_zero]
  exact (DFunLike.congr_fun he p).symm.trans hP

/-- If all but at most n coordinates are independent, the evaluation
kernel has height at most n. -/
theorem height_le_of_independent [Fintype σ] [Fintype ι] {x : σ → k}
    {d : ι → σ} {n : ℕ} (hi : AlgebraicIndependent K (x ∘ d))
    (hc : Fintype.card σ ≤ Fintype.card ι + n) :
    (RingHom.ker (aeval (R := K) x).toRingHom).height ≤ n := by
  classical
  have hd : Function.Injective d := Function.Injective.of_comp hi.injective
  let T := { i : σ // i ∉ Set.range d }
  let e : T ⊕ ι ≃ σ := ((Equiv.sumComm T ι).trans
    (Equiv.sumCongr (Equiv.ofInjective d hd) (Equiv.refl T))).trans
      (Equiv.sumCompl (fun i ↦ i ∈ Set.range d))
  have he := Fintype.card_congr e
  rw [Fintype.card_sum] at he
  refine (height_le_card_of_equiv (x := x) (K := K) e ?_).trans ?_
  · exact hi
  exact_mod_cast (show Fintype.card T ≤ n by lia)

end MvPolynomial
