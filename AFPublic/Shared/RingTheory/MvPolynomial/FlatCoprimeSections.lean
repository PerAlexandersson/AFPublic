/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.CoprimeSections
public import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.FlatRelPrime
import Mathlib.Tactic

/-! # Gcd-one systems on a flat chart and removal of graph variables -/

public section

noncomputable section

namespace MvPolynomial

variable {k σ : Type*} [Field k] [Infinite k]

/-- The images of a coprime pair already rule out every nonunit common divisor
of the entire pulled-back unit system. -/
theorem common_divisor_isUnit_of_flat {S : Type*} [CommRing S] [IsDomain S]
    [Algebra (MvPolynomial σ k) S] [Module.Flat (MvPolynomial σ k) S]
    (V : Submodule k (MvPolynomial σ k)) (hV : V ≠ ⊥)
    (hgcd : ∀ p : MvPolynomial σ k, Irreducible p → ∃ g ∈ V, ¬ p ∣ g)
    (d : S) (hd : ∀ f ∈ V, d ∣ algebraMap (MvPolynomial σ k) S f) : IsUnit d := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨g, hg, hrel⟩ := exists_relPrime_mem_of_gcdOne V hgcd f hf0
  exact hrel.map_of_flat hf0 (hd f hf) (hd g hg)

/-- Any retraction of the polynomial chart reflects gcd one of a family. -/
theorem common_divisor_isUnit_of_retract {S T ι : Type*} [CommRing S] [CommRing T]
    (f : ι → S) (up : S →+* T) (down : T →+* S) (hret : ∀ s, down (up s) = s)
    (hgcd : ∀ d : T, (∀ i, d ∣ up (f i)) → IsUnit d)
    (d : S) (hd : ∀ i, d ∣ f i) : IsUnit d := by
  have hu := (hgcd (up d) (fun i => map_dvd up (hd i))).map down
  rwa [hret] at hu

omit [Infinite k] in
/-- Once unipotent invariance has removed the graph variables, evaluating those
variables at zero reflects gcd one in the extension-block polynomial ring. -/
theorem common_divisor_isUnit_of_rename_inl {τ ι : Type*} (f : ι → MvPolynomial σ k)
    (hgcd : ∀ d : MvPolynomial (σ ⊕ τ) k,
      (∀ i, d ∣ rename Sum.inl (f i)) → IsUnit d)
    (d : MvPolynomial σ k) (hd : ∀ i, d ∣ f i) : IsUnit d := by
  apply common_divisor_isUnit_of_retract f (rename Sum.inl).toRingHom
    (eval₂Hom C (Sum.elim X (fun _ : τ => 0))) ?_ hgcd d hd
  intro p
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval₂Hom_rename,
    Sum.elim_comp_inl]
  exact eval₂_eta p

end MvPolynomial
