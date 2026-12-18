/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.SpreadChart
public import AFPublic.Shared.RingTheory.Branch.NormalizedBranch
public import AFPublic.Shared.RingTheory.NormalizationDescent
import AFPublic.Shared.RingTheory.Branch.LocalVelocity
import AFPublic.Shared.RingTheory.Branch.GeneratorTransfer
import AFPublic.Shared.RingTheory.Branch.ValuationModel
import AFPublic.Shared.RingTheory.Branch.FiniteOpens
import AFPublic.Shared.RingTheory.Branch.SmoothSpread
import Mathlib.Tactic.Choose

/-! # A finite smooth cover carrying the prescribed column generators -/

public section

namespace MvPolynomial

variable {K F I : Type} [Field K] [Field F] [Algebra K F]

/-- At each prime where the column has the indicated generator, the required
chart data are determined by finitely many elements of its valuation ring. -/
@[expose] def SpreadsAtGenerators (A : Subalgebra K F) (w : I → F)
    (Good : I → Subalgebra K F → Prop) : Prop :=
  ∀ (q : Ideal A) [q.IsPrime] (l : I), w l ≠ 0 →
    (∀ i, ∃ a : A, a ∉ q ∧ (a : F) * (w i / w l) ∈ A) →
    ∀ L : Subalgebra K F, A ≤ L → (∀ x : F, x ∈ L ∨ x⁻¹ ∈ L) →
      (∀ a : A, a ∉ q → (a : F)⁻¹ ∈ L) → L.Spreads (Good l)

private theorem opens_at_generator [Finite I] {A : Subalgebra K F} [Algebra.FiniteType K A]
    [IsFractionRing A F] {w : I → F} {Good : I → Subalgebra K F → Prop}
    (h : SpreadsAtGenerators A w Good) (q : Ideal A) [q.IsPrime]
    [ValuationRing (Localization.AtPrime q)]
    (ho : ∃ t : A, t ∉ q ∧ Algebra.Smooth K (Localization.Away t))
    (l : I) (hl : w l ≠ 0) (hw : ∀ i, ∃ a : A, a ∉ q ∧ (a : F) * (w i / w l) ∈ A) :
    ∃ t : A, t ∉ q ∧ ∃ B : Subalgebra K F, A ≤ B ∧ Algebra.FiniteType K B ∧
      Algebra.FormallySmooth K B ∧ IsFractionRing B F ∧ (∀ z ∈ B, ∃ n : ℕ, (t : F) ^ n * z ∈ A) ∧
      Good l B ∧ ∀ i, w i / w l ∈ B := by
  obtain ⟨L, hL, hv, hc, hi⟩ := A.valuation_model q
  have hw' (i : I) : w i / w l ∈ L := by
    obtain ⟨a, ha, he⟩ := hw i
    have hn : (a : F) ≠ 0 := fun h ↦ ha ((show a = 0 from Subtype.ext h).symm ▸ q.zero_mem)
    simpa only [inv_mul_cancel_left₀ hn] using L.mul_mem (hi a ha) (hL he)
  obtain ⟨s, hs, hsm⟩ := ho
  exact ((h q l hl hw L hL hv hi).and
    (.all fun i ↦ .mem (hw' i))).smooth q hc s hs hsm

private theorem clear_on_branch (A B : Subalgebra K F) (D : Subring F) (g : A →+* D)
    (hg : ∀ a, (g a : F) = a) (m : Ideal D) [m.IsMaximal] (t : A) (ht : t ∉ m.comap g)
    (hc : ∀ z ∈ B, ∃ n : ℕ, (t : F) ^ n * z ∈ A) (z : F) (hz : z ∈ B) :
    ∃ b : D, b ∉ m ∧ (b : F) * z ∈ D := by
  obtain ⟨n, hn⟩ := hc z hz
  have hi : A.toSubring ≤ D := fun x hx ↦
    (show (g ⟨x, hx⟩ : F) = x from hg ⟨x, hx⟩) ▸ (g ⟨x, hx⟩).property
  refine ⟨g t ^ n, fun h ↦ ht ((inferInstance : m.IsPrime).mem_of_pow_mem n h), ?_⟩
  rw [Subring.coe_pow, hg]
  exact hi hn

/-- Spread the conditions from each tested branch and pass to a finite family.
On every resulting open the negative logarithmic derivative of the selected
entry represents the branch class. -/
theorem branch_cover {σ k P : Type} [Fintype I] [Finite σ] [Field k] [CharZero k] [CharZero K]
    [IsAlgClosed K] [Algebra k K] [Algebra k F] [IsScalarTower k K F] [Nonempty P]
    (f : MvPolynomial σ K) (hf : f ≠ 0)
    (φ : MvPolynomial σ K →+* F) (hC : ∀ a, φ (C a) = algebraMap K F a)
    (hker : ∀ a, φ a = 0 ↔ f ∣ a) (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (S : P → Subring F)
    (hS : ∀ p, ∃ J : Ideal (MvPolynomial σ K), J.IsPrime ∧ J.height ≤ 2 ∧ f ∈ J ∧
      ∀ x, x ∈ S p ↔ ∃ u ∉ J, ∃ y, φ u * x = φ y)
    (w : I → F) (c : P → F)
    (hc : ∀ p, c p ≠ 0 ∧ (∀ i, IsIntegral (S p) (c p * w i)) ∧
      ∃ r : I → F, (∀ i, IsIntegral (S p) (r i)) ∧ ∑ i, r i * (c p * w i) = 1)
    (L : IntermediateField k F) (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤)
    (hX : Set.range (fun i ↦ φ (X i)) ⊆ L)
    {n : ℕ} (δ : Fin n → Derivation ℤ F F) (b : Fin n → Derivation ℤ K K)
    (hz : ∀ j, ∀ x ∈ L, δ j x = 0)
    (he : ∀ j x, δ j (algebraMap K F x) = algebraMap K F (b j x))
    (Good : I → Subalgebra K F → Prop) :
    let R := Algebra.adjoin K (Set.range fun i ↦ φ (X i))
    let A := (integralClosure R F).restrictScalars K
    let D := fun p ↦ (integralClosure (S p) F).toSubring
    SpreadsAtGenerators A w Good →
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (B : J → Subalgebra K F) (l : J → I),
      (∀ j, Algebra.FiniteType K (B j)) ∧ (∀ j, Algebra.FormallySmooth K (B j)) ∧
      (∀ j, IsFractionRing (B j) F) ∧ (∀ j, Good (l j) (B j)) ∧ (∀ j, w (l j) ≠ 0) ∧
      ∀ p, ∀ m : Ideal (D p), m.IsMaximal → ∃ j : J,
        (∀ z ∈ B j, ∃ a : D p, a ∉ m ∧ (a : F) * z ∈ D p) ∧
        ∀ i, ∃ a : D p, a ∉ m ∧
          (a : F) * (δ i (c p) / c p - -(δ i (w (l j)) / w (l j))) ∈ D p := by
  classical
  intro R A D h
  obtain ⟨_, _, _⟩ := φ.affine_model hC hφ
  obtain ⟨_, _, _⟩ := R.normalized_affine
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let U : Set A := {t | ∃ l, w l ≠ 0 ∧ ∃ B : Subalgebra K F, A ≤ B ∧ Algebra.FiniteType K B ∧
    Algebra.FormallySmooth K B ∧ IsFractionRing B F ∧ (∀ z ∈ B, ∃ n : ℕ, (t : F) ^ n * z ∈ A) ∧
    Good l B ∧ ∀ i, w i / w l ∈ B}
  obtain ⟨s, hs, hfin⟩ := Ideal.finite_opens U
  have hit (p : P) (m : Ideal (D p)) [m.IsMaximal] :
      ∃ (g : A →+* D p) (t : s), (∀ a, (g a : F) = a) ∧
        (∀ z : D p, ∃ d : A, IsUnit (g d) ∧ (d : F) * z ∈ A) ∧ t.val ∉ m.comap g := by
    obtain ⟨J, hJ, hp, hfp, hS'⟩ := hS p
    obtain ⟨g, l, hg, hcl, _, hv, ho, hl, _, hw⟩ :=
      normalized_branch f hf φ hC hker hφ J hp hfp (S p) hS' w (c p)
        (hc p).2.1 (hc p).2.2 m
    obtain ⟨t, ht, hB⟩ := opens_at_generator h (m.comap g) ho l hl hw
    obtain ⟨u, hu, hum⟩ := hfin (m.comap g) ⟨t, ⟨l, hl, hB⟩, ht⟩
    exact ⟨g, ⟨u, hu⟩, hg, hcl, hum⟩
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (D p)
  obtain ⟨_, t, _⟩ := hit p m
  choose l hl B _ ft sm fr cl good hw using fun t : s ↦ hs t.property
  refine ⟨s, inferInstance, ⟨t⟩, B, l, ft, sm, fr, good, hl, ?_⟩
  intro p m hm
  obtain ⟨g, j, hg, hcl, hj⟩ := hit p m
  have hb := clear_on_branch A (B j) (D p) g hg m j.val hj (cl j)
  have hgen := (D p).generator_transfer m w (c p) (hc p).2.1 (hc p).2.2 (l j) (hl j)
    (fun i ↦ hb _ (hw j i))
  refine ⟨j, hb, fun i ↦ ?_⟩
  have hδ : ∀ z ∈ A, δ i z ∈ A :=
    Subalgebra.normalization_derivation hd ht hX (δ i) (b i) (he i) (hz i)
  exact (δ i).branch_representative (D p) ((δ i).local_velocity A (D p) g hg hcl hδ)
    m (hc p).1 (hl j) hgen

end MvPolynomial
