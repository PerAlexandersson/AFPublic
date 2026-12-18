/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import AFPublic.Shared.LinearAlgebra.LabelKernels
public import AFPublic.Shared.RingTheory.TraceCompactness
public import AFPublic.Shared.RingTheory.Derivation.TransverseBracket
import AFPublic.Shared.RingTheory.TraceImage
import AFPublic.Shared.RingTheory.Derivation.TraceFrame
import AFPublic.Shared.RingTheory.Derivation.ConstantRelation
import Mathlib.Tactic

/-!
# Restricting the ordered trace to a kernel

We give a differential version of the rank step of `albanese-theorem-1`.
A dependence over the constants of a commuting frame gives a dependence
over the ground field on any label kernel contained in the distribution
spanned by the frame and the common kernel.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open DifferentialModule Derivation

variable {K k ρ σ : Type} [Field K] [Field k] [Algebra k K] [Fintype ρ] {m n : ℕ}

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- Coefficient relations descend to the joint constants if the rows
are constant along the additional directions and the frame normalizes them. -/
theorem exists_joint_relation (C : Submodule K D) (δ : Fin m → D)
    (hn : ∀ X ∈ C, ∀ i, ⁅X, δ i⁆ ∈ C)
    (c : ρ → K) (hc : ∀ i r, δ i (c r) = 0) (hne : c ≠ 0) :
    ∃ d : ρ → K, d ≠ 0 ∧ (∀ X ∈ C, ∀ r, X (d r) = 0) ∧ (∀ i r, δ i (d r) = 0) ∧
      ∀ y : ρ → K, (∀ X ∈ C, ∀ r, X (y r) = 0) →
        (∑ r, y r * c r) = 0 → ∑ r, y r * d r = 0 := by
  let U := (C : Set D) ∪ Set.range δ
  let P (d : ρ → K) := ∀ y : ρ → K, (∀ X ∈ C, ∀ r, X (y r) = 0) →
    (∑ r, y r * c r) = 0 → ∑ r, y r * d r = 0
  have hp (d) (hd : P d) (r) : P ((d r)⁻¹ • d) := by
    intro y hy he
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (y _) (d r)⁻¹,
      ← Finset.mul_sum, hd y hy he, mul_zero]
  have hD (X) (hx : X ∈ U) (d) (hd : P d) : P (fun r ↦ X (d r)) := by
    intro y hy he
    have hh := congrArg X (hd y hy he)
    simp only [map_sum, map_zero, leibniz, smul_eq_mul, Finset.sum_add_distrib] at hh
    rcases hx with hx | ⟨i, rfl⟩
    · simpa only [hy X hx, mul_zero, Finset.sum_const_zero, add_zero] using hh
    have hy' (Z) (hz : Z ∈ C) (r) : Z (δ i (y r)) = 0 := by
      simpa only [commutator_apply, hy Z hz, map_zero, sub_zero] using hy _ (hn Z hz i) r
    have he' := congrArg (δ i) he
    simp only [map_sum, map_zero, leibniz, smul_eq_mul, hc, mul_zero, zero_add] at he'
    have hh' := hd _ hy' (by simpa only [mul_comm (c _)] using he')
    simpa only [mul_comm (d _), hh', add_zero] using hh
  obtain ⟨d, hd, hd', h⟩ := exists_constant_relation U P hp hD ⟨c, fun _ _ h ↦ h, hne⟩
  exact ⟨d, hd', fun X hx ↦ h X (Or.inl hx), fun i ↦ h _ (Or.inr ⟨i, rfl⟩), hd⟩

/-- It suffices to test ground-field independence on one label kernel. -/
theorem independent_on_frame [CharZero k] [Fact (algebraicClosure k K = ⊥)] [Finite σ]
    (W C : Submodule K D) (L : IntermediateField k K)
    (hL : ∀ a, a ∈ L ↔ ∀ X ∈ W, X a = 0)
    (α : Fin n → ρ → Ω) (θ : σ → Ω) (ha : ∀ j r, IsClosedFormOn (relative k K) (α j r))
    (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ vertical L, X ∈ W ↔ ∀ i, θ i X = 0)
    (hreg : ∀ j, NoExactForms L (α j) θ)
    (hg : ∀ c : ρ → k, (∀ j, ∀ X ∈ W, ∑ r, algebraMap k K (c r) * α j r X = 0) → c = 0)
    (δ : Fin m → D) (b : Fin n → (Fin m → K) →ₗ[K] (ρ → K))
    (hb : ∀ j i r, b j (Pi.single i 1) r = α j r (δ i))
    (hCr : C ≤ relative k K) (hδr : ∀ i, δ i ∈ relative k K)
    (hz : ∀ X ∈ C, ∀ j r, α j r X = 0)
    (hn : ∀ X ∈ C, ∀ i, ⁅X, δ i⁆ ∈ C)
    (hs : ∀ X ∈ W, ∃ Z ∈ C, ∃ x, X = Z + vectorField δ x) :
    ∀ c : ρ → K, (∀ i r, δ i (c r) = 0) →
      (∀ j x, ∑ r, b j x r * c r = 0) → ∀ r, c r = 0 := by
  intro c hc he
  by_cases h : c = 0
  · simp [h]
  obtain ⟨d, hd, hC, hδ, hrel⟩ := exists_joint_relation C δ hn c hc h
  have hdL (r) : d r ∈ L := by
    apply (hL _).mpr
    intro X hx
    obtain ⟨Z, hZ, x, rfl⟩ := hs X hx
    rw [_root_.add_apply, hC Z hZ, zero_add]
    change (↑(∑ i, x i • δ i) : K →ₗ[ℤ] K) (d r) = 0
    simp only [coe_sum_linearMap, LinearMap.sum_apply, coeFn_coe, _root_.smul_apply, hδ,
      smul_zero, Finset.sum_const_zero]
  have hrow (j i) : ∑ r, d r * α j r (δ i) = 0 := by
    have hh := hrel (b j (Pi.single i 1)) (by
      intro X hx r
      rw [hb]
      have h' := ha j r X (hCr hx) _ (hδr i)
      rwa [hz X hx, map_zero, sub_zero, hz _ (hn X hx i)] at h') (he _ _)
    simpa only [hb, mul_comm (d _)] using hh
  have hzero (j) (X) (hx : X ∈ W) : ∑ r, d r * α j r X = 0 := by
    obtain ⟨Z, hZ, x, rfl⟩ := hs X hx
    simp only [map_add, hz Z hZ, zero_add, vectorField, map_sum, _root_.map_smul, smul_eq_mul,
      Finset.mul_sum, mul_left_comm (d _) (x _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  obtain ⟨u, hu, he'⟩ := exists_ground_relation W L hL α θ ha ht hw hreg ⟨d, hdL, hd, hzero⟩
  exact (hu (hg u he')).elim

/-- One application of the uniform trace theorem bounds the whole
space if each nonzero ground form detects the chosen kernel. -/
theorem card_le_of_kernel_trace_bound [CharZero k] [Fact (algebraicClosure k K = ⊥)] [Finite σ]
    (W C : Submodule K D) (L : IntermediateField k K)
    (hL : ∀ a, a ∈ L ↔ ∀ X ∈ W, X a = 0)
    (α : Fin n → ρ → Ω) (θ : σ → Ω) (ha : ∀ j r, IsClosedFormOn (relative k K) (α j r))
    (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ vertical L, X ∈ W ↔ ∀ i, θ i X = 0)
    (hreg : ∀ j, NoExactForms L (α j) θ)
    (hg : ∀ c : ρ → k, (∀ j, ∀ X ∈ W, ∑ r, algebraMap k K (c r) * α j r X = 0) → c = 0)
    (δ : Fin m → D) (b : Fin n → (Fin m → K) →ₗ[K] (ρ → K))
    (hb : ∀ j i r, b j (Pi.single i 1) r = α j r (δ i))
    (hCr : C ≤ relative k K) (hδr : ∀ i, δ i ∈ relative k K)
    (hz : ∀ X ∈ C, ∀ j r, α j r X = 0)
    (hn : ∀ X ∈ C, ∀ i, ⁅X, δ i⁆ ∈ C)
    (hs : ∀ X ∈ W, ∃ Z ∈ C, ∃ x, X = Z + vectorField δ x)
    {u a v : ℕ} (hm : m ≤ v) (hn' : n ≤ v)
    (hind : LinearIndependent K δ) (hδ : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (hgeom : TraceKernelGeometry δ b u a)
    (hsum : ∀ i r, ∑ j, α j r (δ i) = 0)
    (hwedge : ∀ q < a, ∀ (β : (ρ → K) [⋀^Fin q]→ₗ[K] K) (dirs : Fin (q + 1) → Fin m),
      ∑ j, ∑ l : Fin (q + 1),
        ((-1 : K) ^ l.val * β (fun p ↦ b j (Pi.single (dirs (l.succAbove p)) 1))) •
          b j (Pi.single (dirs l) 1) = 0)
    {R : ℕ} (hR : IsTraceBound.{0, 0} v R) : Fintype.card ρ ≤ R := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine (card_le_trace_finrank_of_closed_forms δ b hind hδ hgeom ?_ ?_ hwedge
    (independent_on_frame W C L hL α θ ha ht hw hreg hg δ b hb hCr hδr hz hn hs)).trans
    (hR hm hn' δ b hind hδ hgeom)
  · intro j i l r
    have hc : ⁅δ i, δ l⁆ = 0 := by
      ext x
      rw [commutator_apply, hδ, sub_self]
      rfl
    rw [hb, hb, ← sub_eq_zero, ha j r _ (hδr i) _ (hδr l), hc, map_zero]
  · intro i
    funext r
    simp only [Finset.sum_apply, hb, hsum, Pi.zero_apply]

open Module Submodule

/-- Intrinsic version of the trace bound in `albanese-theorem-1`. Here `T` is the
kernel of the frozen labels and `A j` kills one more label. We only need the
single and double codimensions and symmetry of the dimensions of sums. -/
theorem card_le_of_symmetric_kernels_bound [CharZero k] [Fact (algebraicClosure k K = ⊥)] [Finite σ]
    (T : Submodule K D) [FiniteDimensional K T] (hT : IsInvolutive T)
    (hrel : T ≤ relative k K)
    (α : Fin n → ρ → Ω) (ha : ∀ j r, IsClosedFormOn (relative k K) (α j r))
    (A : Fin n → Submodule K D) (hA : ∀ j X, X ∈ A j ↔ X ∈ T ∧ ∀ r, α j r X = 0)
    (s a v : ℕ) (hs : s < 2 * a) (hn : 2 ≤ n) (hnv : n ≤ v)
    (hv : finrank K T ≤ finrank K (⨅ j, A j : Submodule K D) + v)
    (hsingle : ∀ i, finrank K (A i) + s = finrank K T)
    (hpair : ∀ i j, i ≠ j → finrank K (A i ⊓ A j : Submodule K D) + s + a = finrank K T)
    (hsym : ∀ S U : Finset (Fin n), S.card = U.card →
      finrank K (labelSum A S) = finrank K (labelSum A U))
    (i₀ : Fin n) (L : IntermediateField k K)
    (hL : ∀ x, x ∈ L ↔ ∀ X ∈ A i₀, X x = 0)
    (θ : σ → Ω) (ht : ∀ i, IsClosedFormOn (relative k K) (θ i))
    (hw : ∀ X ∈ vertical L, X ∈ A i₀ ↔ ∀ i, θ i X = 0)
    (hreg : ∀ j, NoExactForms L (α j) θ)
    (hg : ∀ c : ρ → k, (∀ j, ∀ X ∈ A i₀, ∑ r, algebraMap k K (c r) * α j r X = 0) →
      c = 0)
    (hsum : ∀ X ∈ T, ∀ r, ∑ j, α j r X = 0)
    (hwedge : ∀ q < a, ∀ (β : (ρ → K) [⋀^Fin q]→ₗ[K] K) (X : Fin (q + 1) → D),
      (∀ i, X i ∈ T) → ∑ j, ∑ l : Fin (q + 1),
        ((-1 : K) ^ l.val * β (fun p r ↦ α j r (X (l.succAbove p)))) •
          (fun r ↦ α j r (X l)) = 0)
    {R : ℕ} (hR : IsTraceBound.{0, 0} v R) : Fintype.card ρ ≤ R := by
  let C := ⨅ j, A j
  obtain ⟨W, hW, hag, hgW⟩ := exists_involutive_span A
  have hWT := hgW T hT fun j X hx ↦ ((hA j X).mp hx).1
  have hinv (j) : IsInvolutive (A j) := by
    intro X hx Y hy
    obtain ⟨hx, hx'⟩ := (hA j X).mp hx
    obtain ⟨hy, hy'⟩ := (hA j Y).mp hy
    refine (hA _ _).mpr ⟨hT X hx Y hy, fun r ↦ ?_⟩
    rw [← ha j r _ (hrel hx) _ (hrel hy), hx', hy', map_zero, map_zero, sub_zero]
  have hCA (j) : C ≤ A j := iInf_le A j
  have hC : IsInvolutive C := fun X hx Y hy ↦
    (mem_iInf A).mpr fun j ↦ hinv j X (hCA j hx) Y (hCA j hy)
  have hc := (hCA i₀).trans (hag i₀)
  have hz (X) (hx : X ∈ C) (j r) := ((hA j X).mp (hCA j hx)).2 r
  let _ : FiniteDimensional K W := finiteDimensional_of_le hWT
  let _ : FiniteDimensional K C := finiteDimensional_of_le hc
  obtain ⟨m, δ, hi, hδ, hnorm, hspan, hdis⟩ := exists_commuting_frame W C hc hW
    (fun p : Fin n × ρ ↦ α p.1 p.2)
    (fun p X hx Y hy ↦ ha p.1 p.2 X (hrel (hWT hx)) Y (hrel (hWT hy))) fun X hx ↦
      ⟨fun h p ↦ hz X h p.1 p.2, fun h ↦ (mem_iInf A).mpr fun j ↦
        (hA _ _).mpr ⟨hWT hx, fun r ↦ h (j, r)⟩⟩
  let f := vectorFieldLinear δ
  have hf : Function.Injective f := vectorField_injective δ hi
  have hδT (i) : δ i ∈ T :=
    hWT (hspan.ge (mem_sup_right (subset_span (Set.mem_range_self i))))
  let b := fun j ↦ (LinearMap.pi (α j)).comp f
  have hb (j x) : b j x = 0 ↔ vectorField δ x ∈ A j := by
    have hx : f x ∈ T := by
      apply hWT
      rw [hspan, ← range_vectorFieldLinear]
      exact mem_sup_right ⟨x, rfl⟩
    change vectorField δ x ∈ T at hx
    rw [hA, and_iff_right hx, funext_iff]
    rfl
  obtain ⟨u, hu⟩ := geometry_of_kernel_ranks T W C A hWT hc hCA hag hinv hC hgW
    s a hs hn hsingle hpair hsym δ hi hδ hspan hdis b hb
  have hb' (j i r) : b j (Pi.single i 1) r = α j r (δ i) := by
    change α j r (vectorField δ (Pi.single i 1)) = _
    simp [vectorField, Pi.single_apply]
  rw [← range_vectorFieldLinear] at hspan hdis
  have hm : m ≤ v := by
    have := finrank_of_disjoint_frame f hf hspan hdis
    have := Submodule.finrank_mono hWT
    change finrank K T ≤ finrank K C + v at hv
    lia
  refine card_le_of_kernel_trace_bound (A i₀) C L hL α θ ha ht hw hreg hg δ b hb'
    (hc.trans (hWT.trans hrel)) (fun i ↦ hrel (hδT i)) hz hnorm ?_
    hm hnv hi hδ hu (fun i ↦ hsum _ (hδT i)) ?_ hR
  · intro X hx
    obtain ⟨Z, hz', _, ⟨x, rfl⟩, he⟩ := mem_sup.mp (hspan.le (hag i₀ hx))
    exact ⟨Z, hz', x, he.symm⟩
  · intro q hq β dirs
    have he (j i) : b j (Pi.single i 1) = fun r ↦ α j r (δ i) := funext (hb' j i)
    simp only [he]
    exact hwedge q hq β (fun i ↦ δ (dirs i)) fun i ↦ hδT _

end StretchedLRFiniteness.Skeleton
