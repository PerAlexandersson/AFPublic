/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceCompactness
import AFPublic.Shared.RingTheory.Derivation.ConstantRelation
import AFPublic.Shared.RingTheory.FreeConnection
import AFPublic.Shared.RingTheory.TraceVectors
import Mathlib.Tactic

/-!
# The rank contributed by closed forms in a symmetric trace

For `albanese-theorem-1` we evaluate the trace module in a vector space
with a connection. The image contains every row of form values and its
successive derivatives. Thus we can work over the original differential
field without choosing local primitives.
-/

public section

namespace DifferentialModule

universe w z

variable {K : Type w} {ρ : Type z} [Field K] [Fintype ρ] {m n : ℕ}

/-- A stable space containing the given rows fills the whole space if
there is no nonzero relation over the common constants. -/
theorem eq_top_of_independent_forms (δ : Fin m → Derivation ℤ K K)
    (b : Fin n → (Fin m → K) →ₗ[K] (ρ → K))
    (hi : ∀ c : ρ → K, (∀ i r, δ i (c r) = 0) →
      (∀ j x, ∑ r, b j x r * c r = 0) → ∀ r, c r = 0)
    (W : Submodule K (ρ → K)) (hb : ∀ j x, b j x ∈ W)
    (hs : ∀ i w, w ∈ W → (fun r ↦ δ i (w r)) ∈ W) : W = ⊤ := by
  by_contra hW
  obtain ⟨c, hne, hc, hz⟩ := Derivation.exists_constant_annihilator δ W hW hs
  exact hne (funext (hi c hc (fun j x ↦ hz _ (hb j x))))

/-- A family of closed forms satisfying the exterior trace identities
and independent over the constants has size at most the trace dimension. -/
theorem card_le_trace_finrank_of_closed_forms [CharZero K] {u a : ℕ}
    (δ : Fin m → Derivation ℤ K K) (b : Fin n → (Fin m → K) →ₗ[K] (ρ → K))
    (hind : LinearIndependent K δ) (hδ : ∀ i j x, δ i (δ j x) = δ j (δ i x))
    (hgeom : TraceKernelGeometry δ b u a)
    (hc : ∀ j i l r, δ i (b j (Pi.single l 1) r) = δ l (b j (Pi.single i 1) r))
    (ht : ∀ i, ∑ j, b j (Pi.single i 1) = 0)
    (hw : ∀ q < a, ∀ (β : (ρ → K) [⋀^Fin q]→ₗ[K] K) (dirs : Fin (q + 1) → Fin m),
      ∑ j, ∑ k : Fin (q + 1),
        ((-1 : K) ^ k.val * β (fun l ↦ b j (Pi.single (dirs (k.succAbove l)) 1))) •
          b j (Pi.single (dirs k) 1) = 0)
    (hi : ∀ c : ρ → K, (∀ i r, δ i (c r) = 0) →
      (∀ j x, ∑ r, b j x r * c r = 0) → ∀ r, c r = 0) :
    Fintype.card ρ ≤ Module.finrank K (Trace δ b a) := by
  classical
  let _ : FiniteDimensional K (Trace δ b a) :=
    OrderFiltration.finite_of_trace δ _ b hind hδ hgeom
      (differentialClosure_stable δ _) (subset_differentialClosure δ _)
      Finset.univ (by simp)
  obtain ⟨D, z, hd, hs, hz, hz', hd'⟩ := exists_trace_vectors δ hδ b hc ht
  obtain ⟨f, hf, he⟩ := exists_connection_map δ D hd hs z
  let t := LinearMap.inr K (Fin n → K) (ρ → K)
  have h₁ (j : Fin n) (i : Fin m) : f (firstDerivative j i) = t (b j (Pi.single i 1)) := by
    have hh := he i (generator j)
    simp only [generator, connection_single, hf, hz', Derivation.map_one_eq_zero,
      Finsupp.single_zero, zero_add] at hh
    exact hh
  have hk (j : Fin n) (x : Fin m → K) : f (kernelRelation j x) = t (b j x) := by
    have hx : ∑ i, x i • (Pi.single i 1 : Fin m → K) = x := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [kernelRelation, map_sum, map_smul, h₁]
    exact (show t (b j (∑ i, x i • (Pi.single i 1 : Fin m → K))) = _ by
      simp only [map_sum, map_smul]).symm.trans (congrArg (fun w ↦ t (b j w)) hx)
  have hker : differentialClosure δ (traceRelations b a) ≤ LinearMap.ker f := by
    apply differentialClosure_le
    · rintro P ((hP | ⟨j, X, hX, rfl⟩) | ⟨q, hq, β, dirs, rfl⟩) <;> change f _ = 0
      · obtain rfl := Set.mem_singleton_iff.mp hP
        simpa only [map_sum, generator, hf] using hz
      · rw [hk, hX, map_zero]
      · have hh := congrArg t (hw q hq β dirs)
        simpa only [wedgeRelation, map_sum, map_smul, map_zero, h₁] using hh
    · intro i P hP
      rw [LinearMap.mem_ker] at hP ⊢
      rw [he, hP, map_zero]
  let W := (LinearMap.range f).comap t
  have hW : W = ⊤ := by
    refine eq_top_of_independent_forms δ b hi W (fun j x ↦ ⟨kernelRelation j x, hk j x⟩) ?_
    rintro i w ⟨P, hP⟩
    exact ⟨connection δ i P, (he i P).trans (by rw [hP]; exact hd' i w)⟩
  have hle : LinearMap.range t ≤ LinearMap.range f := by
    rintro _ ⟨w, rfl⟩
    exact (show w ∈ W by rw [hW]; trivial)
  have hdim := Submodule.finrank_mono hle
  have htinj : Function.Injective t := fun _ _ h ↦ congrArg Prod.snd h
  rw [LinearMap.finrank_range_of_inj htinj, Module.finrank_pi,
    ← Submodule.range_liftQ _ f hker] at hdim
  exact hdim.trans (LinearMap.finrank_range_le _)

end DifferentialModule
