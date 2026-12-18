/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.DifferentialProlongation
import Mathlib.Tactic

/-! # Evaluation of differential presentations in a differential extension -/

@[expose] public section

noncomputable section

namespace DifferentialModule

section

variable {S ι : Type*} [AddCommGroup S]

/-- Apply actual additive derivatives in the order specified by a word. -/
def wordDerivative (D : ι → S →+ S) : List ι → S →+ S
  | [] => AddMonoidHom.id S
  | i :: w => (D i).comp (wordDerivative D w)

/-- Commutation makes word differentiation depend only on its multi-index. -/
theorem wordDerivative_eq_of_index (D : ι → S →+ S)
    (hD : ∀ i j x, D i (D j x) = D j (D i x)) {w v : List ι}
    (h : wordIndex w = wordIndex v) : wordDerivative D w = wordDerivative D v := by
  classical
  have hp : w.Perm v := Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective (by
    simpa only [wordIndex_eq_toFinsupp] using h))
  clear h
  induction hp with
  | nil => rfl
  | cons i h ih => simp only [wordDerivative, ih]
  | swap i j w => exact AddMonoidHom.ext fun x ↦ hD j i _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Actual multi-index differentiation, independent of the chosen word when derivatives commute. -/
def multiDerivative (D : ι → S →+ S) (a : ι →₀ ℕ) : S →+ S :=
  wordDerivative D (derivativeWord a)

@[simp]
theorem multiDerivative_zero (D : ι → S →+ S)
    (hD : ∀ i j x, D i (D j x) = D j (D i x)) :
    multiDerivative D 0 = AddMonoidHom.id S := by
  exact wordDerivative_eq_of_index D hD (w := derivativeWord 0) (v := []) (by simp)

/-- Adding one multi-index differentiates once more. -/
theorem multiDerivative_step (D : ι → S →+ S)
    (hD : ∀ i j x, D i (D j x) = D j (D i x)) (a : ι →₀ ℕ) (i : ι) :
    multiDerivative D (a + Finsupp.single i 1) = (D i).comp (multiDerivative D a) := by
  exact wordDerivative_eq_of_index D hD
    (w := derivativeWord (a + Finsupp.single i 1)) (v := i :: derivativeWord a)
    (by simp [add_comm])

end

variable {K S ι J : Type*} [Field K] [CommRing S] [Algebra K S]

/-- Evaluate each free generator as the corresponding derivative of a scalar primitive. -/
def jetEvaluation (D : ι → Derivation ℤ S S) (f : J → S) : Free K ι J →ₗ[K] S :=
  Finsupp.linearCombination K (fun a ↦ multiDerivative (fun i ↦ (D i).toAddMonoidHom) a.2
    (f a.1))

@[simp]
theorem jetEvaluation_single (D : ι → Derivation ℤ S S) (f : J → S)
    (a : J × (ι →₀ ℕ)) (c : K) :
    jetEvaluation D f (Finsupp.single a c) =
      c • multiDerivative (fun i ↦ (D i).toAddMonoidHom) a.2 (f a.1) := by
  simp [jetEvaluation]

/-- Evaluation commutes with the full connection, including coefficient derivatives. -/
theorem jetEvaluation_connection (δ : ι → Derivation ℤ K K)
    (D : ι → Derivation ℤ S S)
    (hD : ∀ i j x, D i (D j x) = D j (D i x))
    (hδ : ∀ i c, D i (algebraMap K S c) = algebraMap K S (δ i c))
    (f : J → S) (i : ι) (P : Free K ι J) :
    jetEvaluation D f (connection δ i P) = D i (jetEvaluation D f P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | single a c =>
    simp only [connection_single, map_add, jetEvaluation_single,
      multiDerivative_step (fun i ↦ (D i).toAddMonoidHom) hD,
      AddMonoidHom.comp_apply]
    simp only [Algebra.smul_def]
    rw [Derivation.leibniz, hδ]
    simp only [smul_eq_mul]
    let x := multiDerivative (fun i ↦ (D i).toAddMonoidHom) a.2 (f a.1)
    change algebraMap K S (δ i c) * x + algebraMap K S c * D i x =
      algebraMap K S c * D i x + x * algebraMap K S (δ i c)
    ring

section Trace

variable {m n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- Actual order-zero primitive values. -/
theorem jetEvaluation_generator (D : Fin m → Derivation ℤ S S)
    (hD : ∀ i j x, D i (D j x) = D j (D i x)) (f : Fin n → S) (j : Fin n) :
    jetEvaluation (K := K) D f (generator j) = f j := by
  simp [generator, multiDerivative_zero (fun i ↦ (D i).toAddMonoidHom) hD]

/-- Actual first-derivative values, used in both first-order relation families. -/
theorem jetEvaluation_firstDerivative (D : Fin m → Derivation ℤ S S)
    (hD : ∀ i j x, D i (D j x) = D j (D i x)) (f : Fin n → S) (j : Fin n) (i : Fin m) :
    jetEvaluation (K := K) D f (firstDerivative j i) = D i (f j) := by
  have hs := multiDerivative_step (fun i ↦ (D i).toAddMonoidHom) hD 0 i
  simp only [zero_add, multiDerivative_zero (fun i ↦ (D i).toAddMonoidHom) hD,
    AddMonoidHom.comp_id] at hs
  simp [firstDerivative, hs]

/-- All three initial relation families vanish, hence so does their differential closure.
The sum condition is the only order-zero condition. -/
theorem traceRelations_le_jetEvaluation_ker (δ : Fin m → Derivation ℤ K K)
    (D : Fin m → Derivation ℤ S S)
    (hD : ∀ i j x, D i (D j x) = D j (D i x))
    (hδ : ∀ i c, D i (algebraMap K S c) = algebraMap K S (δ i c))
    (b : Fin n → (Fin m → K) →ₗ[K] V) (a : ℕ) (f : Fin n → S)
    (hsum : ∑ j, f j = 0)
    (hker : ∀ j X, b j X = 0 → ∑ i, X i • D i (f j) = 0)
    (hwedge : ∀ q < a, ∀ (β : V [⋀^Fin q]→ₗ[K] K) (dirs : Fin (q + 1) → Fin m),
      ∑ j, ∑ k : Fin (q + 1),
        ((-1 : K) ^ k.val * β (fun l ↦ b j (Pi.single (dirs (k.succAbove l)) 1))) •
          D (dirs k) (f j) = 0) :
    differentialClosure δ (traceRelations b a) ≤ LinearMap.ker (jetEvaluation D f) := by
  apply differentialClosure_le
  · rintro P ((hP | ⟨j, X, hX, rfl⟩) | ⟨q, hq, β, dirs, rfl⟩) <;>
      change jetEvaluation D f _ = 0
    · obtain rfl := Set.mem_singleton_iff.mp hP
      simpa only [map_sum, jetEvaluation_generator D hD] using hsum
    · simpa only [kernelRelation, map_sum, map_smul,
        jetEvaluation_firstDerivative D hD] using hker j X hX
    · simpa only [wedgeRelation, map_sum, map_smul,
        jetEvaluation_firstDerivative D hD] using hwedge q hq β dirs
  · intro i P hP
    rw [LinearMap.mem_ker] at hP ⊢
    rw [jetEvaluation_connection δ D hD hδ, hP, map_zero]

/-- The actual quotient solution, not merely a solution of a chosen finite subsystem. -/
def traceSolution (δ : Fin m → Derivation ℤ K K) (D : Fin m → Derivation ℤ S S)
    (b : Fin n → (Fin m → K) →ₗ[K] V) (a : ℕ) (f : Fin n → S)
    (h : differentialClosure δ (traceRelations b a) ≤ LinearMap.ker (jetEvaluation D f)) :
    Trace δ b a →ₗ[K] S :=
  (differentialClosure δ (traceRelations b a)).liftQ (jetEvaluation D f) h

end Trace
end DifferentialModule
