/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModuleOrbits
import AFPublic.Shared.RingTheory.TraceModuleDeterminants
import AFPublic.Shared.RingTheory.Derivation.TransverseBracket
import Mathlib.Tactic

/-!
# A direct proof of trace finiteness (`lem:symbol`)

Induct on the generators left in the quotient. With few generators the alternating
equations already kill every first derivative. Otherwise killing any one active
generator leaves a finite-dimensional quotient by induction. The kernel fields
therefore normalize the slow directions, so bracket generation finishes the proof.
-/

public section

noncomputable section

namespace DifferentialModule.OrderFiltration

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {m n u a : ℕ} (δ : Fin m → Derivation ℤ K K) (N : Submodule K (Expressions K m n))

/-- The order saving transfers both ways between the ordinary filtration and one
preserved by a kernel field. -/
theorem normalizes (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (hN : IsStable δ N)
    (j : Fin n) [FiniteDimensional K (Expressions K m n ⧸ kill δ N j)]
    (x : Fin m → K) (hx : kernelRelation j x ∈ N) :
    x ∈ directions δ (start N) hδ ∧ ∀ y ∈ directions δ (start N) hδ,
      vectorBracket δ x y ∈ directions δ (start N) hδ := by
  obtain ⟨U, c, hU, hc, hX⟩ := adapted δ N hδ hN j x hx
  have le (d) : tower δ (start N) d ≤ tower δ U (d + c) :=
    ((step_mono δ).iterate d hU).trans (tower_mono δ U (Nat.le_add_right _ _))
  have ge (d) : tower δ U d ≤ tower δ (start N) (d + c) := by
    unfold tower
    rw [Function.iterate_add_apply]
    exact (step_mono δ).iterate d hc
  refine ⟨Slow.transfer c le ge (raises_along δ U x) ⟨1, fun d v hv ↦ hX (d + 1) v hv⟩,
    fun y hy ↦ ?_⟩
  let z := vectorBracket δ x y
  have hcomm : Raises (tower δ U) 1
      (along δ y * along δ z - along δ z * along δ y) := by
    rw [along_bracket δ hδ]
    exact raises_along δ U _
  exact Slow.transfer c le ge (raises_along δ U z)
    (Slow.bracket hX (raises_along δ U y) (raises_along δ U z) (along_bracket δ hδ x y)
      hcomm (Slow.transfer c ge le (raises_along δ (start N) y) hy))

/-- First derivatives outside the support suffice to eliminate all first derivatives. -/
@[expose] def Eliminates (S : Finset (Fin n)) : Prop :=
  ∀ j i, firstDerivative j i ∈ N ⊔ Submodule.span K
    (Set.range fun p : {j // j ∉ S} × Fin m ↦ firstDerivative p.1.val p.2)

/-- The fields killing individual active generators generate the whole frame by brackets. -/
@[expose] def Generates (S : Finset (Fin n)) : Prop :=
  ∀ W : Submodule K (Fin m → K),
    (∀ j ∈ S, ∀ x, kernelRelation j x ∈ N → x ∈ W) →
    (∀ x ∈ W, ∀ y ∈ W, vectorBracket δ x y ∈ W) →
    ∀ i, Pi.single i 1 ∈ W

/-- Only these two alternatives on each support are needed for Lemma 9.2.
Each involves a bounded number of coordinates, even when the target of `b` varies. -/
@[expose] def Alternatives : Prop :=
  ∀ S : Finset (Fin n), Eliminates N S ∨ Generates δ N S

omit [CharZero K] in
theorem alternatives_of_trace [FiniteDimensional K V]
    (b : Fin n → (Fin m → K) →ₗ[K] V)
    (hind : LinearIndependent K δ) (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c))
    (hg : TraceKernelGeometry δ b u a) (ht : traceRelations b a ⊆ N) :
    Alternatives δ N := by
  intro S
  rcases le_or_gt S.card a with hs | hs
  · left
    refine firstDerivative_mem_of_small_support b (fun i j h ↦
      increment_le_finrank_difference _ _ (hg.single_rank i) (hg.pair_rank i j h))
      _ (fun _ h ↦ Submodule.mem_sup_left (ht h)) S hs fun j hj k ↦ ?_
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨(⟨j, hj⟩, k), rfl⟩)
  right
  intro W hW hbr i
  let F := vectorFieldLinear δ
  have hspan : (⨆ i, LinearMap.ker (b i)) ≤ W := by
    rw [← hg.kernel_span S hs]
    exact iSup_le fun j x hx ↦ hW _ j.property x (ht (.inl (.inr ⟨_, x, hx, rfl⟩)))
  have hb : ∀ X ∈ W.map F, ∀ Y ∈ W.map F, ⁅X, Y⁆ ∈ W.map F := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨_, hbr _ hx _ hy, vectorField_vectorBracket δ hδ x y⟩
  obtain ⟨x, hx, he⟩ := hg.bracket_generate (W.map F)
    (fun j x h ↦ ⟨x, hspan (Submodule.mem_iSup_of_mem j h), rfl⟩) hb i
  have hxi : x = Pi.single i 1 := vectorField_injective δ hind
    (he.trans (by simp [vectorField, Pi.single_apply]))
  rwa [← hxi]

private theorem many (hN : IsStable δ N)
    (hind : LinearIndependent K δ) (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c))
    (S : Finset (Fin n)) (hg : Generates δ N S)
    (hkill : ∀ j ∈ S, FiniteDimensional K (Expressions K m n ⧸ kill δ N j)) :
    FiniteDimensional K (Expressions K m n ⧸ N) := by
  let W := directions δ (start N) hδ
  let F := vectorFieldLinear δ
  obtain ⟨L, hL, hmem⟩ := Derivation.exists_involutive_normalizer (W.map F)
  have hgen : ∀ i, Pi.single i 1 ∈ L.comap F := by
    refine hg _ (fun j hj x hx ↦ ?_) (fun x hx y hy ↦ ?_)
    · have := hkill j hj
      obtain ⟨hx', hxy⟩ := normalizes δ N hδ hN j x hx
      refine (hmem (F x)).mpr ⟨⟨x, hx', rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hxy y hy, vectorField_vectorBracket δ hδ x y⟩
    · change vectorField δ _ ∈ L
      rw [vectorField_vectorBracket δ hδ]
      exact hL _ hx _ hy
  refine finite_of_slow δ N hN fun i ↦ ?_
  obtain ⟨x, hx, he⟩ := ((hmem (F _)).mp (hgen i)).1
  have hxi : x = Pi.single i 1 := vectorField_injective δ hind he
  change Slow (tower δ (start N)) (along δ x) at hx
  rwa [hxi, along_single] at hx

omit [CharZero K] in
/-- To certify a spanning list modulo stable relations, check just the original
generators and one derivative of every list entry. -/
theorem span_top (hN : IsStable δ N) {ι : Type} (v : ι → Expressions K m n)
    (hg : ∀ j, generator j ∈ N ⊔ Submodule.span K (Set.range v))
    (hd : ∀ i j, connection δ i (v j) ∈ N ⊔ Submodule.span K (Set.range v)) :
    N ⊔ Submodule.span K (Set.range v) = ⊤ := by
  let M := N ⊔ Submodule.span K (Set.range v)
  have h : step δ M ≤ M := by
    refine step_le _ _ le_rfl fun i v hv ↦ ?_
    obtain ⟨w, hw, t, ht', rfl⟩ := Submodule.mem_sup.mp hv
    clear hv
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hN i w hw)) ?_
    induction ht' using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, rfl⟩ := hf
      exact hd i j
    | zero => simp
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul c f hf h =>
      rw [connection_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right hf))
        (Submodule.smul_mem _ _ h)
  apply top_unique
  rw [← exhaustive δ N]
  refine iSup_le fun d ↦ ?_
  induction d with
  | zero => exact sup_le le_sup_left (Submodule.span_le.mpr (Set.range_subset_iff.mpr hg))
  | succ d ih =>
    rw [tower_succ]
    exact ((step_mono δ) ih).trans h

omit [CharZero K] in
private theorem few (hN : IsStable δ N) (S : Finset (Fin n)) (hs : Eliminates N S)
    (ho : ∀ j ∉ S, generator j ∈ N) : FiniteDimensional K (Expressions K m n ⧸ N) := by
  have e (i : Fin m) (j : Fin n) :
      connection δ i (generator j) = (firstDerivative j i : Expressions K m n) := by
    simp [generator, firstDerivative]
  have hz (j i) : firstDerivative j i ∈ N := by
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp (hs j i)
    rw [← he]
    refine N.add_mem hx ((Submodule.span_le (p := N)).mpr ?_ hy)
    rintro _ ⟨⟨l, k⟩, rfl⟩
    change firstDerivative l.val k ∈ N
    rw [← e]
    exact hN k _ (ho _ l.property)
  exact finite_of_top δ N hN 0 (span_top δ N hN generator (generator_mem N) fun i j ↦ by
    rw [e]
    exact Submodule.mem_sup_left (hz j i))

/-- Induction on the support works for every stable relation space with these alternatives. -/
theorem finite_of_alternatives (hind : LinearIndependent K δ)
    (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c))
    (hN : IsStable δ N) (ht : Alternatives δ N)
    (S : Finset (Fin n)) (ho : ∀ j ∉ S, generator j ∈ N) :
    FiniteDimensional K (Expressions K m n ⧸ N) := by
  induction S using Finset.strongInductionOn generalizing N with
  | _ S ih =>
    rcases ht S with hs | hs
    · exact few δ N hN S hs ho
    refine many δ N hN hind hδ S hs fun j hj ↦ ?_
    have hle : N ≤ kill δ N j := le_sup_left.trans (le_kill δ N j)
    refine ih (S.erase j) (Finset.erase_ssubset hj) _ (kill_stable δ N j) (fun T ↦ ?_)
      fun i hi ↦ ?_
    · exact (ht T).imp (fun h i k ↦ sup_le_sup_right hle _ (h i k))
        fun h W hw ↦ h W (fun l hl x hx ↦ hw l hl x (hle hx))
    by_cases h : i = j
    · subst i
      exact le_kill δ N j (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    exact hle (ho i (fun he ↦ hi (Finset.mem_erase.mpr ⟨h, he⟩)))

/-- The differential trace relations have finite codimension even in the presence
of arbitrary additional stable relations. -/
theorem finite_of_trace [FiniteDimensional K V]
    (b : Fin n → (Fin m → K) →ₗ[K] V)
    (hind : LinearIndependent K δ) (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c))
    (hg : TraceKernelGeometry δ b u a) (hN : IsStable δ N) (ht : traceRelations b a ⊆ N)
    (S : Finset (Fin n)) (ho : ∀ j ∉ S, generator j ∈ N) :
    FiniteDimensional K (Expressions K m n ⧸ N) :=
  finite_of_alternatives δ N hind hδ hN (alternatives_of_trace δ N b hind hδ hg ht) S ho

end DifferentialModule.OrderFiltration
