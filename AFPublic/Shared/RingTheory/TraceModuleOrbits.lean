/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceModuleDirections
import Mathlib.Tactic

/-!
# Cofinite cyclic submodules and adapted filtrations (`lem:symbol`)

We can use any finite set of generators modulo the relations. When killing one
generator leaves a finite-dimensional quotient, every field killing that
generator preserves a suitable finite-dimensional generating space.
-/

public section

noncomputable section

namespace DifferentialModule.OrderFiltration

variable {K : Type*} [Field K] {m n : ℕ}

private theorem finite_level {E : Type*} [AddCommGroup E] [Module K E]
    (F : ℕ → Submodule K E) (hm : Monotone F) (ht : (⨆ d, F d) = ⊤)
    (U : Submodule K E) [FiniteDimensional K U] : ∃ d, U ≤ F d := by
  have hc := (Submodule.fg_iff_compact U).mp (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup F (by rw [ht]; exact le_top)
  exact ⟨s.sup id,
    hs.trans (iSup_le fun i ↦ iSup_le fun hi ↦ hm (Finset.le_sup (f := id) hi))⟩

variable (δ : Fin m → Derivation ℤ K K) (N : Submodule K (Expressions K m n))

/-- The generating space, with the relations included at every level. -/
@[expose] def start := N ⊔ Submodule.span K (Set.range (generator (K := K) (m := m) (n := n)))

theorem generator_mem (j : Fin n) : generator j ∈ start N :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self _))

theorem monomial_mem (j : Fin n) (a : Fin m →₀ ℕ) :
    Finsupp.single (j, a) 1 ∈ tower δ (start N) a.degree := by
  induction a using Finsupp.induction₂ with
  | zero => exact generator_mem N j
  | add_single i k a _ _ ih =>
    clear * - ih
    induction k with
    | zero => simpa
    | succ k hk =>
      have h := mem_step δ _ i hk
      rw [← tower_succ, connection_single] at h
      simpa [Finsupp.single_add, add_assoc, map_add] using h

theorem exhaustive : (⨆ d, tower δ (start N) d) = ⊤ := by
  apply top_unique
  intro v hv
  clear hv
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | single a c =>
    have h := Submodule.mem_iSup_of_mem a.2.degree (monomial_mem δ N a.1 a.2)
    simpa using Submodule.smul_mem _ c h

theorem tower_bound (hN : IsStable δ N) (d : ℕ) :
    tower δ (start N) d ≤ N ⊔ orderAtMost d := by
  induction d with
  | zero =>
    refine sup_le_sup_left (Submodule.span_le.mpr ?_) _
    rintro _ ⟨j, rfl⟩
    simp [generator, mem_orderAtMost]
  | succ d ih =>
    rw [tower_succ]
    apply step_le _ _ (ih.trans (sup_le_sup_left (orderAtMost_mono (Nat.le_succ d)) N))
    intro i v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp (ih hv)
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hN i u hu, _, connection_mem_orderAtMost δ i d w hw, rfl⟩

theorem finite_of_top (hN : IsStable δ N) (d : ℕ) (ht : tower δ (start N) d = ⊤) :
    FiniteDimensional K (Expressions K m n ⧸ N) := by
  have he : quotientOrder N d = ⊤ :=
    (Submodule.map_mkQ_eq_top _ _).mpr (top_unique (ht ▸ tower_bound δ N hN d))
  have hf := quotientOrder_finiteDimensional N d
  rw [he] at hf
  exact Module.Finite.equiv Submodule.topEquiv

theorem finite_of_slow (hN : IsStable δ N)
    (hs : ∀ i, Slow (tower δ (start N)) (connection δ i)) :
    FiniteDimensional K (Expressions K m n ⧸ N) := by
  choose k hk using hs
  let d := ∑ i, k i
  have stepdown (j : Fin n) (a : Fin m →₀ ℕ) (ha : a.degree = d + 1) :
      Finsupp.single (j, a) 1 ∈ tower δ (start N) d := by
    obtain ⟨i, hi⟩ : ∃ i, k i < a i := by
      by_contra! h
      have hh : a.degree ≤ d := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_le_sum fun i _ ↦ h i
      lia
    let b := a - Finsupp.single i (k i)
    have he : b + Finsupp.single i (k i) = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi.le)
    have hd := congrArg Finsupp.degree he
    simp only [map_add, Finsupp.degree_single] at hd
    have hb : b.degree ≠ 0 := by
      intro h
      rw [(Finsupp.degree_eq_zero_iff _).mp h, zero_add] at he
      simp [← he] at hi
    let C : AddMonoid.End (Expressions K m n) := connection δ i
    have eq (r : ℕ) : (C ^ r)
        (Finsupp.single (j, b) 1) = Finsupp.single (j, b + Finsupp.single i r) 1 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', end_mul, ih]
        change connection δ i (Finsupp.single (j, b + Finsupp.single i r) 1) = _
        simp [Finsupp.single_add, add_assoc]
    have h := hk i (b.degree - 1) (Finsupp.single (j, b) 1) (by
      rw [Nat.sub_add_cancel (by lia : 1 ≤ b.degree)]
      exact monomial_mem δ N j b)
    change (C ^ k i) _ ∈ _ at h
    rwa [eq, he, show b.degree - 1 + k i = d by lia] at h
  have stable : IsStable δ (tower δ (start N) d) := by
    intro i v hv
    have hh := mem_step δ _ i hv
    rw [← tower_succ] at hh
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp (tower_bound δ N hN _ hh)
    rw [← he]
    refine Submodule.add_mem _ (tower_mono δ (start N) (Nat.zero_le d)
      (show u ∈ start N from Submodule.mem_sup_left hu)) ?_
    rw [← w.sum_single]
    apply Submodule.finsuppSum_mem
    rintro ⟨j, a⟩ ha
    have hd : a.degree ≤ d + 1 :=
      (mem_orderAtMost _ _).mp hw _ (Finsupp.mem_support_iff.mpr ha)
    have hm : Finsupp.single (j, a) 1 ∈ tower δ (start N) d := by
      rcases hd.eq_or_lt with heq | hlt
      · exact stepdown j a heq
      · exact tower_mono δ _ (Nat.le_of_lt_succ hlt) (monomial_mem δ N j a)
    simpa using Submodule.smul_mem _ (w (j, a)) hm
  apply finite_of_top δ N hN d
  rw [← exhaustive δ N] -- compare all levels with the stable one
  refine le_antisymm (le_iSup _ d) (iSup_le fun r ↦ ?_)
  induction r with
  | zero => exact tower_mono δ _ (Nat.zero_le d)
  | succ r ih =>
    rw [tower_succ]
    exact step_le δ _ ih fun i _ hv ↦ stable i _ (ih hv)

/-- Kill one generator together with all of its derivatives. -/
@[expose] def kill (j : Fin n) :=
  ⨆ d, tower δ (N ⊔ K ∙ generator j) d

theorem le_kill (j : Fin n) : N ⊔ K ∙ generator j ≤ kill δ N j :=
  le_iSup (tower δ (N ⊔ K ∙ generator j)) 0

theorem kill_stable (j : Fin n) : IsStable δ (kill δ N j) := by
  intro i v hv
  obtain ⟨d, hd⟩ := (Submodule.mem_iSup_of_directed _
    (tower_mono δ (N ⊔ K ∙ generator j)).directed_le).mp hv
  apply Submodule.mem_iSup_of_mem (d + 1)
  rw [tower_succ]
  exact mem_step δ _ i hd

private theorem cyclic_stable (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (hN : IsStable δ N)
    (j : Fin n) (x : Fin m → K) (hx : kernelRelation j x ∈ N) :
    Raises (tower δ (N ⊔ K ∙ generator j)) 0 (along δ x) := by
  let W := N ⊔ K ∙ (generator j : Expressions K m n)
  apply tower_stable δ W hδ
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_add, along_smul]
  have hg : along δ x (generator j) ∈ N := by
    rw [along_apply]
    simpa only [generator, connection_single, Derivation.map_one_eq_zero, Finsupp.single_zero,
      zero_add, firstDerivative, kernelRelation] using hx
  refine W.add_mem (Submodule.mem_sup_left ?_) (W.add_mem (W.smul_mem _
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))) ?_)
  · rw [along_apply]
    exact N.sum_mem fun i _ ↦ N.smul_mem _ (hN i u hu)
  · exact Submodule.mem_sup_left (N.smul_mem c hg)

private theorem cover (j : Fin n) [FiniteDimensional K (Expressions K m n ⧸ kill δ N j)] :
    ∃ d r, (orderAtMost (d + 1) : Submodule K (Expressions K m n)) ≤
      tower δ (start N) d ⊔ tower δ (N ⊔ K ∙ generator j) r := by
  let L := kill δ N j
  let F := tower δ (start N)
  let W := N ⊔ K ∙ (generator j : Expressions K m n)
  let G := tower δ W
  have ht : (⨆ d, (F d).map L.mkQ) = ⊤ := by
    rw [← Submodule.map_iSup, exhaustive, Submodule.map_mkQ_eq_top, sup_top_eq]
  have hm : Monotone (fun d ↦ (F d).map L.mkQ) :=
    fun _ _ h ↦ Submodule.map_mono (tower_mono δ (start N) h)
  obtain ⟨d, hd⟩ := finite_level _ hm ht ⊤
  have htop : (⨆ r, F d ⊔ G r) = ⊤ := by
    rw [← sup_iSup, sup_comm]
    exact (Submodule.map_mkQ_eq_top L (F d)).mp (top_unique hd)
  let : FiniteDimensional K (orderAtMost (K := K) (ι := Fin m) (J := Fin n) (d + 1)) :=
    orderAtMost_finiteDimensional _
  have hm' : Monotone (fun r ↦ F d ⊔ G r) :=
    fun _ _ h ↦ sup_le_sup le_rfl (tower_mono δ W h)
  exact ⟨d, finite_level _ hm' htop (orderAtMost (d + 1))⟩

/-- If the quotient by the cyclic submodule is finite-dimensional, a field killing
its generator preserves a bounded enlargement of the generating space. -/
theorem adapted (hδ : ∀ i j c, δ i (δ j c) = δ j (δ i c)) (hN : IsStable δ N)
    (j : Fin n) [FiniteDimensional K (Expressions K m n ⧸ kill δ N j)]
    (x : Fin m → K) (hx : kernelRelation j x ∈ N) :
    ∃ U c, start N ≤ U ∧ U ≤ tower δ (start N) c ∧
      Raises (tower δ U) 0 (along δ x) := by
  let F := tower δ (start N)
  let W := N ⊔ K ∙ (generator j : Expressions K m n)
  let G := tower δ W
  have hW : W ≤ start N := sup_le le_sup_left (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (generator_mem N j)))
  have hG (d) : G d ≤ F d := (step_mono δ).iterate d hW
  have hxW := cyclic_stable δ N hδ hN j x hx
  obtain ⟨d, r, hr⟩ := cover δ N j
  have hF : start N ≤ F d := tower_mono δ _ (Nat.zero_le d)
  let U := F d ⊔ G r
  refine ⟨U, max d r, hF.trans le_sup_left, sup_le (tower_mono δ _ (le_max_left _ _))
    ((hG r).trans (tower_mono δ _ (le_max_right _ _))), tower_stable δ U hδ x ?_⟩
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  have hle : F (d + 1) ≤ U := (tower_bound δ N hN _).trans
    (sup_le ((show N ≤ start N from le_sup_left).trans (hF.trans le_sup_left)) hr)
  exact U.add_mem (hle (raises_along δ _ x d u hu)) (Submodule.mem_sup_right (hxW r w hw))

end DifferentialModule.OrderFiltration
