/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedTangent
public import AFPublic.Shared.RepresentationTheory.Quiver.Connection
import Mathlib.Tactic

/-!
# Variations of a morphism and its residual representations

A derivation of the coefficient field and connections on the vertex
spaces vary both representations and the chosen morphism. When the
morphism is stationary the connections descend to its kernel and
cokernel. This permits iteration of the count in `local-lemma-2`.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open Module

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

local notation "P" => RepSpace k Q V × RepSpace k Q W
local notation "H" => VertexMaps k Q V W

/-- Derivatives of the arrows, relative to the chosen vertex connections. -/
@[expose] def arrowVelocity (A : RepSpace k Q V) {δ : Derivation ℤ k k}
    (d : ∀ i, Connection δ (V i)) : RepSpace k Q V :=
  fun i j a ↦ (d i).diff (d j) (A i j a)

/-- Vary the representations and a fixed family of vertex maps together. -/
def markedVelocity (A : RepSpace k Q V) (B : RepSpace k Q W) (f : H) :
    Submodule k (P × H) where
  carrier := {u | ∃ (δ : Derivation ℤ k k) (d : ∀ i, Connection δ (V i))
      (e : ∀ i, Connection δ (W i)), u =
      ((arrowVelocity A d, arrowVelocity B e), fun i ↦ (d i).diff (e i) (f i))}
  zero_mem' := by
    refine ⟨0, fun _ ↦ Connection.ofLinear 0, fun _ ↦ Connection.ofLinear 0, ?_⟩
    ext <;> simp [arrowVelocity]
  add_mem' := by
    rintro _ _ ⟨δ, d, e, rfl⟩ ⟨δ', d', e', rfl⟩
    refine ⟨δ + δ', fun i ↦ (d i).add (d' i), fun i ↦ (e i).add (e' i), ?_⟩
    ext <;> simp [arrowVelocity] <;> abel
  smul_mem' := by
    rintro a _ ⟨δ, d, e, rfl⟩
    refine ⟨a • δ, fun i ↦ (d i).smul a, fun i ↦ (e i).smul a, ?_⟩
    ext <;> simp [arrowVelocity, smul_sub]

theorem mem_markedVelocity (f : H) (p : P) (g : H) :
    (p, g) ∈ markedVelocity A B f ↔ ∃ (δ : Derivation ℤ k k) (d : ∀ i, Connection δ (V i))
      (e : ∀ i, Connection δ (W i)), (p, g) =
      ((arrowVelocity A d, arrowVelocity B e), fun i ↦ (d i).diff (e i) (f i)) := Iff.rfl

/-- The subspace of variations of a representation pair. -/
def pairVelocity (A : RepSpace k Q V) (B : RepSpace k Q W) : Submodule k P :=
  (markedVelocity A B 0).map (LinearMap.fst k P H)

theorem mem_pairVelocity (p : P) :
    p ∈ pairVelocity A B ↔ ∃ (δ : Derivation ℤ k k) (d : ∀ i, Connection δ (V i))
      (e : ∀ i, Connection δ (W i)), p = (arrowVelocity A d, arrowVelocity B e) := by
  constructor
  · rintro ⟨_, ⟨δ, d, e, rfl⟩, rfl⟩
    exact ⟨δ, d, e, rfl⟩
  rintro ⟨δ, d, e, rfl⟩
  exact ⟨_, ⟨δ, d, e, rfl⟩, rfl⟩

theorem markedVelocity_map_fst (f : H) :
    (markedVelocity A B f).map (LinearMap.fst k P H) = pairVelocity A B := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨δ, d, e, rfl⟩, rfl⟩
    exact (mem_pairVelocity _).mpr ⟨δ, d, e, rfl⟩
  intro p hp
  obtain ⟨δ, d, e, rfl⟩ := (mem_pairVelocity _).mp hp
  exact ⟨_, ⟨δ, d, e, rfl⟩, rfl⟩

theorem velocity_scaling (f : H) : ((0, 0), f) ∈ markedVelocity A B f := by
  refine ⟨0, fun _ ↦ Connection.ofLinear 0, fun _ ↦ Connection.ofLinear LinearMap.id, ?_⟩
  ext <;> simp [arrowVelocity]

theorem velocity_rank (f : H) {p : P} {g : H} (h : (p, g) ∈ markedVelocity A B f) :
    vertexObstruction f g = 0 := by
  obtain ⟨δ, d, e, he⟩ := h
  have hg := congrArg Prod.snd he
  apply (vertexObstruction_eq_zero_iff _ _).mpr
  intro i x hx
  refine ⟨-d i x, ?_⟩
  change g = fun i ↦ (d i).diff (e i) (f i) at hg
  rw [hg]
  simp [LinearMap.mem_ker.mp hx]

theorem velocity_equation (f : homSpace A B) {p : P} {g : H}
    (h : (p, g) ∈ markedVelocity A B f.val) :
    markedDifferential f.val p + homDifferential A B g = 0 := by
  obtain ⟨δ, d, e, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  funext i j a
  have hh := congrArg ((d i).diff (e j)) ((mem_homSpace _ _ _).mp f.property i j a)
  rw [Connection.diff_comp _ (e i), Connection.diff_comp _ (d j)] at hh
  change (e i).diff (e j) (B i j a) ∘ₗ f.val i - f.val j ∘ₗ (d i).diff (d j) (A i j a) +
    (B i j a ∘ₗ (d i).diff (e i) (f.val i) - (d j).diff (e j) (f.val j) ∘ₗ A i j a) = 0
  linear_combination (norm := abel) hh

/-- A stationary morphism lets us differentiate the two residual representations. -/
theorem residual_velocity (f : homSpace A B) (p : P)
    (h : (p, 0) ∈ markedVelocity A B f.val) :
    ∃ hp : p ∈ markedPairs f.val, kerCoker f.val ⟨p, hp⟩ ∈
      pairVelocity (residualPair f).1 (residualPair f).2 := by
  have hp : p ∈ markedPairs f.val := by
    have hh := velocity_equation f h
    rwa [map_zero, add_zero] at hh
  refine ⟨hp, (mem_pairVelocity _).mpr ?_⟩
  obtain ⟨δ, d, e, he⟩ := h
  obtain ⟨rfl, hzero⟩ := Prod.mk.inj he
  have h₀ (i) : (d i).diff (e i) (f.val i) = 0 := congrFun hzero.symm i
  refine ⟨δ, fun i ↦ (d i).onKer (e i) _ (h₀ i),
    fun i ↦ (d i).onCoker (e i) _ (h₀ i), ?_⟩
  apply Prod.ext
  · funext i j a
    refine LinearMap.ext fun x ↦ ?_
    apply Subtype.ext
    simp only [kerCoker_ker_apply, arrowVelocity, Connection.diff_apply,
      Submodule.coe_sub, Connection.onKer_apply, residualPair]
    rfl
  funext i j a
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (f.val i).range.mkQ_surjective x
  simp only [kerCoker_coker_apply, arrowVelocity, Connection.diff_apply,
    Connection.onCoker_mkQ, residualPair, map_sub]
  rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]

/-- Codimension of the space generated by variations of a pair, including
the changes of bases and all scalar derivations. -/
@[expose] def pairCodim (A : RepSpace k Q V) (B : RepSpace k Q W) : ℕ :=
  finrank k (P ⧸ pairVelocity A B)

/-- A nonzero marked map accounts for at least one dimension, from scaling.
The remainder controls variations of its kernel and cokernel. -/
theorem pairCodim_residual (f : homSpace A B) (hf : f ≠ 0) :
    1 + residualEuler f.val + pairCodim (residualPair f).1 (residualPair f).2 ≤
      pairEuler k V W + pairCodim A B := by
  have h := marked_variation_count f.val (markedVelocity A B f.val) _
    (fun _ _ h ↦ velocity_rank f.val h) (residual_velocity f)
  rw [markedVelocity_map_fst] at h
  let S := (markedVelocity A B f.val).comap (LinearMap.inr k P H)
  have hn : S ≠ ⊥ := by
    intro hz
    have hmem : f.val ∈ S := velocity_scaling _
    rw [hz, Submodule.mem_bot] at hmem
    exact hf (Subtype.ext hmem)
  have hu : 0 < finrank k S := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
  have he : (1 : ℤ) ≤ finrank k S := by lia
  exact le_trans (add_le_add_left (add_le_add_left he _) _) h

end Quiver.RepSpace
