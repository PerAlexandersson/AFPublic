/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.TensorVolume
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SchurWeylBridge
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# SL tensor intertwiners from repeated alternating volumes

## Main declarations

* `repeatedVolumeContraction_insertion`: the explicit normalized splitting.
* `map_repeatedVolumeInsertion`, `repeatedVolumeContraction_map`: determinant powers.
* `tensorSLHom_eq_span_insertions`: the nonnegative degree-difference span.
* `tensorSLHom_eq_span_contractions`: the negative degree-difference span.

The recursive tensor degree is `q + n * m` by `volumeTensorDegree_eq`.
Every volume block is contracted with its own inverse factorial. The two span
identities use the proved GL commutant theorem via the SL-to-GL reduction; they
have no external invariant-theory hypothesis.

Worksheet A3 in issue144-7594089647.md and issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct Nat

variable (k : Type*) [Field k] (n p q : ℕ)

/-- Concatenation of two tensor powers in their standard finite index order. -/
def tensorPowerAppendEquiv :
    (⨂[k] _ : Fin p, Fin n → k) ⊗[k] (⨂[k] _ : Fin q, Fin n → k) ≃ₗ[k]
      ⨂[k] _ : Fin (p + q), Fin n → k :=
  (PiTensorProduct.tmulEquiv k (Fin n → k)).trans
    (PiTensorProduct.reindex k (fun _ : Fin p ⊕ Fin q ↦ Fin n → k) finSumFinEquiv)

/-- Uniform tensor actions commute with concatenation. -/
theorem tensorPowerAppendEquiv_map (f : (Fin n → k) →ₗ[k] Fin n → k)
    (z : (⨂[k] _ : Fin p, Fin n → k) ⊗[k] (⨂[k] _ : Fin q, Fin n → k)) :
    PiTensorProduct.map (fun _ : Fin (p + q) ↦ f) (tensorPowerAppendEquiv k n p q z) =
      tensorPowerAppendEquiv k n p q
        (TensorProduct.map (PiTensorProduct.map (fun _ : Fin p ↦ f))
          (PiTensorProduct.map (fun _ : Fin q ↦ f)) z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x y =>
    induction x using PiTensorProduct.induction_on with
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | smul_tprod c x =>
      induction y using PiTensorProduct.induction_on with
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | smul_tprod d y =>
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul,
          TensorProduct.map_tmul, PiTensorProduct.map_tprod, tensorPowerAppendEquiv,
          LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
          PiTensorProduct.reindex_tprod]
        congr 3
        funext i
        cases finSumFinEquiv.symm i <;> rfl

/-- Append one alternating volume block to a tensor. -/
def appendVolumeInsertion :
    (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin (q + n), Fin n → k :=
  (tensorPowerAppendEquiv k n q n).toLinearMap.comp
    ((TensorProduct.mk k _ _).flip (tensorVolume k n))

/-- Contract the final block using the normalized determinant. -/
def appendVolumeContraction :
    (⨂[k] _ : Fin (q + n), Fin n → k) →ₗ[k] ⨂[k] _ : Fin q, Fin n → k :=
  (TensorProduct.rid k _).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (normalizedTensorDeterminant k n)).comp
      (tensorPowerAppendEquiv k n q n).symm.toLinearMap)

/-- The append-and-contract operation is the identity. -/
theorem appendVolumeContraction_insertion [CharZero k] :
    (appendVolumeContraction k n q).comp (appendVolumeInsertion k n q) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  simp [appendVolumeContraction, appendVolumeInsertion]

/-- Appending a volume block has determinant character. -/
theorem map_appendVolumeInsertion (f : (Fin n → k) →ₗ[k] Fin n → k)
    (x : ⨂[k] _ : Fin q, Fin n → k) :
    PiTensorProduct.map (fun _ : Fin (q + n) ↦ f) (appendVolumeInsertion k n q x) =
      LinearMap.det f • appendVolumeInsertion k n q
        (PiTensorProduct.map (fun _ : Fin q ↦ f) x) := by
  simp only [appendVolumeInsertion, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.flip_apply, TensorProduct.mk_apply, tensorPowerAppendEquiv_map,
    TensorProduct.map_tmul, map_tensorVolume, TensorProduct.tmul_smul, map_smul]

/-- Contracting a volume block has the same determinant character. -/
theorem appendVolumeContraction_map (f : (Fin n → k) →ₗ[k] Fin n → k)
    (x : ⨂[k] _ : Fin (q + n), Fin n → k) :
    appendVolumeContraction k n q (PiTensorProduct.map (fun _ : Fin (q + n) ↦ f) x) =
      LinearMap.det f • PiTensorProduct.map (fun _ : Fin q ↦ f)
        (appendVolumeContraction k n q x) := by
  obtain ⟨z, rfl⟩ := (tensorPowerAppendEquiv k n q n).surjective x
  rw [tensorPowerAppendEquiv_map]
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]
  | tmul a b =>
    have he := congrArg (fun L ↦ L b) (normalizedTensorDeterminant_comp_map k n f)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at he
    simp [appendVolumeContraction, he, smul_smul]

/-- The tensor degree after appending `m` blocks of size `n`. -/
def volumeTensorDegree (n q : ℕ) : ℕ → ℕ
  | 0 => q
  | m + 1 => volumeTensorDegree n q m + n

/-- The recursive degree agrees with the expected arithmetic degree. -/
theorem volumeTensorDegree_eq (m : ℕ) : volumeTensorDegree n q m = q + n * m := by
  induction m with
  | zero => simp [volumeTensorDegree]
  | succ m hm => simp [volumeTensorDegree, hm, Nat.mul_succ, Nat.add_assoc]

/-- Insert `m` alternating volume blocks. -/
def repeatedVolumeInsertion : (m : ℕ) →
    (⨂[k] _ : Fin q, Fin n → k) →ₗ[k]
      ⨂[k] _ : Fin (volumeTensorDegree n q m), Fin n → k
  | 0 => LinearMap.id
  | m + 1 => (appendVolumeInsertion k n (volumeTensorDegree n q m)).comp
      (repeatedVolumeInsertion m)

/-- Contract the `m` inserted blocks, each with its own factorial normalization. -/
def repeatedVolumeContraction : (m : ℕ) →
    (⨂[k] _ : Fin (volumeTensorDegree n q m), Fin n → k) →ₗ[k]
      ⨂[k] _ : Fin q, Fin n → k
  | 0 => LinearMap.id
  | m + 1 => (repeatedVolumeContraction m).comp
      (appendVolumeContraction k n (volumeTensorDegree n q m))

/-- Repeated insertion has an explicit left inverse in characteristic zero. -/
theorem repeatedVolumeContraction_insertion [CharZero k] (m : ℕ) :
    (repeatedVolumeContraction k n q m).comp (repeatedVolumeInsertion k n q m) =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  induction m with
  | zero => rfl
  | succ m hm =>
    change repeatedVolumeContraction k n q m
      (appendVolumeContraction k n (volumeTensorDegree n q m)
        (appendVolumeInsertion k n (volumeTensorDegree n q m)
          (repeatedVolumeInsertion k n q m x))) = x
    have he := LinearMap.congr_fun (appendVolumeContraction_insertion k n
      (volumeTensorDegree n q m)) (repeatedVolumeInsertion k n q m x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at he
    rw [he]
    exact hm

/-- Repeated insertion transforms by the `m`th determinant power. -/
theorem map_repeatedVolumeInsertion (m : ℕ)
    (f : (Fin n → k) →ₗ[k] Fin n → k) (x : ⨂[k] _ : Fin q, Fin n → k) :
    PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m) ↦ f)
        (repeatedVolumeInsertion k n q m x) =
      LinearMap.det f ^ m • repeatedVolumeInsertion k n q m
        (PiTensorProduct.map (fun _ : Fin q ↦ f) x) := by
  induction m with
  | zero =>
    simp [repeatedVolumeInsertion]
    rfl
  | succ m hm =>
    change PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m + n) ↦ f)
      (appendVolumeInsertion k n (volumeTensorDegree n q m)
        (repeatedVolumeInsertion k n q m x)) =
      LinearMap.det f ^ (m + 1) • appendVolumeInsertion k n (volumeTensorDegree n q m)
        (repeatedVolumeInsertion k n q m (PiTensorProduct.map (fun _ : Fin q ↦ f) x))
    rw [map_appendVolumeInsertion, hm, map_smul, smul_smul, pow_succ, mul_comm]

/-- Repeated contraction transforms by the same determinant power. -/
theorem repeatedVolumeContraction_map (m : ℕ)
    (f : (Fin n → k) →ₗ[k] Fin n → k)
    (x : ⨂[k] _ : Fin (volumeTensorDegree n q m), Fin n → k) :
    repeatedVolumeContraction k n q m
        (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m) ↦ f) x) =
      LinearMap.det f ^ m • PiTensorProduct.map (fun _ : Fin q ↦ f)
        (repeatedVolumeContraction k n q m x) := by
  induction m with
  | zero =>
    simp [repeatedVolumeContraction]
    rfl
  | succ m hm =>
    dsimp only [volumeTensorDegree] at x ⊢
    change repeatedVolumeContraction k n q m
      (appendVolumeContraction k n (volumeTensorDegree n q m)
        (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m + n) ↦ f) x)) =
      LinearMap.det f ^ (m + 1) • PiTensorProduct.map (fun _ : Fin q ↦ f)
        (repeatedVolumeContraction k n q m
          (appendVolumeContraction k n (volumeTensorDegree n q m) x))
    erw [appendVolumeContraction_map, map_smul, hm, smul_smul, pow_succ, mul_comm]

/-- The submodule of maps intertwining every determinant-one linear endomorphism. -/
def tensorSLHom : Submodule k
    ((⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k) where
  carrier := {T | ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
    (PiTensorProduct.map (fun _ : Fin p ↦ f)).comp T =
      T.comp (PiTensorProduct.map (fun _ : Fin q ↦ f))}
  zero_mem' := by intro f _; simp
  add_mem' hT hS f hf := by
    simp only [LinearMap.comp_add, LinearMap.add_comp, hT f hf, hS f hf]
  smul_mem' c T hT f hf := by
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, hT f hf]

variable [IsAlgClosed k] [CharZero k]

/-- An SL intertwiner with a split SL-equivariant insertion is spanned by its
permutation translates; no determinant-character hypothesis is assumed. -/
theorem sl_intertwiner_mem_span_insertions (hn : 0 < n)
    (ι T : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k)
    (π : (⨂[k] _ : Fin p, Fin n → k) →ₗ[k] ⨂[k] _ : Fin q, Fin n → k)
    (hπι : π.comp ι = LinearMap.id)
    (hT : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      (PiTensorProduct.map (fun _ : Fin p ↦ f)).comp T =
        T.comp (PiTensorProduct.map (fun _ : Fin q ↦ f)))
    (hπ : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      π.comp (PiTensorProduct.map (fun _ : Fin p ↦ f)) =
        (PiTensorProduct.map (fun _ : Fin q ↦ f)).comp π) :
    T ∈ Submodule.span k (Set.range fun σ : Equiv.Perm (Fin p) ↦
      (TauCeti.permTensorAction k n p σ).comp ι) := by
  let : NeZero (p ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)⟩
  have hc : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      Commute (T.comp π) (PiTensorProduct.map (fun _ : Fin p ↦ f)) := by
    intro f hf
    change T.comp (π.comp (PiTensorProduct.map (fun _ : Fin p ↦ f))) =
      ((PiTensorProduct.map (fun _ : Fin p ↦ f)).comp T).comp π
    rw [hπ f hf, hT f hf, LinearMap.comp_assoc]
  have hm := tensor_commutant_mem_span (T.comp π)
    (tensor_commutant_of_det_one hn (T.comp π) hc)
  have hs := Submodule.mem_map_of_mem (f := LinearMap.lcomp k _ ι) hm
  rw [Submodule.map_span, ← Set.range_comp] at hs
  simpa only [Function.comp_def, LinearMap.lcomp_apply', LinearMap.comp_assoc, hπι,
    LinearMap.comp_id] using hs

/-- The dual split-map argument for negative tensor-degree difference. -/
theorem sl_intertwiner_mem_span_contractions (hn : 0 < n)
    (T π : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k)
    (ι : (⨂[k] _ : Fin p, Fin n → k) →ₗ[k] ⨂[k] _ : Fin q, Fin n → k)
    (hπι : π.comp ι = LinearMap.id)
    (hT : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      (PiTensorProduct.map (fun _ : Fin p ↦ f)).comp T =
        T.comp (PiTensorProduct.map (fun _ : Fin q ↦ f)))
    (hι : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      (PiTensorProduct.map (fun _ : Fin q ↦ f)).comp ι =
        ι.comp (PiTensorProduct.map (fun _ : Fin p ↦ f))) :
    T ∈ Submodule.span k (Set.range fun σ : Equiv.Perm (Fin q) ↦
      π.comp (TauCeti.permTensorAction k n q σ)) := by
  let : NeZero (q ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)⟩
  have hc : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      Commute (ι.comp T) (PiTensorProduct.map (fun _ : Fin q ↦ f)) := by
    intro f hf
    change ι.comp (T.comp (PiTensorProduct.map (fun _ : Fin q ↦ f))) =
      ((PiTensorProduct.map (fun _ : Fin q ↦ f)).comp ι).comp T
    rw [← hT f hf, hι f hf, LinearMap.comp_assoc]
  have hm := tensor_commutant_mem_span (ι.comp T)
    (tensor_commutant_of_det_one hn (ι.comp T) hc)
  have hs := Submodule.mem_map_of_mem (f := LinearMap.llcomp k _ _ _ π) hm
  rw [Submodule.map_span, ← Set.range_comp] at hs
  simpa only [Function.comp_def, LinearMap.llcomp_apply', ← LinearMap.comp_assoc, hπι,
    LinearMap.id_comp] using hs

/-- SL intertwiners are spanned by actual permutation translates of repeated
alternating-volume insertions when the degree difference is `n * m`. -/
theorem sl_tensor_spanning_insertions (hn : 0 < n) (m : ℕ)
    (T : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k]
      ⨂[k] _ : Fin (volumeTensorDegree n q m), Fin n → k)
    (hT : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m) ↦ f)).comp T =
        T.comp (PiTensorProduct.map (fun _ : Fin q ↦ f))) :
    T ∈ Submodule.span k
      (Set.range fun σ : Equiv.Perm (Fin (volumeTensorDegree n q m)) ↦
        (TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
          (repeatedVolumeInsertion k n q m)) := by
  apply sl_intertwiner_mem_span_insertions k n _ q hn _ T
    (repeatedVolumeContraction k n q m) (repeatedVolumeContraction_insertion k n q m) hT
  intro f hf
  refine LinearMap.ext fun x ↦ ?_
  simpa only [LinearMap.comp_apply, hf, one_pow, one_smul] using
    repeatedVolumeContraction_map k n q m f x

/-- The corresponding spanning result for negative degree difference uses actual
normalized determinant contractions after permutations. -/
theorem sl_tensor_spanning_contractions (hn : 0 < n) (m : ℕ)
    (T : (⨂[k] _ : Fin (volumeTensorDegree n p m), Fin n → k) →ₗ[k]
      ⨂[k] _ : Fin p, Fin n → k)
    (hT : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      (PiTensorProduct.map (fun _ : Fin p ↦ f)).comp T =
        T.comp (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n p m) ↦ f))) :
    T ∈ Submodule.span k
      (Set.range fun σ : Equiv.Perm (Fin (volumeTensorDegree n p m)) ↦
        (repeatedVolumeContraction k n p m).comp
          (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ)) := by
  apply sl_intertwiner_mem_span_contractions k n p _ hn T
    (repeatedVolumeContraction k n p m) (repeatedVolumeInsertion k n p m)
    (repeatedVolumeContraction_insertion k n p m) hT
  intro f hf
  refine LinearMap.ext fun x ↦ ?_
  simpa only [LinearMap.comp_apply, hf, one_pow, one_smul] using
    map_repeatedVolumeInsertion k n p m f x

/-- The full SL intertwiner space in nonnegative degree difference is the span
of permutation translates of the explicit repeated-volume insertion. -/
theorem tensorSLHom_eq_span_insertions (hn : 0 < n) (m : ℕ) :
    tensorSLHom k n (volumeTensorDegree n q m) q = Submodule.span k
      (Set.range fun σ : Equiv.Perm (Fin (volumeTensorDegree n q m)) ↦
        (TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
          (repeatedVolumeInsertion k n q m)) := by
  apply le_antisymm
  · exact fun T hT ↦ sl_tensor_spanning_insertions k n q hn m T hT
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    intro f hf
    have hι :
        (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m) ↦ f)).comp
            (repeatedVolumeInsertion k n q m) =
          (repeatedVolumeInsertion k n q m).comp
            (PiTensorProduct.map (fun _ : Fin q ↦ f)) := by
      refine LinearMap.ext fun x ↦ ?_
      simpa only [LinearMap.comp_apply, hf, one_pow, one_smul] using
        map_repeatedVolumeInsertion k n q m f x
    have hc := (PiTensorProduct.commute_reindexRepresentation_map k (Fin n → k)
      (Fin (volumeTensorDegree n q m)) σ f).eq
    rw [← TauCeti.permTensorAction_def] at hc
    change (TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
        (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m) ↦ f)) =
      (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n q m) ↦ f)).comp
        (TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ) at hc
    rw [← LinearMap.comp_assoc, ← hc, LinearMap.comp_assoc, hι, LinearMap.comp_assoc]

/-- The full SL intertwiner space in negative degree difference is the span of
explicit normalized contractions after tensor permutations. -/
theorem tensorSLHom_eq_span_contractions (hn : 0 < n) (m : ℕ) :
    tensorSLHom k n p (volumeTensorDegree n p m) = Submodule.span k
      (Set.range fun σ : Equiv.Perm (Fin (volumeTensorDegree n p m)) ↦
        (repeatedVolumeContraction k n p m).comp
          (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ)) := by
  apply le_antisymm
  · exact fun T hT ↦ sl_tensor_spanning_contractions k n p hn m T hT
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    intro f hf
    have hπ :
        (repeatedVolumeContraction k n p m).comp
            (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n p m) ↦ f)) =
          (PiTensorProduct.map (fun _ : Fin p ↦ f)).comp
            (repeatedVolumeContraction k n p m) := by
      refine LinearMap.ext fun x ↦ ?_
      simpa only [LinearMap.comp_apply, hf, one_pow, one_smul] using
        repeatedVolumeContraction_map k n p m f x
    have hc := (PiTensorProduct.commute_reindexRepresentation_map k (Fin n → k)
      (Fin (volumeTensorDegree n p m)) σ f).eq
    rw [← TauCeti.permTensorAction_def] at hc
    change (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ).comp
        (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n p m) ↦ f)) =
      (PiTensorProduct.map (fun _ : Fin (volumeTensorDegree n p m) ↦ f)).comp
        (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ) at hc
    rw [← LinearMap.comp_assoc, ← hπ, LinearMap.comp_assoc, ← hc, LinearMap.comp_assoc]

end Quiver.RepSpace.Spanning
