/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Fixed-character maps from split tensor-power insertions

## Main declarations

* `tensor_intertwiner_degree_balance`: the central scalar divisibility.
* `tensor_intertwiner_mem_span_insertions`: the nonnegative determinant-character argument.
* `tensor_intertwiner_mem_span_contractions`: the negative determinant-character argument.

These are the two split-map arguments in issue144-7594089647.md, worksheet A3.
They use the proved GL commutant theorem, not an FFT hypothesis. The insertion and
contraction maps, their splitting identity, and their equivariance are explicit
parameters. Constructing them from alternating volume tensors is a separate step.
Reference: SVdB arXiv:math/9907174v1, Section 2; the supplied Schur–Weyl blueprint.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct Nat

variable {k : Type*} [Field k]

private theorem comp_right_mem_span {V W I : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (S : I → Module.End k W) (L : V →ₗ[k] W)
    {F : Module.End k W} (hF : F ∈ Submodule.span k (Set.range S)) :
    F.comp L ∈ Submodule.span k (Set.range fun i ↦ (S i).comp L) := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.lcomp k W L) hF
  rwa [Submodule.map_span, ← Set.range_comp] at h

private theorem comp_left_mem_span {V W I : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (S : I → Module.End k V) (L : V →ₗ[k] W)
    {F : Module.End k V} (hF : F ∈ Submodule.span k (Set.range S)) :
    L.comp F ∈ Submodule.span k (Set.range fun i ↦ L.comp (S i)) := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.llcomp k V V W L) hF
  rwa [Submodule.map_span, ← Set.range_comp] at h

variable {n p q : ℕ}

/-- A common scalar in all tensor factors contributes its tensor-degree power. -/
theorem tensorPower_map_smul (c : k) (f : (Fin n → k) →ₗ[k] Fin n → k) :
    PiTensorProduct.map (fun _ : Fin p ↦ c • f) =
      c ^ p • PiTensorProduct.map (fun _ : Fin p ↦ f) := by
  simpa only [PiTensorProduct.mapMultilinear_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, RingHom.id_apply] using
    (PiTensorProduct.mapMultilinear k (fun _ : Fin p ↦ Fin n → k)
      (fun _ : Fin p ↦ Fin n → k)).map_smul_univ (fun _ ↦ c) (fun _ ↦ f)

/-- Over an algebraically closed field, the tensor commutant of determinant-one
endomorphisms already commutes with the full general linear group. -/
theorem tensor_commutant_of_det_one [IsAlgClosed k] (hn : 0 < n)
    (F : Module.End k (⨂[k] _ : Fin p, Fin n → k))
    (hF : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      Commute F (PiTensorProduct.map (fun _ : Fin p ↦ f))) :
    ∀ g : Matrix.GeneralLinearGroup (Fin n) k,
      Commute F (TauCeti.tensorPowerRep k n p g) := by
  intro g
  let f : (Fin n → k) →ₗ[k] Fin n → k := Matrix.GeneralLinearGroup.toLin g
  have hf : LinearMap.det f ≠ 0 :=
    (LinearMap.isUnit_det f (Matrix.GeneralLinearGroup.toLin g).isUnit).ne_zero
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det f) hn
  have ht0 : t ≠ 0 := by
    intro ht0
    apply hf
    rw [← ht, ht0, zero_pow hn.ne']
  have hd : LinearMap.det (t⁻¹ • f) = 1 := by
    rw [LinearMap.det_smul, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, inv_pow, ht, inv_mul_cancel₀ hf]
  have hc := hF (t⁻¹ • f) hd
  have he : f = t • (t⁻¹ • f) := by simp [smul_smul, ht0]
  rw [TauCeti.tensorPowerRep, Representation.tensorPower_apply, TauCeti.stdRep_apply,
    ← Matrix.GeneralLinearGroup.coe_toLin]
  change Commute F (PiTensorProduct.map (fun _ : Fin p ↦ f))
  rw [he, tensorPower_map_smul]
  exact hc.smul_right (t ^ p)

/-- A nonzero SL-intertwiner has tensor-degree difference divisible by the
standard dimension. This is the central scalar balance needed for mixed tensors. -/
theorem tensor_intertwiner_degree_balance [IsAlgClosed k] [CharZero k] (hn : 0 < n)
    (T : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k)
    (hT0 : T ≠ 0)
    (hT : ∀ f : (Fin n → k) →ₗ[k] Fin n → k, LinearMap.det f = 1 →
      (PiTensorProduct.map (fun _ : Fin p ↦ f)).comp T =
        T.comp (PiTensorProduct.map (fun _ : Fin q ↦ f))) :
    (n : ℤ) ∣ (p : ℤ) - (q : ℤ) := by
  let : NeZero (n : k) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  have hd : LinearMap.det (ζ • (LinearMap.id : (Fin n → k) →ₗ[k] Fin n → k)) = 1 := by
    simp only [LinearMap.det_smul, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, LinearMap.det_id, hζ.pow_eq_one, mul_one]
  have he := hT (ζ • LinearMap.id) hd
  have hp : ζ ^ p = ζ ^ q := by
    apply smul_left_injective k hT0
    simpa only [tensorPower_map_smul, PiTensorProduct.map_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id] using he
  let u : kˣ := (hζ.isUnit hn.ne').unit
  have hu : IsPrimitiveRoot u n := IsPrimitiveRoot.isUnit_unit hn.ne' hζ
  have hup : u ^ p = u ^ q := by
    apply Units.ext
    simpa only [u, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using hp
  apply (hu.zpow_eq_one_iff_dvd _).mp
  rw [zpow_sub, zpow_natCast, zpow_natCast, hup, mul_inv_cancel]

variable [Infinite k]

/-- The proved GL commutant theorem, expressed as a linear span. -/
theorem tensor_commutant_mem_span [NeZero (p ! : k)]
    (F : Module.End k (⨂[k] _ : Fin p, Fin n → k))
    (hF : ∀ g : Matrix.GeneralLinearGroup (Fin n) k,
      Commute F (TauCeti.tensorPowerRep k n p g)) :
    F ∈ Submodule.span k (Set.range (TauCeti.permTensorAction k n p)) := by
  have h := (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep F).mpr hF
  rw [TauCeti.permTensorActionAlgHom_def] at h
  change F ∈ Subalgebra.toSubmodule (TauCeti.permTensorAction k n p).asAlgebraHom.range at h
  rwa [Representation.toSubmodule_range_asAlgebraHom] at h

/-- A split insertion turns the commutant theorem into fixed-character spanning.
The scalar family is normally a nonnegative power of the determinant. -/
theorem tensor_intertwiner_mem_span_insertions [NeZero (p ! : k)]
    (χ : Matrix.GeneralLinearGroup (Fin n) k → k)
    (ι T : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k)
    (π : (⨂[k] _ : Fin p, Fin n → k) →ₗ[k] ⨂[k] _ : Fin q, Fin n → k)
    (hπι : π.comp ι = LinearMap.id)
    (hT : ∀ g, (TauCeti.tensorPowerRep k n p g).comp T =
      χ g • T.comp (TauCeti.tensorPowerRep k n q g))
    (hπ : ∀ g, π.comp (TauCeti.tensorPowerRep k n p g) =
      χ g • (TauCeti.tensorPowerRep k n q g).comp π) :
    T ∈ Submodule.span k (Set.range fun σ : Equiv.Perm (Fin p) ↦
      (TauCeti.permTensorAction k n p σ).comp ι) := by
  have hc : ∀ g, Commute (T.comp π) (TauCeti.tensorPowerRep k n p g) := by
    intro g
    change T.comp (π.comp (TauCeti.tensorPowerRep k n p g)) =
      ((TauCeti.tensorPowerRep k n p g).comp T).comp π
    rw [hπ g, hT g, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_assoc]
  have hm := comp_right_mem_span (TauCeti.permTensorAction k n p) ι
    (tensor_commutant_mem_span (T.comp π) hc)
  simpa only [LinearMap.comp_assoc, hπι, LinearMap.comp_id] using hm

/-- A split contraction treats a negative determinant exponent without identifying
vectors with covectors by a basis pairing. -/
theorem tensor_intertwiner_mem_span_contractions [NeZero (q ! : k)]
    (χ : Matrix.GeneralLinearGroup (Fin n) k → k)
    (T π : (⨂[k] _ : Fin q, Fin n → k) →ₗ[k] ⨂[k] _ : Fin p, Fin n → k)
    (ι : (⨂[k] _ : Fin p, Fin n → k) →ₗ[k] ⨂[k] _ : Fin q, Fin n → k)
    (hπι : π.comp ι = LinearMap.id)
    (hT : ∀ g, T.comp (TauCeti.tensorPowerRep k n q g) =
      χ g • (TauCeti.tensorPowerRep k n p g).comp T)
    (hι : ∀ g, (TauCeti.tensorPowerRep k n q g).comp ι =
      χ g • ι.comp (TauCeti.tensorPowerRep k n p g)) :
    T ∈ Submodule.span k (Set.range fun σ : Equiv.Perm (Fin q) ↦
      π.comp (TauCeti.permTensorAction k n q σ)) := by
  have hc : ∀ g, Commute (ι.comp T) (TauCeti.tensorPowerRep k n q g) := by
    intro g
    change ι.comp (T.comp (TauCeti.tensorPowerRep k n q g)) =
      ((TauCeti.tensorPowerRep k n q g).comp ι).comp T
    rw [hT g, hι g, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_assoc]
  have hm := comp_left_mem_span (TauCeti.permTensorAction k n q) π
    (tensor_commutant_mem_span (ι.comp T) hc)
  simpa only [← LinearMap.comp_assoc, hπι, LinearMap.id_comp] using hm

end Quiver.RepSpace.Spanning
