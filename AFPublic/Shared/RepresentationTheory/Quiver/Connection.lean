/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-!
# Connections and the derivative of a linear map

A connection differentiates vectors by a prescribed derivation on the scalar
field. Commuting linear maps induce connections on their kernels and cokernels.
-/

public section

namespace Quiver.RepSpace

variable {k : Type} [Field k]

/-- An additive map on a vector space satisfying the scalar Leibniz rule. -/
structure Connection (δ : Derivation ℤ k k) (V : Type) [AddCommGroup V] [Module k V]
    extends V →+ V where
  leibniz (t : k) (x : V) : toFun (t • x) = δ t • x + t • toFun x

namespace Connection

variable {δ δ' : Derivation ℤ k k}
variable {V W U : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

instance : FunLike (Connection δ V) V V where
  coe d := d.toFun
  coe_injective d e h := by
    cases d
    cases e
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (Connection δ V) V V where
  map_zero d := d.map_zero'
  map_add d := d.map_add'

protected theorem map_zero (d : Connection δ V) : d 0 = 0 := map_zero d

protected theorem map_add (d : Connection δ V) (x y : V) : d (x + y) = d x + d y :=
  map_add d x y

@[simp]
theorem leibniz_apply (d : Connection δ V) (t : k) (x : V) :
    d (t • x) = δ t • x + t • d x := d.leibniz t x

/-- Adding connections adds their scalar derivations. -/
def add (d : Connection δ V) (e : Connection δ' V) : Connection (δ + δ') V where
  toAddMonoidHom := d.toAddMonoidHom + e.toAddMonoidHom
  leibniz t x := by
    change d (t • x) + e (t • x) = (δ t + δ' t) • x + t • (d x + e x)
    rw [d.leibniz_apply, e.leibniz_apply, add_smul, smul_add, add_add_add_comm]

@[simp]
theorem add_apply (d : Connection δ V) (e : Connection δ' V) (x : V) :
    d.add e x = d x + e x := by rfl

/-- Scaling a connection scales its scalar derivation. -/
def smul (d : Connection δ V) (a : k) : Connection (a • δ) V where
  toAddMonoidHom := a • d.toAddMonoidHom
  leibniz t x := by
    change a • d (t • x) = (a * δ t) • x + t • (a • d x)
    rw [d.leibniz_apply, smul_add, smul_smul a, smul_comm a t]

@[simp]
theorem smul_apply (d : Connection δ V) (a : k) (x : V) :
    d.smul a x = a • d x := by rfl

/-- A linear endomorphism is a connection over the zero derivation. -/
def ofLinear (f : V →ₗ[k] V) : Connection (0 : Derivation ℤ k k) V where
  toAddMonoidHom := f.toAddMonoidHom
  leibniz t x := by
    change f (t • x) = (0 : k) • x + t • f x
    simp

@[simp]
theorem ofLinear_apply (f : V →ₗ[k] V) (x : V) : ofLinear f x = f x := by rfl

/-- The derivative of a linear map is linear when the two connections use the
same scalar derivation. -/
def diff (d : Connection δ V) (e : Connection δ W) (f : V →ₗ[k] W) : V →ₗ[k] W where
  toFun x := e (f x) - f (d x)
  map_add' x y := by
    simp only [map_add]
    abel
  map_smul' t x := by
    simp only [map_smul, e.leibniz_apply, d.leibniz_apply, map_add, smul_sub, RingHom.id_apply]
    abel

@[simp]
theorem diff_apply (d : Connection δ V) (e : Connection δ W) (f : V →ₗ[k] W) (x : V) :
    d.diff e f x = e (f x) - f (d x) := by rfl

/-- The derivative satisfies a product rule for composition. -/
theorem diff_comp (d : Connection δ V) (e : Connection δ W) (c : Connection δ U)
    (f : V →ₗ[k] W) (g : W →ₗ[k] U) :
    d.diff c (g.comp f) = (e.diff c g).comp f + g.comp (d.diff e f) := by
  ext x
  simp only [diff_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  abel

theorem diff_eq_zero_iff (d : Connection δ V) (e : Connection δ W) (f : V →ₗ[k] W) :
    d.diff e f = 0 ↔ ∀ x, e (f x) = f (d x) := by
  rw [LinearMap.ext_iff]
  simp only [diff_apply, LinearMap.zero_apply, sub_eq_zero]

/-- A linear map commuting with the connections has a connection on its kernel. -/
def onKer (d : Connection δ V) (e : Connection δ W) (f : V →ₗ[k] W)
    (h : d.diff e f = 0) : Connection δ (LinearMap.ker f) where
  toFun x := ⟨d x, by
    apply LinearMap.mem_ker.mpr
    rw [← (diff_eq_zero_iff d e f).mp h x, LinearMap.mem_ker.mp x.property, map_zero]⟩
  map_zero' := by
    exact Subtype.ext (map_zero d)
  map_add' x y := by
    exact Subtype.ext (map_add d _ _)
  leibniz t x := by
    exact Subtype.ext (d.leibniz t x)

@[simp]
theorem onKer_apply (d : Connection δ V) (e : Connection δ W) (f : V →ₗ[k] W)
    (h : d.diff e f = 0) (x : LinearMap.ker f) : (d.onKer e f h x : V) = d x := by rfl

/-- A linear map commuting with the connections has a connection on its cokernel. -/
def onCoker (d : Connection δ V) (e : Connection δ W) (f : V →ₗ[k] W)
    (h : d.diff e f = 0) : Connection δ (W ⧸ LinearMap.range f) := by
  let J := LinearMap.range f
  let E : W ⧸ J →+ W ⧸ J :=
    QuotientAddGroup.lift J.toAddSubgroup (J.mkQ.toAddMonoidHom.comp e.toAddMonoidHom) (by
      intro w hw
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hw
      change J.mkQ (e (f x)) = 0
      rw [(diff_eq_zero_iff d e f).mp h x]
      exact (Submodule.Quotient.mk_eq_zero J).mpr (LinearMap.mem_range_self f (d x)))
  refine ⟨E, ?_⟩
  intro t x
  obtain ⟨w, rfl⟩ := J.mkQ_surjective x
  change E (t • J.mkQ w) = δ t • J.mkQ w + t • E (J.mkQ w)
  rw [← map_smul J.mkQ]
  change J.mkQ (e (t • w)) = δ t • J.mkQ w + t • J.mkQ (e w)
  rw [e.leibniz_apply, map_add, map_smul, map_smul]

@[simp]
theorem onCoker_mkQ (d : Connection δ V) (e : Connection δ W) (f : V →ₗ[k] W)
    (h : d.diff e f = 0) (x : W) :
    d.onCoker e f h ((LinearMap.range f).mkQ x) = (LinearMap.range f).mkQ (e x) := by rfl

end Connection

end Quiver.RepSpace
