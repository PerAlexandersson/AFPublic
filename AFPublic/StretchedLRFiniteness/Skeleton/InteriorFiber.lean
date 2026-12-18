/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorGraph
public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorPoint
public import AFPublic.StretchedLRFiniteness.Skeleton.GeometricRelation
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorRank
import AFPublic.Shared.RingTheory.MvPolynomial.PencilSpan
import AFPublic.Shared.RingTheory.MvPolynomial.FiberPencil
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphSections
import AFPublic.Shared.RingTheory.MvPolynomial.SeparatedDerivatives
import AFPublic.Shared.RingTheory.MvPolynomial.FiberDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Degree in the target extension variables of an interior component

On the generic marked chart we recover the unique determinant relation
over the common constants of the graph motions. Differentiating this
relation bounds the degree of the primitive target sections.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace AlgebraicGeometry

variable {Q : FiniteAcyclicQuiver} {a b c s : Q.Vertex → ℕ} {n : ℕ} {ε : Type} [Finite ε]

local notation "A" => MvPolynomial (FreeGraphVar ε b c) ℂ
local notation "F" => FractionRing A
local notation "P" => MvPolynomial (AIdx c b) F
local notation "Ω" => FractionRing P
local notation "ρ" => algebraMap P Ω
local notation "φ" => (RingHom.comp ρ (C : F →+* P))
local notation "y" => chartMap (freeGraphPoint ℂ ε b c)

private theorem map_pair {K L σ : Type} [Field K] [Field L] (e : K →+* L)
    {f g : MvPolynomial σ K} (h : LinearIndependent K ![f, g]) :
    LinearIndependent L ![MvPolynomial.map e f, MvPolynomial.map e g] := by
  let : Algebra K L := e.toAlgebra
  have he : ![MvPolynomial.map e f, MvPolynomial.map e g] =
      (fun i ↦ MvPolynomial.map (algebraMap K L) (![f, g] i)) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact linearIndependent_map_algebraMap _ h

set_option maxHeartbeats 600000 in
-- The comparison uses three nested function fields and the common constants.
private theorem fiber_degree
    (hp : Pair.IsReduced ⟨Q, s, b + c⟩) (hExt : genericExt b c ℂ = 0)
    (τ : AIdx s (b + c) ≃ VIdx s (b + c))
    (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ s (eulerWeightRight (b + c))))
    (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (b + c) (eulerWeightLeft s)))
    (he : determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val)
    (hir : Irreducible (atGeometricGenericTarget (determinantPolynomial τ)))
    (x : RepVar s → F) (j : RepVar s)
    (hx : AlgebraicIndependent ℂ
      (Sum.elim (fun i : {i : RepVar s // i ≠ j} ↦ φ (x i)) y))
    (hz : aeval (Sum.elim (φ ∘ x) y) (determinantPolynomial τ) = 0) :
    ∀ i, (chartExtensionRestriction ℂ b c (E i).val).totalDegree ≤ n * n ∧
      ∀ (L : Type) [Field L] (d : ChartDiagonalField ℂ b c →+* L),
        Module.finrank L (rowSpan (extensionBasisValues E d)) = 2 →
        (chartExtensionRestriction ℂ b c (E i).val).totalDegree ≤ 1 := by
  let V := semiInvariants ℂ (b + c) (eulerWeightLeft s)
  have hV : V ≠ ⊥ := by
    intro h0
    exact E.ne_zero 0 (Subtype.ext (show (E 0).val = 0 from h0.le (E 0).property))
  obtain ⟨W, hw, hg, ht, m, hm⟩ := freeGraphSections_with_map ε _ hExt hV hp.2.2.2.2.2.2.2.1
  obtain ⟨δ, D, hd, hZ, hfix, hli⟩ := interior_graph_derivations _ hExt hx
  let K := Derivation.commonConstants D
  have hy : AlgebraicIndependent ℂ y := hx.comp Sum.inr Sum.inr_injective
  obtain ⟨v, hv, hl⟩ := Derivation.algebraicIndependent_commonConstants_lift D y hy hfix
  let w := fun i ↦ W (E i).val
  let u := fun i ↦ aeval x (B i).val
  have hw' (i) : ρ (w i) = algebraMap K Ω (aeval v (E i).val) := by
    rw [map_aeval, ← IsScalarTower.algebraMap_eq ℂ K Ω, funext hl]
    exact hw _ (E i).property
  have hu (i) : φ (u i) = aeval (φ ∘ x) (B i).val := by
    have hφ : φ = algebraMap F Ω := by
      ext r
      exact (IsScalarTower.algebraMap_apply F P Ω r).symm
    unfold u
    rw [hφ, map_aeval, ← IsScalarTower.algebraMap_eq ℂ F Ω]
    rfl
  have hne (i) : w i ≠ 0 := by
    intro h0
    have he0 := hw (E i).val (E i).property
    rw [show W (E i).val = 0 from h0, map_zero] at he0
    exact E.ne_zero i (Subtype.ext (hy.eq_zero_of_aeval_eq_zero _ he0.symm))
  rw [he] at hz
  simp only [map_sum, map_mul, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr] at hz
  have heq : ∑ i, C (u i) * w i = 0 := by
    apply IsFractionRing.injective P Ω
    rw [map_sum, map_zero]
    simp only [map_mul]
    change ∑ i, φ (u i) * ρ (W (E i).val) = 0
    simp_rw [hu, fun i ↦ hw _ (E i).property]
    exact hz
  have hi : FiberIndependent ℂ u w := by
    refine ⟨δ, D, hd, hZ, ?_, ?_⟩
    · intro t i
      rw [hw']
      exact (Derivation.mem_commonConstants D _).mp (aeval v (E i).val).property t
    intro r hr hr0
    let d : Fin n → K := fun i ↦ ⟨r i, fun t ↦ hr t i⟩
    have hz' : ∑ i, algebraMap K Ω (aeval v (E i).val) * aeval (φ ∘ x) (B i).val = 0 := by
      simp_rw [← hw', ← hu]
      have h := congrArg ρ heq
      simp only [map_sum, map_mul, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
      exact mul_comm _ _
    have hr' : ∑ i, aeval (φ ∘ x) (B i.succ).val * algebraMap K Ω (d i) = 0 := by
      simp_rw [← hu]
      exact hr0
    have hd0 := independent_tail_on_geometric_fiber τ B E he hir v hv (φ ∘ x) j hli hz' d hr'
    exact fun i ↦ congrArg Subtype.val (hd0 i)
  have hprim (d : P) (h : ∀ i, d ∣ w i) : IsUnit d := by
    apply hg
    intro f hf
    have ha := congrArg V.subtype (E.sum_repr ⟨f, hf⟩)
    rw [map_sum] at ha
    change d ∣ W (V.subtype ⟨f, hf⟩)
    rw [← ha, map_sum]
    apply Finset.dvd_sum
    intro i _
    rw [map_smul, smul_eq_C_mul, map_mul, Submodule.subtype_apply]
    exact dvd_mul_of_dvd_right (h i) _
  intro i
  rw [← ht]
  refine ⟨hi.totalDegree_le (hne 0) hprim heq i, ?_⟩
  intro L _ d hr
  let v := fun l ↦ chartExtensionRestriction ℂ b c (E l).val
  have hm' (l) : w l = MvPolynomial.map m (v l) := hm _
  have hv0 : v 0 ≠ 0 := fun h ↦ hne 0 (by rw [hm', h, map_zero])
  obtain ⟨l, hl, hs⟩ := exists_pencil_of_eval_rank d v hv0 hr
  have hl' : LinearIndependent F ![w 0, w l] := by
    rw [hm', hm' l]
    exact map_pair m hl
  refine hi.totalDegree_le_one hprim heq hl' ?_ i
  intro u
  obtain ⟨p, q, hu⟩ := hs u
  refine ⟨m p, m q, ?_⟩
  rw [hm', hu, map_add, map_mul, map_mul, map_C, map_C, hm' 0, hm' l]

/-- Degree of every target basis section on an irreducible rank chart. -/
theorem degree_control_on_rank_chart
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hExt : genericExt b c ℂ = 0)
    (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (a + b) (eulerWeightRight (b + c))))
    (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (b + c) (eulerWeightLeft (a + b))))
    (he : determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val)
    (hir : Irreducible (determinantPolynomial τ))
    {f : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ}
    (hf : Irreducible f) (hm : JointMixed f) (hd : f ∣ determinantPolynomial τ)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x f = 0}) :
    ∀ i, (chartExtensionRestriction ℂ b c (E i).val).totalDegree ≤ n * n ∧
      ∀ (L : Type) [Field L] (d : ChartDiagonalField ℂ b c →+* L),
        Module.finrank L (rowSpan (extensionBasisValues E d)) = 2 →
        (chartExtensionRestriction ℂ b c (E i).val).totalDegree ≤ 1 := by
  obtain ⟨x, z, hz, heq⟩ := exists_interior_coordinates ℂ a b c
  have hh := marked_aeval_eq_zero_iff hf hcl hz
  simp only [heq] at hh
  obtain ⟨j, hj⟩ := independent_complement_of_mixed_kernel hf.ne_zero hm
    (fun g ↦ (hh g).mp)
  exact fiber_degree (ε := InteriorExtra a b) hp hExt τ B E he
    (geometric_determinant_irreducible τ hp.2.1 hp.2.2.2.2.1 hir)
    x j hj ((hh _).mpr hd)

/-- Degree of every target basis section on an irreducible rank chart. -/
theorem totalDegree_le_on_rank_chart
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hExt : genericExt b c ℂ = 0)
    (τ : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (B : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (a + b) (eulerWeightRight (b + c))))
    (E : Module.Basis (Fin (n + 1)) ℂ (semiInvariants ℂ (b + c) (eulerWeightLeft (a + b))))
    (he : determinantPolynomial τ = ∑ i, rename Sum.inl (B i).val * rename Sum.inr (E i).val)
    (hir : Irreducible (determinantPolynomial τ))
    {f : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ}
    (hf : Irreducible f) (hm : JointMixed f) (hd : f ∣ determinantPolynomial τ)
    (hcl : @closure _ (affineZariskiTopology ℂ _)
      (rankLocus (k := ℂ) (a + b) (b + c) b) = {x | eval x f = 0}) :
    ∀ i, (chartExtensionRestriction ℂ b c (E i).val).totalDegree ≤ n * n := by
  intro i
  exact (degree_control_on_rank_chart hp hExt τ B E he hir hf hm hd hcl i).1

end StretchedLRFiniteness.Skeleton
