/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.SpecializedSolutions
import AFPublic.Shared.RingTheory.MvPolynomial.NoSimplePole
import AFPublic.Shared.FieldTheory.OrbitResidues
import Mathlib.Tactic

/-!
# Isolating a branch transposition by Galois sums

For `factors-proposition-3` suppose all embeddings have integral graph
coordinates at a single place over the critical divisor. The even
ramification index rules out simple poles of base functions. Applied
to Galois sums, this forces two ordered tuples to have the same
specialization and different leading terms.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace IntermediateField

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ}

local notation "R₀" => MvPolynomial (ChartVar s t) ℂ
local notation "L" => SolutionField s t
local notation "F" => AmbientField s t
local notation "η" => algebraMap R₀ L
local notation "P" => chartPoly s t ℂ

private theorem integral_embedding_properties {N : Type} [Field N] [Algebra F N]
    (A : Subring N) (p : (L →ₐ[F] N) → (R₀ →+* A))
    (h : ∀ i u, (p i u : N) = i (η u)) :
    Function.Injective p ∧ (∀ i j z, p i (C z) = p j (C z)) ∧
      ∀ i j a, p i (P a) = p j (P a) := by
  have he (i j : L →ₐ[F] N) (z : L) (hz : z ∈ F) : i z = j z :=
    (i.commutes ⟨z, hz⟩).trans (j.commutes ⟨z, hz⟩).symm
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply AlgHom.ext
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R₀ z
    rw [map_div₀, map_div₀, ← h, ← h, ← h, ← h, hij]
  · intro i j z
    apply Subtype.ext
    rw [h, h]
    apply he
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ R₀ L]
    exact (AmbientField s t).algebraMap_mem z
  · intro i j a
    apply Subtype.ext
    rw [h, h]
    apply he
    exact IntermediateField.subset_adjoin ℂ _ ⟨a, (congrFun chartPoly_generic_image a).symm⟩

private theorem base_value (b : F) :
    ∃ v w : MvPolynomial (RepVar (s + t)) ℂ,
      b.val = η (aeval P v) / η (aeval P w) := by
  obtain ⟨v, w, hw⟩ :=
    (mem_adjoin_range_iff ℂ (chartMap (solutionPoint s t)) b.val).mp b.property
  have hh : (aeval (R := ℂ) (chartMap (solutionPoint s t))).toRingHom =
      (η).comp (aeval (R := ℂ) P).toRingHom := by
    apply ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, RingHom.comp_apply]
      exact IsScalarTower.algebraMap_apply ℂ R₀ L c
    · intro i
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X, RingHom.comp_apply]
      exact (congrFun chartPoly_generic_image i).symm
  refine ⟨v, w, hw.trans ?_⟩
  exact congrArg₂ (· / ·) (RingHom.congr_fun hh v) (RingHom.congr_fun hh w)

/-- A nontrivial automorphism of the two branches with the specialized
tuple fixed gives full symmetric monodromy. -/
theorem symmetric_of_residue_collision {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (A : Subring N) (ht : ∀ a b : A, a ∣ b ∨ b ∣ a)
    {K : Type} [Field K] [CharZero K] (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (p : (L →ₐ[F] N) → (R₀ →+* A)) (h : ∀ i u, (p i u : N) = i (η u))
    (x : L →ₐ[F] N) (hd : ∀ u, r (p x u) = 0 ↔ criticalEquation ι ∣ u)
    (g : Gal(N/F)) (hm : g.toAlgHom.comp x ≠ x)
    (hr : ∀ i f, r (p (g.toAlgHom.comp i) f) = r (p i f)) :
    Function.Surjective (IsGalois.embeddingPerm F L N) := by
  classical
  let _ : DecidableEq (L →ₐ[F] N) := Classical.typeDecidableEq _
  obtain ⟨hi, hs, he⟩ := integral_embedding_properties A p h
  have hn : p x (criticalEquation ι) ≠ 0 := by
    intro hz
    have hh := h x (criticalEquation ι)
    rw [hz, Subring.coe_zero, eq_comm, map_eq_zero_iff x x.injective,
      map_eq_zero_iff _ (IsFractionRing.injective R₀ L)] at hh
    exact (irreducible_criticalEquation ι hir).ne_zero hh
  have hσ := isSwap_of_same_residues hp ι hir ht r hu p hi hs he x hn hd
    (IsGalois.embeddingPerm F L N g) hm hr
  have hx := (hd _).mpr (dvd_refl (criticalEquation ι))
  obtain ⟨c, hc, hq⟩ := residue_ratio_of_critical hp ι hir ht r hu p hi hs he x hd hm
    ((hr x _).trans hx) hx
  exact symmetric_of_critical_swap hp ι hir x g hσ A r (p x) (p (g.toAlgHom.comp x))
    (h x) (h _) (hr x) hd c (by rw [hc]; norm_num) hq

/-- The critical equation gives a weight which separates one branch
from its conjugate by a Galois sum. -/
private theorem branch_weights {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (A : Subring N) (ht : ∀ a b : A, a ∣ b ∨ b ∣ a)
    {K : Type} [Field K] [CharZero K] (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (p : (L →ₐ[F] N) → (R₀ →+* A)) (h : ∀ i u, (p i u : N) = i (η u))
    (x : L →ₐ[F] N) (hd : ∀ u, r (p x u) = 0 ↔ criticalEquation ι ∣ u) :
    ∃ (d : N) (w : Gal(N/F) → A), d ≠ 0 ∧
      (∀ a : A, ∀ b : F, (a : N) = d * algebraMap F N b → r a = 0) ∧
      (∀ g, (w g : N) = d / g d) ∧
      ∀ g, r (w g) ≠ 1 → g.toAlgHom.comp x ≠ x := by
  let D := criticalEquation ι
  let d := x (η D)
  have hD : Irreducible D := irreducible_criticalEquation ι hir
  have hn : d ≠ 0 := by
    unfold d
    rw [ne_eq, map_eq_zero_iff x x.injective, map_eq_zero_iff _ (IsFractionRing.injective R₀ L)]
    exact hD.ne_zero
  have hx : p x D ≠ 0 := by
    intro hz
    exact hn ((h x D).symm.trans (congrArg Subtype.val hz))
  have hbase (a : A) (b : F) (ha : (a : N) = d * algebraMap F N b) : r a = 0 := by
    obtain ⟨v, w, hb⟩ := base_value b
    obtain ⟨g, hg, hc, h₂, _⟩ := critical_divisor_double ι hp hir
    apply residue_eq_zero_of_double_factor P hD hg hc h₂ A r (p x) hx hd a v w
    have hh : x b.val = algebraMap F N b := x.commutes b
    rw [hb, map_div₀] at hh
    rw [h, h, h, hh]
    exact ha
  obtain ⟨hi, hs, he⟩ := integral_embedding_properties A p h
  have hdiv (g : Gal(N/F)) : p (g.toAlgHom.comp x) D ∣ p x D :=
    critical_ratio_integral hp ι hir ht r hu p hi hs he x hd _
  choose w hw using hdiv
  have hweight (g : Gal(N/F)) : (w g : N) = d / g d := by
    apply (eq_div_iff ((map_ne_zero_iff g g.injective).mpr hn)).mpr
    have hh := congrArg Subtype.val (hw g)
    rw [Subring.coe_mul, h, h] at hh
    exact (mul_comm _ _).trans hh.symm
  refine ⟨d, w, hn, hbase, hweight, ?_⟩
  intro g hdiff heq
  have hh : g d = d := DFunLike.congr_fun heq (η D)
  have hw1 : w g = 1 := Subtype.ext ((hweight g).trans (by rw [hh, div_self hn]; rfl))
  exact hdiff (by rw [hw1, map_one])

/-- A common integral graph chart over the generic critical point
suffices for symmetric monodromy. The branch swap is obtained from
Galois sums, with no hypothesis on the inertia group. -/
theorem collision_and_symmetry {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (A : Subring N) (ht : ∀ a b : A, a ∣ b ∨ b ∣ a)
    {K : Type} [Field K] [CharZero K] (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (p : (L →ₐ[F] N) → (R₀ →+* A)) (h : ∀ i u, (p i u : N) = i (η u))
    (x : L →ₐ[F] N) (hd : ∀ u, r (p x u) = 0 ↔ criticalEquation ι ∣ u) :
    (∃ y, y ≠ x ∧ ∀ u, r (p y u) = r (p x u)) ∧
    Function.Surjective (IsGalois.embeddingPerm F L N) := by
  classical
  obtain ⟨d, w, hn, hbase, hweight, hmove⟩ := branch_weights hp ι hir A ht r hu p h x hd
  let z (g : Gal(N/F)) (i : (L →ₐ[F] N) × R₀) := p (g.toAlgHom.comp i.1) i.2
  have hz (g : Gal(N/F)) (i) : (z g i : N) = g (z 1 i : N) := by
    unfold z
    rw [h, h]
    rfl
  obtain ⟨g, hfixed, hdiff⟩ := IsGalois.exists_residue_collision A r d hn hbase w hweight z hz
  have hm := hmove g hdiff
  refine ⟨⟨_, hm, fun u ↦ hfixed (x, u)⟩, ?_⟩
  exact symmetric_of_residue_collision hp ι hir A ht r hu p h x hd g hm
    (fun i f ↦ hfixed (i, f))

/-- A common integral graph chart over the generic critical point
suffices for symmetric monodromy. The branch swap is obtained from
Galois sums, with no hypothesis on the inertia group. -/
theorem symmetric_of_integral_graphs {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (A : Subring N) (ht : ∀ a b : A, a ∣ b ∨ b ∣ a)
    {K : Type} [Field K] [CharZero K] (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (p : (L →ₐ[F] N) → (R₀ →+* A)) (h : ∀ i u, (p i u : N) = i (η u))
    (x : L →ₐ[F] N) (hd : ∀ u, r (p x u) = 0 ↔ criticalEquation ι ∣ u) :
    Function.Surjective (IsGalois.embeddingPerm F L N) := by
  exact (collision_and_symmetry hp ι hir A ht r hu p h x hd).2

/-- One branch swap preserves residues of arbitrary integral elements
with integral image. At a fixed label its place is trivial on the
polynomial ring in the diagonal entries. -/
theorem inertia_branch_swap {N : Type} [Field N] [Algebra F N]
    [FiniteDimensional F N] [IsGalois F N] [DecidableEq (L →ₐ[F] N)]
    (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (A : Subring N) (ht : ∀ a b : A, a ∣ b ∨ b ∣ a)
    {K : Type} [Field K] [CharZero K] (r : A →+* K) (hu : ∀ a, r a ≠ 0 → IsUnit a)
    (hv : ∀ z : N, z ∈ A ∨ z⁻¹ ∈ A)
    (p : (L →ₐ[F] N) → (R₀ →+* A)) (h : ∀ i u, (p i u : N) = i (η u))
    (x : L →ₐ[F] N) (hd : ∀ u, r (p x u) = 0 ↔ criticalEquation ι ∣ u) :
    ∃ g : Gal(N/F), (IsGalois.embeddingPerm F L N g).IsSwap ∧
      (∀ a b : A, g (a : N) = (b : N) → r b = r a) ∧
      ∀ i, IsGalois.embeddingPerm F L N g i = i →
        ∀ f : MvPolynomial (RepVar s ⊕ RepVar t) ℂ, f ≠ 0 →
          r (p i (rename Sum.inr (rename diagonalEntry f))) ≠ 0 := by
  obtain ⟨d, w, hn, hbase, hw, hmove⟩ := branch_weights hp ι hir A ht r hu p h x hd
  obtain ⟨g, hg, hdiff⟩ := IsGalois.exists_inertia_collision A r d hn hbase w hw hu hv
  let π := IsGalois.embeddingPerm F L N g
  have hm : π x ≠ x := hmove g hdiff
  have hr (i u) : r (p (π i) u) = r (p i u) := hg _ _ (by rw [h, h]; rfl)
  obtain ⟨hi, hs, he⟩ := integral_embedding_properties A p h
  have hx : p x (criticalEquation ι) ≠ 0 := by
    intro hz
    have hh := h x (criticalEquation ι)
    rw [hz, Subring.coe_zero, eq_comm, map_eq_zero_iff x x.injective,
      map_eq_zero_iff _ (IsFractionRing.injective R₀ L)] at hh
    exact (irreducible_criticalEquation ι hir).ne_zero hh
  exact ⟨g, isSwap_of_same_residues hp ι hir ht r hu p hi hs he x hx hd π hm hr, hg,
    diagonal_nonzero_of_fixed hp ι hir ht r hu p hi hs he x hx hd π hm hr⟩

end StretchedLRFiniteness.Skeleton
