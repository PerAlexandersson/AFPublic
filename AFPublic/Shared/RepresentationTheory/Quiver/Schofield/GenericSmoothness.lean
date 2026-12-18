/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.HomologicalCores
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.PermutationCover
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.CriticalValues
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Every subrepresentation of a general representation is unobstructed -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

open Matrix

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

section Isomorphisms

variable {V W V' W' : Q → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
variable [∀ i, AddCommGroup (W' i)] [∀ i, Module k (W' i)]
variable (A : RepSpace k Q V) (B : RepSpace k Q W)
variable (A' : RepSpace k Q V') (B' : RepSpace k Q W')

/-- Extension spaces are unchanged under vertexwise isomorphisms commuting with arrows. -/
def extSpaceEquiv (s : ∀ i, V i ≃ₗ[k] V' i) (t : ∀ i, W i ≃ₗ[k] W' i)
    (hs : ∀ i j (a : i ⟶ j) x, A' i j a (s i x) = s j (A i j a x))
    (ht : ∀ i j (a : i ⟶ j) x, B' i j a (t i x) = t j (B i j a x)) :
    extSpace A B ≃ₗ[k] extSpace A' B' := by
  let E : VertexMaps k Q V W ≃ₗ[k] VertexMaps k Q V' W' :=
    LinearEquiv.piCongrRight fun i ↦ LinearEquiv.arrowCongr (s i) (t i)
  let F : ArrowMaps k Q V W ≃ₗ[k] ArrowMaps k Q V' W' :=
    LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun j ↦
      LinearEquiv.piCongrRight fun _ : i ⟶ j ↦ LinearEquiv.arrowCongr (s i) (t j)
  have hcomm (f : VertexMaps k Q V W) :
      F (homDifferential A B f) = homDifferential A' B' (E f) := by
    ext i j a x
    obtain ⟨x, rfl⟩ := (s i).surjective x
    change t j (B i j a (f i ((s i).symm (s i x))) -
      f j (A i j a ((s i).symm (s i x)))) =
        B' i j a (t i (f i ((s i).symm (s i x)))) -
          t j (f j ((s j).symm (A' i j a (s i x))))
    rw [(s i).symm_apply_apply x, hs, (s j).symm_apply_apply (A i j a x), ht, map_sub]
  apply Submodule.Quotient.equiv _ _ F
  rw [← LinearMap.range_comp]
  have he : F.toLinearMap.comp (homDifferential A B) =
      (homDifferential A' B').comp E.toLinearMap := LinearMap.ext hcomm
  rw [he, LinearMap.range_comp_of_range_eq_top _ E.range]

/-- Transporting a marked subrepresentation preserves its obstruction space. -/
def Subrep.extSpaceEquiv {A : RepSpace k Q V} {A' : RepSpace k Q V'}
    (K : Subrep A) (L : Subrep A') (s : ∀ i, V i ≃ₗ[k] V' i)
    (hs : ∀ i j (a : i ⟶ j) x, A' i j a (s i x) = s j (A i j a x))
    (hK : ∀ i, (K.carrier i).map (s i).toLinearMap = L.carrier i) :
    extSpace K.restrict K.quotient ≃ₗ[k] extSpace L.restrict L.quotient := by
  let r (i : Q) : K.carrier i ≃ₗ[k] L.carrier i :=
    (Submodule.equivMapOfInjective (s i).toLinearMap (s i).injective (K.carrier i)).trans
      (LinearEquiv.ofEq _ _ (hK i))
  let q (i : Q) : (V i ⧸ K.carrier i) ≃ₗ[k] (V' i ⧸ L.carrier i) :=
    Submodule.Quotient.equiv _ _ (s i) (hK i)
  refine Quiver.RepSpace.extSpaceEquiv K.restrict K.quotient L.restrict L.quotient r q
    (fun i j a x ↦ ?_) (fun i j a x ↦ ?_)
  · apply Subtype.ext
    exact hs i j a x
  · obtain ⟨x, rfl⟩ := (K.carrier i).mkQ_surjective x
    change (L.carrier j).mkQ (A' i j a (s i x)) =
      (L.carrier j).mkQ (s j (A i j a x))
    rw [hs]

end Isomorphisms

section Graph

variable {α β : Q → ℕ}

/-- The projection along a graph, in the coordinates used by `chartMap`. -/
def graphQuotientLinear {a b : ℕ} (C : Matrix (Fin b) (Fin a) k) :
    (Fin (a + b) → k) →ₗ[k] (Fin b → k) :=
  Matrix.toLin' ((Matrix.fromCols (-C) 1).submatrix id finSumFinEquiv.symm)

@[simp] theorem graphQuotientLinear_apply {a b : ℕ} (C : Matrix (Fin b) (Fin a) k)
    (x : Fin (a + b) → k) :
    graphQuotientLinear C x =
      (fun r ↦ x (finSumFinEquiv (.inr r))) -
        C *ᵥ (fun r ↦ x (finSumFinEquiv (.inl r))) := by
  rw [graphQuotientLinear, Matrix.toLin'_apply, Matrix.submatrix_mulVec_equiv]
  simp only [id_eq, Function.comp_def, Equiv.symm_symm, Matrix.fromCols_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec]
  abel_nf

/-- The kernel of the graph projection is precisely the graph. -/
theorem ker_graphQuotientLinear {a b : ℕ} (C : Matrix (Fin b) (Fin a) k) :
    LinearMap.ker (graphQuotientLinear C) = graphSubmodule C := by
  ext x
  rw [LinearMap.mem_ker, graphQuotientLinear_apply, sub_eq_zero, mem_graphSubmodule_iff]
  exact funext_iff

/-- The graph projection is surjective, including zero-dimensional factors. -/
theorem graphQuotientLinear_surjective {a b : ℕ} (C : Matrix (Fin b) (Fin a) k) :
    Function.Surjective (graphQuotientLinear C) := by
  intro z
  refine ⟨Sum.elim 0 z ∘ finSumFinEquiv.symm, ?_⟩
  simp only [graphQuotientLinear_apply, Function.comp_def, Equiv.symm_apply_apply,
    Sum.elim_inr, Sum.elim_inl, Pi.zero_apply]
  change z - C *ᵥ (0 : Fin a → k) = z
  rw [Matrix.mulVec_zero, sub_zero]

/-- The graph projection intertwines the ambient representation with the quotient block. -/
theorem chartMap_comp_graphQuotientLinear (x : ChartVar α β → k)
    (i j : Q) (a : i ⟶ j) :
    (graphQuotientLinear ((chartPtEquiv x).C j)).comp
        (((arrowCoords _ _ k).symm (chartMap x)) i j a) =
      (Matrix.toLin' ((chartPtEquiv x).B i j a)).comp
        (graphQuotientLinear ((chartPtEquiv x).C i)) := by
  change (Matrix.toLin' ((Matrix.fromCols (-(chartPtEquiv x).C j) 1).submatrix
    id finSumFinEquiv.symm)).comp (Matrix.toLin' ((chartBlock (chartPtEquiv x) i j a).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)) = _
  simp only [graphQuotientLinear, ← Matrix.toLin'_mul]
  congr 1
  rw [Matrix.submatrix_mul_equiv]
  have he : Matrix.fromCols (-(chartPtEquiv x).C j) 1 *
      chartBlock (chartPtEquiv x) i j a =
        (chartPtEquiv x).B i j a * Matrix.fromCols (-(chartPtEquiv x).C i) 1 := by
    simp only [chartBlock, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
    congr 1 <;> abel_nf
  rw [he]
  simpa only [Matrix.submatrix_id_id] using
    (Matrix.submatrix_mul ((chartPtEquiv x).B i j a)
      (Matrix.fromCols (-(chartPtEquiv x).C i) 1) id id finSumFinEquiv.symm
      Function.bijective_id)

/-- A specified subrepresentation in graph position has the chart's diagonal Ext space. -/
def extSpaceEquiv_chart (x : ChartVar α β → k)
    (K : Subrep ((arrowCoords _ _ k).symm (chartMap x)))
    (hK : ∀ i, K.carrier i = graphSubmodule ((chartPtEquiv x).C i)) :
    extSpace K.restrict K.quotient ≃ₗ[k]
      extSpace (repA (α := α) (β := β) x) (repB (α := α) (β := β) x) := by
  let g (i : Q) : (Fin (α i) → k) →ₗ[k] K.carrier i :=
    (graphLinear ((chartPtEquiv x).C i)).codRestrict _ fun z ↦ by
      rw [hK i]
      exact ⟨z, rfl⟩
  have hg (i : Q) : Function.Bijective (g i) := by
    constructor
    · intro z z' hz
      funext r
      have hr := congrFun (congrArg Subtype.val hz) (finSumFinEquiv (.inl r))
      change graphLinear _ z (finSumFinEquiv (.inl r)) =
        graphLinear _ z' (finSumFinEquiv (.inl r)) at hr
      rw [graphLinear_apply_inl, graphLinear_apply_inl] at hr
      exact hr
    · intro z
      have hz : (z : Fin (α i + β i) → k) ∈
          graphSubmodule ((chartPtEquiv x).C i) := by
        exact Eq.mp (congrArg (fun S : Submodule k (Fin (α i + β i) → k) ↦
          (z : Fin (α i + β i) → k) ∈ S) (hK i)) z.property
      obtain ⟨v, hv⟩ := hz
      exact ⟨v, Subtype.ext hv⟩
  let s (i : Q) : (Fin (α i) → k) ≃ₗ[k] K.carrier i :=
    LinearEquiv.ofBijective (g i) (hg i)
  have hker (i : Q) : LinearMap.ker (graphQuotientLinear ((chartPtEquiv x).C i)) =
      K.carrier i := (ker_graphQuotientLinear _).trans (hK i).symm
  let t (i : Q) : ((Fin (α i + β i) → k) ⧸ K.carrier i) ≃ₗ[k] (Fin (β i) → k) :=
    (Submodule.quotEquivOfEq _ _ (hker i).symm).trans
      ((graphQuotientLinear ((chartPtEquiv x).C i)).quotKerEquivOfSurjective
        (graphQuotientLinear_surjective _))
  have hs (i j : Q) (a : i ⟶ j) (z : Fin (α i) → k) :
      K.restrict i j a (s i z) = s j (repA x i j a z) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (chartMap_comp_graphLinear x i j a) z
  refine Quiver.RepSpace.extSpaceEquiv K.restrict K.quotient
    (repA (α := α) (β := β) x) (repB (α := α) (β := β) x)
    (fun i ↦ (s i).symm) t (fun i j a z ↦ ?_) (fun i j a z ↦ ?_)
  · apply (s j).injective
    rw [LinearEquiv.apply_symm_apply, ← hs, LinearEquiv.apply_symm_apply]
  · obtain ⟨z, rfl⟩ := (K.carrier i).mkQ_surjective z
    change Matrix.toLin' ((chartPtEquiv x).B i j a)
      (graphQuotientLinear ((chartPtEquiv x).C i) z) =
        graphQuotientLinear ((chartPtEquiv x).C j)
          (((arrowCoords _ _ k).symm (chartMap x)) i j a z)
    exact (DFunLike.congr_fun (chartMap_comp_graphQuotientLinear x i j a) z).symm

/-- Chart reconstruction retaining the specified graph coordinates. -/
theorem exists_chartMap_eq_of_graph (M : CoordRep k Q (fun i ↦ α i + β i))
    (K : Subrep M) (C : ∀ i, Matrix (Fin (β i)) (Fin (α i)) k)
    (hK : ∀ i, K.carrier i = graphSubmodule (C i)) :
    ∃ x : ChartVar α β → k, chartMap x = arrowCoords _ _ k M ∧ (chartPtEquiv x).C = C := by
  let N := fun i j (a : i ⟶ j) ↦
    (LinearMap.toMatrix' (M i j a)).submatrix finSumFinEquiv finSumFinEquiv
  have hN (i j : Q) (a : i ⟶ j) :
      (N i j a).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        LinearMap.toMatrix' (M i j a) := by
    ext r s
    simp [N]
  have he (i j : Q) (a : i ⟶ j) :
      chartBlock (chartPtOfBlocks C N) i j a = N i j a := by
    apply chartBlock_reconstruct
    apply graph_invariance_blocks
    intro z
    rw [hN, Matrix.toLin'_toMatrix', ← hK j]
    exact K.map_le i j a ⟨graphLinear (C i) z, by rw [hK i]; exact ⟨z, rfl⟩, rfl⟩
  refine ⟨chartPtEquiv.symm (chartPtOfBlocks C N), ?_, rfl⟩
  funext t
  change chartBlock (chartPtEquiv (chartPtEquiv.symm (chartPtOfBlocks C N)))
    t.1.1 t.1.2.1 t.1.2.2 (finSumFinEquiv.symm t.2.1) (finSumFinEquiv.symm t.2.2) = _
  rw [Equiv.apply_symm_apply, he]
  exact congrFun (congrFun (hN t.1.1 t.1.2.1 t.1.2.2) t.2.1) t.2.2

/-- The diagonal Ext vanishing applies to the specified graph subrepresentation. -/
theorem subsingleton_extSpace_of_chartMap (M : CoordRep k Q (fun i ↦ α i + β i))
    (K : Subrep M) (x : ChartVar α β → k)
    (hx : chartMap x = arrowCoords _ _ k M)
    (hK : ∀ i, K.carrier i = graphSubmodule ((chartPtEquiv x).C i))
    (hE : Subsingleton (extSpace (repA (α := α) (β := β) x)
      (repB (α := α) (β := β) x))) : Subsingleton (extSpace K.restrict K.quotient) := by
  have hM : M = (arrowCoords _ _ k).symm (chartMap x) := by
    rw [hx]
    exact ((arrowCoords _ _ k).symm_apply_apply M).symm
  subst M
  exact (extSpaceEquiv_chart x K hK).injective.subsingleton

end Graph

private theorem generically_forall_finite {σ ι : Type*} [Finite ι]
    (P : ι → (σ → k) → Prop) (h : ∀ i, MvPolynomial.Generically k (P i)) :
    MvPolynomial.Generically k fun y ↦ ∀ i, P i y := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose f hf hPf using h
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hf i), fun y hy i ↦ ?_⟩
  apply hPf i y
  exact Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hy) i (Finset.mem_univ i)

section Generic

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k] [CharZero k]

private theorem generically_subrep_extSpace_sum (α β : Q → ℕ) :
    MvPolynomial.Generically k fun y : RepVar (fun i ↦ α i + β i) → k ↦
      ∀ K : Subrep ((arrowCoords _ _ k).symm y),
        (∀ i, Module.finrank k (K.carrier i) = α i) →
          Subsingleton (extSpace K.restrict K.quotient) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  have hchart := AlgebraicGeometry.generically_forall_preimage_surjective_jacobiMatrixAt
    (chartPoly α β k) 1
  have hperm (π : ∀ i, Equiv.Perm (Fin (α i + β i))) :
      MvPolynomial.Generically k fun y : RepVar (fun i ↦ α i + β i) → k ↦
        ∀ x : ChartVar α β → k, chartMap x = y ∘ permVar π →
          Subsingleton (extSpace (repA (α := α) (β := β) x)
            (repB (α := α) (β := β) x)) := by
    obtain ⟨f, hf, hreg⟩ := hchart
    refine ⟨MvPolynomial.rename (permVar π) f,
      fun hz ↦ hf ((MvPolynomial.rename_eq_zero_iff_of_injective f
        (permVar π).injective).mp hz), fun y hy x hx ↦ ?_⟩
    have hsurj := hreg (y ∘ permVar π) (by rwa [MvPolynomial.eval_rename] at hy)
      x (by simp) (by simpa only [aeval_chartPoly] using hx)
    exact Module.finrank_zero_iff.mp
      (finrank_extSpace_eq_zero_of_jacobiMatrixAt_chartPoly_surjective x hsurj)
  apply (generically_forall_finite _ hperm).mono
  intro y hy K hK
  choose π C hC using fun i ↦ exists_perm_map_eq_graph (K.carrier i) (hK i)
  let L := permSubrep π K
  obtain ⟨x, hx, hCp⟩ := exists_chartMap_eq_of_graph
    (permRep π ((arrowCoords _ _ k).symm y)) L C hC
  have hx' : chartMap x = y ∘ permVar π := by
    simpa only [permRep, LinearEquiv.apply_symm_apply] using hx
  have hL : Subsingleton (extSpace L.restrict L.quotient) := by
    apply subsingleton_extSpace_of_chartMap _ L x hx
    · intro i
      change (K.carrier i).map
        (LinearEquiv.funCongrLeft k k (π i)).toLinearMap = _
      rw [hCp]
      exact hC i
    · exact hy π x hx'
  let E := K.extSpaceEquiv L (fun i ↦ LinearEquiv.funCongrLeft k k (π i))
    (fun i j a z ↦
      (permRep_apply π ((arrowCoords _ _ k).symm y) i j a
        ((LinearEquiv.funCongrLeft k k (π i)) z)).trans
          (congrArg (fun v ↦ (LinearEquiv.funCongrLeft k k (π j))
            (((arrowCoords _ _ k).symm y) i j a v))
              ((LinearEquiv.funCongrLeft k k (π i)).symm_apply_apply z)))
    (fun _ ↦ rfl)
  exact E.injective.subsingleton

private theorem generically_subrep_extSpace_of_le (a e : Q → ℕ) (he : e ≤ a) :
    MvPolynomial.Generically k fun y : RepVar a → k ↦
      ∀ K : Subrep ((arrowCoords a a k).symm y),
        (∀ i, Module.finrank k (K.carrier i) = e i) →
          Subsingleton (extSpace K.restrict K.quotient) := by
  obtain ⟨b, hb⟩ : ∃ b : Q → ℕ, (fun i ↦ e i + b i) = a :=
    ⟨fun i ↦ a i - e i, funext fun i ↦ Nat.add_sub_of_le (he i)⟩
  subst a
  exact generically_subrep_extSpace_sum e b

/-- **G3.** Every subrepresentation of a general representation is unobstructed. -/
theorem generically_forall_subrep_subsingleton_extSpace (a : Q → ℕ) :
    MvPolynomial.Generically k fun y : RepVar a → k ↦
      ∀ K : Subrep ((arrowCoords a a k).symm y),
        Subsingleton (extSpace K.restrict K.quotient) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have h (e : ∀ i, Fin (a i + 1)) :=
    generically_subrep_extSpace_of_le (k := k) a (fun i ↦ (e i).val)
      (fun i ↦ Nat.le_of_lt_succ (e i).isLt)
  apply (generically_forall_finite _ h).mono
  intro y hy K
  have hd (i : Q) : Module.finrank k (K.carrier i) ≤ a i := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using (K.carrier i).finrank_le
  let e (i : Q) : Fin (a i + 1) := ⟨Module.finrank k (K.carrier i), Nat.lt_succ_of_le (hd i)⟩
  exact hy e K (fun _ ↦ rfl)

/-- Companion `local-eq-normal`, for a general source and every target and morphism. -/
theorem generically_forall_coker_extPullback_equiv (a b : Q → ℕ) :
    MvPolynomial.Generically k fun y : RepVar a → k ↦ ∀ (W : CoordRep k Q b)
      (f : homSpace ((arrowCoords a a k).symm y) W),
      Nonempty ((extSpace ((arrowCoords a a k).symm y) W ⧸
        LinearMap.range (extPullback f W)) ≃ₗ[k]
          extSpace (Subrep.ker f).restrict (Subrep.range f).quotient) := by
  apply (generically_forall_subrep_subsingleton_extSpace (k := k) a).mono
  intro y hy W f
  apply coker_extPullback_equiv f
  have hK := hy (Subrep.ker f)
  let E := Quiver.RepSpace.extSpaceEquiv
    (Subrep.ker f).restrict (Subrep.ker f).quotient
    (Subrep.ker f).restrict (Subrep.range f).restrict
    (fun i ↦ LinearEquiv.refl k ((Subrep.ker f).carrier i))
    (Subrep.quotKerEquivRange f) (fun _ _ _ _ ↦ rfl) (Subrep.quotKerEquivRange_comm f)
  exact E.symm.injective.subsingleton

end Generic

end Quiver.RepSpace
