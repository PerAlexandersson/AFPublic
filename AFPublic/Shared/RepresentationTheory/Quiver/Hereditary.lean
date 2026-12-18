/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic

/-! # Subrepresentations and hereditary exact sequences -/

@[expose] public section

namespace Quiver.RepSpace

section Rows

variable {k : Type*} [Field k]
variable {X Y Z : Type*} [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

/-- A short exact row of vector spaces, used to assemble the vertex and arrow rows. -/
structure ExactRow (X Y Z : Type*) [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z] where
  left : X →ₗ[k] Y
  right : Y →ₗ[k] Z
  exact : Function.Exact left right
  injective : Function.Injective left
  surjective : Function.Surjective right

namespace ExactRow

/-- Products of short exact rows are short exact. -/
def pi {ι : Type*} {X Y Z : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module k (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module k (Z i)]
    (S : ∀ i, ExactRow (k := k) (X i) (Y i) (Z i)) :
    ExactRow (k := k) (∀ i, X i) (∀ i, Y i) (∀ i, Z i) where
  left := LinearMap.piMap fun i ↦ (S i).left
  right := LinearMap.piMap fun i ↦ (S i).right
  exact x := by
    constructor
    · intro hx
      have h : ∀ i, ∃ y, (S i).left y = x i := fun i ↦
        ((S i).exact (x i)).mp (congrFun hx i)
      choose y hy using h
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun i ↦ (S i).exact.apply_apply_eq_zero (y i)
  injective x y h := funext fun i ↦ (S i).injective (congrFun h i)
  surjective x := by
    choose y hy using fun i ↦ (S i).surjective (x i)
    exact ⟨y, funext hy⟩

/-- Applying `Hom(-, Y)` to a subspace sequence is short exact over a field. -/
def pre (P : Submodule k X) :
    ExactRow (k := k) ((X ⧸ P) →ₗ[k] Y) (X →ₗ[k] Y) (P →ₗ[k] Y) where
  left :=
    { toFun := fun f ↦ f.comp P.mkQ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  right :=
    { toFun := fun f ↦ f.comp P.subtype
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact f := by
    constructor
    · intro hf
      refine ⟨P.liftQ f ?_, ?_⟩
      · intro x hx
        exact DFunLike.congr_fun hf ⟨x, hx⟩
      · exact P.liftQ_mkQ f _
    · rintro ⟨f, rfl⟩
      ext x
      change f (P.mkQ x.val) = 0
      rw [(show P.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero P).mpr x.property)]
      exact f.map_zero
  injective f g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    exact DFunLike.congr_fun h x
  surjective f := f.exists_extend

/-- Applying `Hom(X, -)` to a subspace sequence is short exact over a field. -/
def post (P : Submodule k Y) :
    ExactRow (k := k) (X →ₗ[k] P) (X →ₗ[k] Y) (X →ₗ[k] Y ⧸ P) where
  left :=
    { toFun := fun f ↦ P.subtype.comp f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  right :=
    { toFun := fun f ↦ P.mkQ.comp f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact f := by
    constructor
    · intro hf
      exact ⟨f.codRestrict P (fun x ↦
        (Submodule.Quotient.mk_eq_zero P).mp (DFunLike.congr_fun hf x)), rfl⟩
    · rintro ⟨f, rfl⟩
      ext x
      exact (Submodule.Quotient.mk_eq_zero P).mpr (f x).property
  injective f g h := by
    apply LinearMap.ext
    intro x
    exact Subtype.val_injective (DFunLike.congr_fun h x)
  surjective := by
    exact Function.Surjective.surjective_linearMapComp_left P.mkQ_surjective

end ExactRow
end Rows

section TwoTerm

variable {k : Type*} [Field k]
variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
variable [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
variable [AddCommGroup M₃] [Module k M₃] [AddCommGroup N₁] [Module k N₁]
variable [AddCommGroup N₂] [Module k N₂] [AddCommGroup N₃] [Module k N₃]

/-- A short exact sequence of two-term complexes, with injective left and surjective right rows.
The differentials go from `M` to `N`. -/
structure TwoTermSequence where
  d₁ : M₁ →ₗ[k] N₁
  d₂ : M₂ →ₗ[k] N₂
  d₃ : M₃ →ₗ[k] N₃
  f₁ : M₁ →ₗ[k] M₂
  f₂ : M₂ →ₗ[k] M₃
  g₁ : N₁ →ₗ[k] N₂
  g₂ : N₂ →ₗ[k] N₃
  exact_vertex : Function.Exact f₁ f₂
  exact_arrow : Function.Exact g₁ g₂
  injective_vertex : Function.Injective f₁
  surjective_vertex : Function.Surjective f₂
  injective_arrow : Function.Injective g₁
  surjective_arrow : Function.Surjective g₂
  comm_left : g₁.comp d₁ = d₂.comp f₁
  comm_right : g₂.comp d₂ = d₃.comp f₂

namespace TwoTermSequence

variable (S : TwoTermSequence (k := k) (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
  (N₁ := N₁) (N₂ := N₂) (N₃ := N₃))

/-- The left map on kernels. -/
def kerLeft : LinearMap.ker S.d₁ →ₗ[k] LinearMap.ker S.d₂ :=
  (S.f₁.comp (LinearMap.ker S.d₁).subtype).codRestrict _ fun x ↦ by
    change S.d₂ (S.f₁ x) = 0
    rw [← LinearMap.comp_apply, ← S.comm_left, LinearMap.comp_apply, x.property, map_zero]

/-- The right map on kernels. -/
def kerRight : LinearMap.ker S.d₂ →ₗ[k] LinearMap.ker S.d₃ :=
  (S.f₂.comp (LinearMap.ker S.d₂).subtype).codRestrict _ fun x ↦ by
    change S.d₃ (S.f₂ x) = 0
    rw [← LinearMap.comp_apply, ← S.comm_right, LinearMap.comp_apply, x.property, map_zero]

/-- The left map on cokernels. -/
def cokerLeft : (N₁ ⧸ LinearMap.range S.d₁) →ₗ[k] N₂ ⧸ LinearMap.range S.d₂ :=
  (LinearMap.range S.d₁).mapQ (LinearMap.range S.d₂) S.g₁ <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨S.f₁ x, (DFunLike.congr_fun S.comm_left x).symm⟩

/-- The right map on cokernels. -/
def cokerRight : (N₂ ⧸ LinearMap.range S.d₂) →ₗ[k] N₃ ⧸ LinearMap.range S.d₃ :=
  (LinearMap.range S.d₂).mapQ (LinearMap.range S.d₃) S.g₂ <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨S.f₂ x, (DFunLike.congr_fun S.comm_right x).symm⟩

/-- The connecting map, with the sign convention of Mathlib's module snake lemma. -/
noncomputable def connecting : LinearMap.ker S.d₃ →ₗ[k] N₁ ⧸ LinearMap.range S.d₁ :=
  SnakeLemma.δ' S.d₁ S.d₂ S.d₃ S.f₁ S.f₂ S.exact_vertex S.g₁ S.g₂ S.exact_arrow
    S.comm_left S.comm_right (LinearMap.ker S.d₃).subtype
    (LinearMap.exact_subtype_ker_map S.d₃) (LinearMap.range S.d₁).mkQ
    (LinearMap.exact_map_mkQ_range S.d₁) S.surjective_vertex S.injective_arrow

/-- The first kernel map is injective. -/
theorem kerLeft_injective : Function.Injective S.kerLeft := by
  intro x y h
  exact Subtype.ext (S.injective_vertex (congrArg Subtype.val h))

/-- Exactness at the middle kernel. -/
theorem exact_kerLeft_kerRight : Function.Exact S.kerLeft S.kerRight := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (S.exact_vertex x.val).mp (congrArg Subtype.val hx)
    have hdy : S.d₁ y = 0 := S.injective_arrow <| by
      rw [map_zero, ← LinearMap.comp_apply, S.comm_left, LinearMap.comp_apply, hy]
      exact x.property
    exact ⟨⟨y, hdy⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (S.exact_vertex.apply_apply_eq_zero y.val)

/-- Exactness before the connecting map. -/
theorem exact_kerRight_connecting : Function.Exact S.kerRight S.connecting :=
  SnakeLemma.exact_δ'_right S.d₁ S.d₂ S.d₃ S.f₁ S.f₂ S.exact_vertex S.g₁ S.g₂
    S.exact_arrow S.comm_left S.comm_right (LinearMap.ker S.d₂).subtype
    (LinearMap.exact_subtype_ker_map S.d₂) (LinearMap.ker S.d₃).subtype
    (LinearMap.exact_subtype_ker_map S.d₃) (LinearMap.range S.d₁).mkQ
    (LinearMap.exact_map_mkQ_range S.d₁) S.surjective_vertex S.injective_arrow
    S.kerRight (by ext; rfl) Subtype.val_injective

/-- Exactness after the connecting map. -/
theorem exact_connecting_cokerLeft : Function.Exact S.connecting S.cokerLeft :=
  SnakeLemma.exact_δ'_left S.d₁ S.d₂ S.d₃ S.f₁ S.f₂ S.exact_vertex S.g₁ S.g₂
    S.exact_arrow S.comm_left S.comm_right (LinearMap.ker S.d₃).subtype
    (LinearMap.exact_subtype_ker_map S.d₃) (LinearMap.range S.d₁).mkQ
    (LinearMap.exact_map_mkQ_range S.d₁) (LinearMap.range S.d₂).mkQ
    (LinearMap.exact_map_mkQ_range S.d₂) S.surjective_vertex S.injective_arrow
    S.cokerLeft (by ext; rfl) (Submodule.mkQ_surjective _)

/-- Exactness at the middle cokernel. -/
theorem exact_cokerLeft_cokerRight : Function.Exact S.cokerLeft S.cokerRight := by
  rw [cokerLeft, cokerRight, S.exact_arrow.exact_mapQ_iff,
    ← LinearMap.range_comp, S.comm_right,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr S.surjective_vertex)]
  exact inf_le_right

/-- The last cokernel map is surjective. -/
theorem cokerRight_surjective : Function.Surjective S.cokerRight := by
  intro x
  obtain ⟨x, rfl⟩ := (LinearMap.range S.d₃).mkQ_surjective x
  obtain ⟨y, rfl⟩ := S.surjective_arrow x
  exact ⟨(LinearMap.range S.d₂).mkQ y, rfl⟩

/-- The six-term kernel/cokernel exact sequence, including both endpoint assertions. -/
theorem six_term_exact :
    Function.Injective S.kerLeft ∧ Function.Exact S.kerLeft S.kerRight ∧
      Function.Exact S.kerRight S.connecting ∧ Function.Exact S.connecting S.cokerLeft ∧
      Function.Exact S.cokerLeft S.cokerRight ∧ Function.Surjective S.cokerRight :=
  ⟨S.kerLeft_injective, S.exact_kerLeft_kerRight, S.exact_kerRight_connecting,
    S.exact_connecting_cokerLeft, S.exact_cokerLeft_cokerRight, S.cokerRight_surjective⟩

end TwoTermSequence
end TwoTerm

universe u v w t t'

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable {A : RepSpace k Q V} {B : RepSpace k Q W}

/-- A family of subspaces preserved by every arrow map. -/
structure Subrep (A : RepSpace k Q V) where
  carrier : ∀ i, Submodule k (V i)
  map_le : ∀ i j (a : i ⟶ j), (carrier i).map (A i j a) ≤ carrier j

namespace Subrep

/-- The arrow maps restrict to an invariant family of subspaces. -/
def restrict (K : Subrep A) : RepSpace k Q (fun i ↦ K.carrier i) :=
  fun i j a ↦ ((A i j a).comp (K.carrier i).subtype).codRestrict _ fun x ↦
    K.map_le i j a ⟨x, x.property, rfl⟩

/-- The arrow maps descend to the vertexwise quotient spaces. -/
def quotient (K : Subrep A) : RepSpace k Q (fun i ↦ V i ⧸ K.carrier i) :=
  fun i j a ↦ (K.carrier i).mapQ (K.carrier j) (A i j a) <|
    (Submodule.map_le_iff_le_comap).mp (K.map_le i j a)

@[simp] theorem restrict_apply (K : Subrep A) (i j : Q) (a : i ⟶ j) (x : K.carrier i) :
    (K.restrict i j a x : V j) = A i j a x := rfl

@[simp] theorem quotient_apply (K : Subrep A) (i j : Q) (a : i ⟶ j) (x : V i) :
    K.quotient i j a ((K.carrier i).mkQ x) = (K.carrier j).mkQ (A i j a x) := rfl

/-- The subrepresentation inclusion is a representation morphism. -/
def inclusion (K : Subrep A) : homSpace K.restrict A :=
  ⟨fun i ↦ (K.carrier i).subtype, (mem_homSpace _ _ _).mpr (by intros; ext; rfl)⟩

/-- The quotient projection is a representation morphism. -/
def projection (K : Subrep A) : homSpace A K.quotient :=
  ⟨fun i ↦ (K.carrier i).mkQ, (mem_homSpace _ _ _).mpr (by intros; ext; rfl)⟩

/-- The kernel of a representation morphism is a subrepresentation. -/
def ker (f : homSpace A B) : Subrep A where
  carrier i := LinearMap.ker (f.val i)
  map_le i j a := by
    rintro _ ⟨x, hx, rfl⟩
    change f.val j (A i j a x) = 0
    rw [← LinearMap.comp_apply, ← (mem_homSpace A B f.val).mp f.property i j a]
    change f.val i x = 0 at hx
    simp [LinearMap.comp_apply, hx]

/-- The image of a representation morphism is a subrepresentation. -/
def range (f : homSpace A B) : Subrep B where
  carrier i := LinearMap.range (f.val i)
  map_le i j a := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨A i j a x, (DFunLike.congr_fun
      ((mem_homSpace A B f.val).mp f.property i j a) x).symm⟩

/-- The vertex row obtained by applying `Hom(-, W i)` to the subspace sequence. -/
def contravariantVertexRow (K : Subrep A) :
    ExactRow (k := k) (VertexMaps k Q (fun i ↦ V i ⧸ K.carrier i) W)
      (VertexMaps k Q V W) (VertexMaps k Q (fun i ↦ K.carrier i) W) :=
  ExactRow.pi fun i ↦ ExactRow.pre (Y := W i) (K.carrier i)

/-- The arrow row obtained by restriction in the source space of each arrow. -/
def contravariantArrowRow (K : Subrep A) :
    ExactRow (k := k) (ArrowMaps k Q (fun i ↦ V i ⧸ K.carrier i) W)
      (ArrowMaps k Q V W) (ArrowMaps k Q (fun i ↦ K.carrier i) W) :=
  ExactRow.pi fun i ↦ ExactRow.pi fun j ↦ ExactRow.pi fun (_ : i ⟶ j) ↦
    ExactRow.pre (Y := W j) (K.carrier i)

/-- The vertex row obtained by applying `Hom(V i, -)` to the subspace sequence. -/
def covariantVertexRow (L : Subrep B) :
    ExactRow (k := k) (VertexMaps k Q V (fun i ↦ L.carrier i))
      (VertexMaps k Q V W) (VertexMaps k Q V (fun i ↦ W i ⧸ L.carrier i)) :=
  ExactRow.pi fun i ↦ ExactRow.post (X := V i) (L.carrier i)

/-- The arrow row obtained by projection to the quotient at the target of each arrow. -/
def covariantArrowRow (L : Subrep B) :
    ExactRow (k := k) (ArrowMaps k Q V (fun i ↦ L.carrier i))
      (ArrowMaps k Q V W) (ArrowMaps k Q V (fun i ↦ W i ⧸ L.carrier i)) :=
  ExactRow.pi fun i ↦ ExactRow.pi fun j ↦ ExactRow.pi fun (_ : i ⟶ j) ↦
    ExactRow.post (X := V i) (L.carrier j)

/-- The short exact sequence of Hom complexes in the first variable. -/
def contravariantSequence (K : Subrep A) (B : RepSpace k Q W) :
    TwoTermSequence (k := k)
      (M₁ := VertexMaps k Q (fun i ↦ V i ⧸ K.carrier i) W)
      (M₂ := VertexMaps k Q V W) (M₃ := VertexMaps k Q (fun i ↦ K.carrier i) W)
      (N₁ := ArrowMaps k Q (fun i ↦ V i ⧸ K.carrier i) W)
      (N₂ := ArrowMaps k Q V W) (N₃ := ArrowMaps k Q (fun i ↦ K.carrier i) W) where
  d₁ := homDifferential K.quotient B
  d₂ := homDifferential A B
  d₃ := homDifferential K.restrict B
  f₁ := K.contravariantVertexRow.left
  f₂ := K.contravariantVertexRow.right
  g₁ := K.contravariantArrowRow.left
  g₂ := K.contravariantArrowRow.right
  exact_vertex := K.contravariantVertexRow.exact
  exact_arrow := K.contravariantArrowRow.exact
  injective_vertex := K.contravariantVertexRow.injective
  surjective_vertex := K.contravariantVertexRow.surjective
  injective_arrow := K.contravariantArrowRow.injective
  surjective_arrow := K.contravariantArrowRow.surjective
  comm_left := by ext; rfl
  comm_right := by ext; rfl

/-- The short exact sequence of Hom complexes in the second variable. -/
def covariantSequence (A : RepSpace k Q V) (L : Subrep B) :
    TwoTermSequence (k := k)
      (M₁ := VertexMaps k Q V (fun i ↦ L.carrier i))
      (M₂ := VertexMaps k Q V W) (M₃ := VertexMaps k Q V (fun i ↦ W i ⧸ L.carrier i))
      (N₁ := ArrowMaps k Q V (fun i ↦ L.carrier i))
      (N₂ := ArrowMaps k Q V W) (N₃ := ArrowMaps k Q V (fun i ↦ W i ⧸ L.carrier i)) where
  d₁ := homDifferential A L.restrict
  d₂ := homDifferential A B
  d₃ := homDifferential A L.quotient
  f₁ := L.covariantVertexRow.left
  f₂ := L.covariantVertexRow.right
  g₁ := L.covariantArrowRow.left
  g₂ := L.covariantArrowRow.right
  exact_vertex := L.covariantVertexRow.exact
  exact_arrow := L.covariantArrowRow.exact
  injective_vertex := L.covariantVertexRow.injective
  surjective_vertex := L.covariantVertexRow.surjective
  injective_arrow := L.covariantArrowRow.injective
  surjective_arrow := L.covariantArrowRow.surjective
  comm_left := by ext; rfl
  comm_right := by
    apply LinearMap.ext
    intro f
    ext i j a x
    change (L.carrier j).mkQ ((B i j a) (f i x) - f j (A i j a x)) =
      (L.carrier j).mkQ ((B i j a) (f i x)) - (L.carrier j).mkQ (f j (A i j a x))
    exact map_sub (L.carrier j).mkQ _ _

end Subrep

/-- Pull back a morphism along the quotient `A → A/K`. -/
def homQuotientPull (K : Subrep A) (B : RepSpace k Q W) :
    homSpace K.quotient B →ₗ[k] homSpace A B :=
  (K.contravariantSequence B).kerLeft

/-- Restrict a morphism to a subrepresentation of its source. -/
def homRestrict (K : Subrep A) (B : RepSpace k Q W) :
    homSpace A B →ₗ[k] homSpace K.restrict B :=
  (K.contravariantSequence B).kerRight

/-- Push a morphism along the inclusion `L → B`. -/
def homSubtypePush (A : RepSpace k Q V) (L : Subrep B) :
    homSpace A L.restrict →ₗ[k] homSpace A B :=
  (L.covariantSequence A).kerLeft

/-- Project a morphism to a quotient of its target. -/
def homQuotient (A : RepSpace k Q V) (L : Subrep B) :
    homSpace A B →ₗ[k] homSpace A L.quotient :=
  (L.covariantSequence A).kerRight

/-- Pull back extensions along the quotient `A → A/K`. -/
def extQuotientPull (K : Subrep A) (B : RepSpace k Q W) :
    extSpace K.quotient B →ₗ[k] extSpace A B :=
  (K.contravariantSequence B).cokerLeft

/-- Restriction of first extensions in the source variable. -/
def extRestrict (K : Subrep A) (B : RepSpace k Q W) :
    extSpace A B →ₗ[k] extSpace K.restrict B :=
  (K.contravariantSequence B).cokerRight

/-- Push forward extensions along the inclusion `L → B`. -/
def extSubtypePush (A : RepSpace k Q V) (L : Subrep B) :
    extSpace A L.restrict →ₗ[k] extSpace A B :=
  (L.covariantSequence A).cokerLeft

/-- Projection of first extensions in the target variable. -/
def extQuotient (A : RepSpace k Q V) (L : Subrep B) :
    extSpace A B →ₗ[k] extSpace A L.quotient :=
  (L.covariantSequence A).cokerRight

/-- Pullback along a quotient is precomposition with its projection at each vertex. -/
@[simp] theorem homQuotientPull_apply (K : Subrep A) (B : RepSpace k Q W)
    (f : homSpace K.quotient B) (i : Q) (x : V i) :
    (homQuotientPull K B f).val i x = f.val i ((K.carrier i).mkQ x) := rfl

/-- Restriction is precomposition with the inclusion at each vertex. -/
@[simp] theorem homRestrict_apply (K : Subrep A) (B : RepSpace k Q W)
    (f : homSpace A B) (i : Q) (x : K.carrier i) :
    (homRestrict K B f).val i x = f.val i x := rfl

/-- Pushforward along an inclusion is the inclusion at each vertex. -/
@[simp] theorem homSubtypePush_apply (A : RepSpace k Q V) (L : Subrep B)
    (f : homSpace A L.restrict) (i : Q) (x : V i) :
    (homSubtypePush A L f).val i x = (f.val i x : W i) := rfl

/-- Projection of a morphism is projection at each vertex. -/
@[simp] theorem homQuotient_apply (A : RepSpace k Q V) (L : Subrep B)
    (f : homSpace A B) (i : Q) (x : V i) :
    (homQuotient A L f).val i x = (L.carrier i).mkQ (f.val i x) := rfl

/-- Pullback of extensions on arrow-family representatives. -/
@[simp] theorem extQuotientPull_mk (K : Subrep A) (B : RepSpace k Q W)
    (z : ArrowMaps k Q (fun i ↦ V i ⧸ K.carrier i) W) :
    extQuotientPull K B ((LinearMap.range (homDifferential K.quotient B)).mkQ z) =
      (LinearMap.range (homDifferential A B)).mkQ
        (fun i j a ↦ (z i j a).comp (K.carrier i).mkQ) := rfl

/-- Restriction of extensions on arrow-family representatives. -/
@[simp] theorem extRestrict_mk (K : Subrep A) (B : RepSpace k Q W)
    (z : ArrowMaps k Q V W) :
    extRestrict K B ((LinearMap.range (homDifferential A B)).mkQ z) =
      (LinearMap.range (homDifferential K.restrict B)).mkQ
        (fun i j a ↦ (z i j a).comp (K.carrier i).subtype) := rfl

/-- Pushforward of extensions on arrow-family representatives. -/
@[simp] theorem extSubtypePush_mk (A : RepSpace k Q V) (L : Subrep B)
    (z : ArrowMaps k Q V (fun i ↦ L.carrier i)) :
    extSubtypePush A L ((LinearMap.range (homDifferential A L.restrict)).mkQ z) =
      (LinearMap.range (homDifferential A B)).mkQ
        (fun i j a ↦ (L.carrier j).subtype.comp (z i j a)) := rfl

/-- Projection of extensions on arrow-family representatives. -/
@[simp] theorem extQuotient_mk (A : RepSpace k Q V) (L : Subrep B)
    (z : ArrowMaps k Q V W) :
    extQuotient A L ((LinearMap.range (homDifferential A B)).mkQ z) =
      (LinearMap.range (homDifferential A L.quotient)).mkQ
        (fun i j a ↦ (L.carrier j).mkQ.comp (z i j a)) := rfl

/-- Restricting first extensions to a subrepresentation is surjective (heredity). -/
theorem extSpace_restrict_surjective (K : Subrep A) (B : RepSpace k Q W) :
    Function.Surjective (extRestrict K B) :=
  (K.contravariantSequence B).cokerRight_surjective

/-- Projecting first extensions to a quotient representation is surjective (heredity). -/
theorem extSpace_quotient_surjective (A : RepSpace k Q V) (L : Subrep B) :
    Function.Surjective (extQuotient A L) :=
  (L.covariantSequence A).cokerRight_surjective

/-- The connecting map `Hom(K, B) → Ext(A/K, B)` for the source subrepresentation sequence. -/
noncomputable def contravariantConnecting (K : Subrep A) (B : RepSpace k Q W) :
    homSpace K.restrict B →ₗ[k] extSpace K.quotient B :=
  (K.contravariantSequence B).connecting

/-- The connecting map `Hom(A, B/L) → Ext(A, L)` for the target subrepresentation sequence. -/
noncomputable def covariantConnecting (A : RepSpace k Q V) (L : Subrep B) :
    homSpace A L.quotient →ₗ[k] extSpace A L.restrict :=
  (L.covariantSequence A).connecting

/-- The hereditary sequence in the source variable, including the zero endpoints:
`0 → Hom(A/K,B) → Hom(A,B) → Hom(K,B) → Ext(A/K,B) → Ext(A,B) → Ext(K,B) → 0`.
This is the Hom/Ext core of companion `local-eq-normal` and `local-lemma-2`. -/
theorem contravariant_six_term_exact (K : Subrep A) (B : RepSpace k Q W) :
    Function.Injective (homQuotientPull K B) ∧
      Function.Exact (homQuotientPull K B) (homRestrict K B) ∧
      Function.Exact (homRestrict K B) (contravariantConnecting K B) ∧
      Function.Exact (contravariantConnecting K B) (extQuotientPull K B) ∧
      Function.Exact (extQuotientPull K B) (extRestrict K B) ∧
      Function.Surjective (extRestrict K B) :=
  (K.contravariantSequence B).six_term_exact

/-- The hereditary sequence in the target variable, including the zero endpoints:
`0 → Hom(A,L) → Hom(A,B) → Hom(A,B/L) → Ext(A,L) → Ext(A,B) → Ext(A,B/L) → 0`.
This is the Hom/Ext core of companion `fixed-lemma-divisor` and `local-eq-normal`. -/
theorem covariant_six_term_exact (A : RepSpace k Q V) (L : Subrep B) :
    Function.Injective (homSubtypePush A L) ∧
      Function.Exact (homSubtypePush A L) (homQuotient A L) ∧
      Function.Exact (homQuotient A L) (covariantConnecting A L) ∧
      Function.Exact (covariantConnecting A L) (extSubtypePush A L) ∧
      Function.Exact (extSubtypePush A L) (extQuotient A L) ∧
      Function.Surjective (extQuotient A L) :=
  (L.covariantSequence A).six_term_exact

end Quiver.RepSpace
