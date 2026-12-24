import Arche.Lessons.VectorBundles.Cocycles
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Tensor products of vector bundles, as in `top.bundles.tensor`, and the quotient of a space by a
subset, as in `top.bundles.k-exact`.

An `Atlas` is a family of linear charts of a family of fibres that differ by continuous matrices.
It has exactly one topology for which it is a vector bundle with these frames (`Atlas.bundle`,
`Atlas.top_unique`).  The tensor product is the bundle of the atlas of all `φ ⊗ ψ`. -/

namespace Arche.Lessons.KTheory.Shared

open Set Topology Matrix TensorProduct
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.VectorBundles.Cocycles

universe u v w t z

variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X]

/-! ### Charts that differ by continuous matrices -/

/-- Linear charts over open sets that cover `X` and differ by continuous matrices. -/
structure Atlas (K : Type t) [RCLike K] {X : Type u} [TopologicalSpace X] (Fib : X → Type v)
    [∀ x, AddCommGroup (Fib x)] [∀ x, Module K (Fib x)] (ι : Type z) where
  U : ι → Set X
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  k : ι → ℕ
  e : ∀ i (x : U i), (Fin (k i) → K) ≃ₗ[K] Fib x
  trans : ∀ i j, ∃ A : ↥(U i ∩ U j) → Matrix (Fin (k i)) (Fin (k j)) K, Continuous A ∧
    ∀ (x : ↥(U i ∩ U j)) v, e j ⟨x, x.2.2⟩ v = e i ⟨x, x.2.1⟩ (A x *ᵥ v)

namespace Atlas

variable {Fib : X → Type v} [∀ x, AddCommGroup (Fib x)] [∀ x, Module K (Fib x)] {ι : Type z}
  (A : Atlas K Fib ι)

/-- The map `(x, v) ↦ e_i(x) v`. -/
def chart (i : ι) (q : A.U i × (Fin (A.k i) → K)) : Pt Fib := ⟨q.1, A.e i q.1 q.2⟩

/-- A set is open if its preimage under each chart is open. -/
@[instance_reducible] def top : TopologicalSpace (Pt Fib) :=
  ⨆ i, .coinduced (A.chart i) inferInstance

lemma isOpen_iff {S : Set (Pt Fib)} :
    IsOpen[A.top] S ↔ ∀ i, IsOpen (A.chart i ⁻¹' S) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

lemma continuous_chart (i : ι) : letI := A.top; Continuous (A.chart i) := by
  let _ := A.top
  exact continuous_def.2 fun S hS => A.isOpen_iff.1 hS i

/-- Each chart is open. -/
lemma isOpenMap_chart (i : ι) : letI := A.top; IsOpenMap (A.chart i) := by
  let _ := A.top
  intro W hW
  refine A.isOpen_iff.2 fun j => ?_
  obtain ⟨B, hB, hs⟩ := A.trans i j
  let O : Set (A.U j × (Fin (A.k j) → K)) := {q | (q.1 : X) ∈ A.U i}
  have hO : IsOpen O := (A.isOpen i).preimage (continuous_subtypeVal.comp continuous_fst)
  let s : O → A.U i × (Fin (A.k i) → K) := fun q =>
    (⟨q.1.1, q.2⟩, B ⟨q.1.1, q.2, q.1.1.2⟩ *ᵥ q.1.2)
  have hx : Continuous fun q : O => (q.1.1 : X) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  have hc : Continuous s := (hx.subtype_mk _).prodMk
    ((hB.comp (hx.subtype_mk _)).matrix_mulVec (continuous_snd.comp continuous_subtypeVal))
  convert hO.isOpenMap_subtypeVal _ (hW.preimage hc) using 1
  ext q
  constructor
  · rintro ⟨⟨⟨y, hy⟩, w⟩, hw, he⟩
    obtain ⟨⟨x, hxj⟩, v⟩ := q
    simp only [chart, Pt.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    refine ⟨⟨(⟨y, hxj⟩, v), hy⟩, ?_, rfl⟩
    have : w = B ⟨y, hy, hxj⟩ *ᵥ v :=
      (A.e i ⟨y, hy⟩).injective ((eq_of_heq he).trans (hs ⟨y, hy, hxj⟩ v))
    change (_, _) ∈ W
    rw [← this]; exact hw
  · rintro ⟨⟨q, hq⟩, hw, rfl⟩
    exact ⟨s ⟨q, hq⟩, hw, congrArg (Pt.mk (Fib := Fib) (q.1 : X)) (hs ⟨q.1, hq, q.1.2⟩ q.2).symm⟩

lemma continuous_base : letI := A.top; Continuous (Pt.base : Pt Fib → X) := by
  let _ := A.top
  exact continuous_def.2 fun S hS => A.isOpen_iff.2 fun i =>
    hS.preimage (continuous_subtypeVal.comp continuous_fst)

/-- Each chart is a frame. -/
def frame (i : ι) : letI := A.top; Frame K Fib (A.U i) (A.k i) :=
  letI := A.top
  { equiv := A.e i
    cont := A.continuous_chart i
    cont_symm := by
      refine continuous_snd.comp (g := Prod.snd) (f := fun e : {e : Pt Fib // e.base ∈ A.U i} =>
        ((⟨e.1.base, e.2⟩, (A.e i ⟨e.1.base, e.2⟩).symm e.1.vec) :
          A.U i × (Fin (A.k i) → K))) ?_
      refine continuous_def.2 fun W hW => ?_
      convert (A.isOpenMap_chart i W hW).preimage continuous_subtypeVal using 1
      ext ⟨⟨x, e⟩, hx⟩
      constructor
      · exact fun h => ⟨_, h, by simp [chart]⟩
      · rintro ⟨⟨⟨y, hy⟩, w⟩, hw, he⟩
        simp only [chart, Pt.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        obtain rfl := eq_of_heq he
        simpa using hw }

/-- The vector bundle of an atlas. -/
def bundle : VBundle K X where
  Fib := Fib
  top := A.top
  cont_base := A.continuous_base
  exists_frame x := (A.cover x).elim fun i hi => ⟨A.U i, A.isOpen i, hi, A.k i, ⟨A.frame i⟩⟩

/-- In a topology for which the charts are frames they are homeomorphisms onto open sets that cover
the total space.  So there is only one such topology. -/
lemma top_unique (τ : TopologicalSpace (Pt Fib)) (hb : Continuous (Pt.base : Pt Fib → X))
    (h : ∀ i, ∃ φ : Frame K Fib (A.U i) (A.k i), φ.equiv = A.e i) : τ = A.top := by
  refine le_antisymm (fun S hS => ?_) (iSup_le fun i => ?_)
  · rw [isOpen_iff_mem_nhds]
    intro e he
    obtain ⟨i, hi⟩ := A.cover e.base
    obtain ⟨φ, hφ⟩ := h i
    have h1 := (A.isOpen_iff.1 hS i).preimage (φ.homeo hb).symm.continuous
    have h2 := ((A.isOpen i).preimage hb).isOpenMap_subtypeVal _ h1
    have hs : ∀ e' : {e : Pt Fib // e.base ∈ A.U i},
        A.chart i ((φ.homeo hb).symm e') = e'.1 := fun e' => by
      change (⟨e'.1.base, A.e i ⟨_, e'.2⟩ ((φ.equiv ⟨_, e'.2⟩).symm e'.1.vec)⟩ : Pt Fib) = e'.1
      rw [hφ, LinearEquiv.apply_symm_apply]
    refine Filter.mem_of_superset (h2.mem_nhds ⟨⟨e, hi⟩, ?_, rfl⟩) ?_
    · change A.chart i _ ∈ S
      rw [hs]; exact he
    · rintro _ ⟨e', he', rfl⟩
      have : A.chart i _ ∈ S := he'
      rw [hs] at this; exact this
  · obtain ⟨φ, hφ⟩ := h i
    refine continuous_iff_coinduced_le.1 (φ.cont.congr fun q => ?_)
    rw [hφ]; rfl

end Atlas

/-- A family of linear bijections that has constant matrices in frames is an isomorphism. -/
noncomputable def isoOfConst {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X}
    (L : ∀ x, E.Fib x ≃ₗ[K] F.Fib x)
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k l, ∃ (φ : E.FrameOn U k) (φ' : F.FrameOn U l)
      (M : (Fin k → K) →ₗ[K] (Fin l → K)), ∀ (x : U) v, L x (φ.equiv x v) = φ'.equiv x (M v)) :
    Iso E F :=
  have hc := continuous_of_matrices (fun x => (L x).toLinearMap) fun x => by
    obtain ⟨U, hU, hx, k, l, φ, φ', M, hM⟩ := h x
    exact ⟨U, hU, hx, k, l, φ, φ', fun _ => LinearMap.toMatrix' M, continuous_const,
      fun x v => by rw [LinearMap.toMatrix'_mulVec]; exact hM x v⟩
  { lin := L
    cont := hc
    cont_symm := by
      obtain ⟨g, hg⟩ := iso_of_bijective (⟨fun x => (L x).toLinearMap, hc⟩ : Hom E F)
        fun x => (L x).bijective
      have : g.lin = L := funext fun x => LinearEquiv.ext (hg x)
      exact this ▸ g.cont_symm }

/-! ### Tensor products of matrices -/

/-- `K^{kl} = K^k ⊗ K^l`, by the basis of all `e_i ⊗ e_j`. -/
noncomputable def kronL (K : Type t) [RCLike K] (k l : ℕ) :
    (Fin (k * l) → K) ≃ₗ[K] (Fin k → K) ⊗[K] (Fin l → K) :=
  (((Pi.basisFun K (Fin k)).tensorProduct (Pi.basisFun K (Fin l))).reindex
    finProdFinEquiv).equivFun.symm

lemma kronL_symm_tmul {k l : ℕ} (a : Fin k → K) (b : Fin l → K) (n : Fin (k * l)) :
    (kronL K k l).symm (a ⊗ₜ b) n =
      a (finProdFinEquiv.symm n).1 * b (finProdFinEquiv.symm n).2 := by
  simp [kronL, mul_comm]

/-- The matrix `A ⊗ B`; its entries are the products of an entry of `A` and an entry of `B`. -/
def kron {k k' l l' : ℕ} (A : Matrix (Fin k') (Fin k) K) (B : Matrix (Fin l') (Fin l) K) :
    Matrix (Fin (k' * l')) (Fin (k * l)) K := fun m n =>
  A (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm n).1 *
    B (finProdFinEquiv.symm m).2 (finProdFinEquiv.symm n).2

/-- `A ⊗ B` is the matrix of `u ⊗ v ↦ Au ⊗ Bv`. -/
lemma kronL_mulVec {k k' l l' : ℕ} (A : Matrix (Fin k') (Fin k) K) (B : Matrix (Fin l') (Fin l) K)
    (w : Fin (k * l) → K) :
    kronL K k' l' (kron A B *ᵥ w) = map A.mulVecLin B.mulVecLin (kronL K k l w) := by
  rw [← LinearEquiv.eq_symm_apply]
  obtain ⟨s, rfl⟩ := (kronL K k l).symm.surjective w
  rw [LinearEquiv.apply_symm_apply]
  induction s using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Matrix.mulVec_add, ha, hb]
  | tmul a b =>
    funext m
    rw [map_tmul, kronL_symm_tmul, Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type]
    simp only [kron, kronL_symm_tmul, Equiv.symm_apply_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma continuous_kron {Z : Type*} [TopologicalSpace Z] {k k' l l' : ℕ}
    {A : Z → Matrix (Fin k') (Fin k) K} {B : Z → Matrix (Fin l') (Fin l) K} (hA : Continuous A)
    (hB : Continuous B) : Continuous fun z => kron (A z) (B z) :=
  continuous_pi fun _ => continuous_pi fun _ =>
    (hA.matrix_elem _ _).mul (hB.matrix_elem _ _)

/-! ### The tensor product of two bundles -/

variable (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X)

/-- A pair of frames of `E` and `F` over the same open set. -/
structure FramePair where
  U : Set X
  isOpen : IsOpen U
  k : ℕ
  l : ℕ
  φ : E.FrameOn U k
  ψ : F.FrameOn U l

variable {E F}

/-- On each fibre `u ⊗ v ↦ φ(x, u) ⊗ ψ(x, v)`. -/
noncomputable def tensorEquiv {U : Set X} {k l : ℕ} (φ : E.FrameOn U k) (ψ : F.FrameOn U l)
    (x : U) : (Fin (k * l) → K) ≃ₗ[K] E.Fib x ⊗[K] F.Fib x :=
  (kronL K k l).trans (TensorProduct.congr (φ.equiv x) (ψ.equiv x))

/-- `(φ' ⊗ ψ')(x, w) = (φ ⊗ ψ)(x, (g(x) ⊗ h(x)) w)`. -/
lemma tensorEquiv_mulVec {E' F' : VBundle K X} {x : X} {U U' : Set X} (hx : x ∈ U) (hx' : x ∈ U')
    {k k' l l' : ℕ} (φ : E.FrameOn U k) (ψ : F.FrameOn U l) (φ' : E'.FrameOn U' k')
    (ψ' : F'.FrameOn U' l') (f : E'.Fib x →ₗ[K] E.Fib x) (g : F'.Fib x →ₗ[K] F.Fib x)
    (A : Matrix (Fin k) (Fin k') K) (B : Matrix (Fin l) (Fin l') K)
    (hA : ∀ v, f (φ'.equiv ⟨x, hx'⟩ v) = φ.equiv ⟨x, hx⟩ (A *ᵥ v))
    (hB : ∀ v, g (ψ'.equiv ⟨x, hx'⟩ v) = ψ.equiv ⟨x, hx⟩ (B *ᵥ v)) (w : Fin (k' * l') → K) :
    map f g (tensorEquiv φ' ψ' ⟨x, hx'⟩ w) = tensorEquiv φ ψ ⟨x, hx⟩ (kron A B *ᵥ w) := by
  simp only [tensorEquiv, LinearEquiv.trans_apply, kronL_mulVec]
  induction kronL K k' l' w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [hA, hB]

variable (E F)

/-- The charts `φ ⊗ ψ` of the fibres `E_x ⊗ F_x`. -/
noncomputable def tensorAtlas :
    Atlas K (fun x => E.Fib x ⊗[K] F.Fib x) (FramePair E F) where
  U i := i.U
  isOpen i := i.isOpen
  cover x := by
    obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames E F x
    exact ⟨⟨U, hU, k, l, φ, ψ⟩, hx⟩
  k i := i.k * i.l
  e i := tensorEquiv i.φ i.ψ
  trans i j := by
    refine ⟨fun x => kron
      (matrixOf (Iso.refl E).toHom (j.φ.restrict inter_subset_right)
        (i.φ.restrict inter_subset_left) x)
      (matrixOf (Iso.refl F).toHom (j.ψ.restrict inter_subset_right)
        (i.ψ.restrict inter_subset_left) x),
      continuous_kron (continuous_matrixOf _ _ _) (continuous_matrixOf _ _ _), fun x v => ?_⟩
    refine Eq.trans ?_ (tensorEquiv_mulVec x.2.1 x.2.2 i.φ i.ψ j.φ j.ψ LinearMap.id LinearMap.id
      _ _ (matrixOf_spec (Iso.refl E).toHom (j.φ.restrict inter_subset_right)
        (i.φ.restrict inter_subset_left) x)
      (matrixOf_spec (Iso.refl F).toHom (j.ψ.restrict inter_subset_right)
        (i.ψ.restrict inter_subset_left) x) v)
    rw [TensorProduct.map_id]; rfl

/-- `top.bundles.tensor`: the bundle `E ⊗ F`. -/
noncomputable def tensor : VBundle K X := (tensorAtlas E F).bundle

variable {E F}

/-- The frame `φ ⊗ ψ` of `E ⊗ F`. -/
noncomputable def tensorFrame {U : Set X} (hU : IsOpen U) {k l : ℕ} (φ : E.FrameOn U k)
    (ψ : F.FrameOn U l) : (tensor E F).FrameOn U (k * l) :=
  (tensorAtlas E F).frame ⟨U, hU, k, l, φ, ψ⟩

lemma tensorFrame_equiv {U : Set X} (hU : IsOpen U) {k l : ℕ} (φ : E.FrameOn U k)
    (ψ : F.FrameOn U l) (x : U) (w : Fin (k * l) → K) :
    (tensorFrame hU φ ψ).equiv x w =
      TensorProduct.congr (φ.equiv x) (ψ.equiv x) (kronL K k l w) := rfl

/-! ### Collapsing a subset -/

/-- Two points are equivalent if they are equal or both in `A`. -/
@[instance_reducible] def collapse {X : Type u} (A : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by rintro x y (rfl | ⟨h, h'⟩); exacts [.inl rfl, .inr ⟨h', h⟩]
      trans := by
        rintro x y z (rfl | ⟨h, h'⟩) (rfl | ⟨k, k'⟩)
        exacts [.inl rfl, .inr ⟨k, k'⟩, .inr ⟨h, h'⟩, .inr ⟨h, k'⟩] }

/-- The space `X/A` with the quotient topology. -/
def Coll {X : Type u} (A : Set X) : Type u := Quotient (collapse A)

instance (A : Set X) : TopologicalSpace (Coll A) :=
  inferInstanceAs (TopologicalSpace (Quotient (collapse A)))

/-- The projection `q : X → X/A`. -/
def collMap (A : Set X) : C(X, Coll A) := ⟨Quotient.mk (collapse A), continuous_quotient_mk'⟩

lemma collMap_eq_iff {A : Set X} {x y : X} :
    collMap A x = collMap A y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) :=
  Quotient.eq (r := collapse A)

lemma collMap_surjective (A : Set X) : Function.Surjective (collMap A) := Quotient.mk_surjective

lemma isQuotientMap_collMap (A : Set X) : IsQuotientMap (collMap A) := isQuotientMap_quotient_mk'

end Arche.Lessons.KTheory.Shared
