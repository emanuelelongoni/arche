import Arche.Lessons.VectorBundles.Shared
import Mathlib.Topology.Algebra.Group.Matrix

/-! `top.bundles.cocycles.proof`: bundle maps and bundles by families of matrices. -/

namespace Arche.Lessons.VectorBundles.Cocycles

open Set Topology Matrix Shared VBundle

universe u v w t z

variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X]
  {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X} {U : Set X} {k l : ℕ}

/-! ### Step 1: maps in frames -/

/-- The matrix `A(x)` with `ψ(φ(x, v)) = φ'(x, A(x) v)`. -/
noncomputable def matrixOf (f : Hom E F) (φ : E.FrameOn U k) (φ' : F.FrameOn U l) (x : U) :
    Matrix (Fin l) (Fin k) K :=
  LinearMap.toMatrix' ((φ'.equiv x).symm.toLinearMap ∘ₗ f.lin x ∘ₗ (φ.equiv x).toLinearMap)

lemma matrixOf_spec (f : Hom E F) (φ : E.FrameOn U k) (φ' : F.FrameOn U l) (x : U)
    (v : Fin k → K) : f.lin x (φ.equiv x v) = φ'.equiv x (matrixOf f φ φ' x *ᵥ v) := by
  rw [matrixOf, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']; simp

/-- The columns are the second components of `φ'⁻¹(ψ(φ(x, e_l)))`, so they are continuous. -/
lemma continuous_matrixOf (f : Hom E F) (φ : E.FrameOn U k) (φ' : F.FrameOn U l) :
    Continuous (matrixOf f φ φ') := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : Continuous fun x : U => f.map (φ.map (x, Pi.single j 1)) :=
    f.cont.comp (φ.cont.comp (continuous_id.prodMk continuous_const))
  refine ((continuous_apply i).comp (φ'.cont_symm.comp
    (h.subtype_mk fun x => x.2))).congr fun x => ?_
  simp only [matrixOf, LinearMap.toMatrix'_apply, Hom.map, Frame.map]
  rfl

/-- The inverse of a continuous family of invertible matrices is continuous: its entries are
quotients of polynomials. -/
lemma continuous_inverse {Z : Type*} [TopologicalSpace Z] {A : Z → Matrix (Fin k) (Fin k) K}
    (hA : Continuous A) (h : ∀ z, IsUnit (A z)) : Continuous fun z => (A z)⁻¹ := by
  have hd : ∀ z, (A z).det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 (h z)).ne_zero
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hA.matrix_det.inv₀ hd).smul hA.matrix_adjugate

/-- A continuous family of invertible matrices as a map to `GL_k(K)`. -/
lemma exists_toGL {Z : Type*} [TopologicalSpace Z] {A : Z → Matrix (Fin k) (Fin k) K}
    (hA : Continuous A) (h : ∀ z, IsUnit (A z)) :
    ∃ g : C(Z, GL (Fin k) K), ∀ z, (g z : Matrix (Fin k) (Fin k) K) = A z := by
  refine ⟨⟨fun z => (h z).unit, Units.continuous_iff.2 ⟨hA, ?_⟩⟩, fun z => rfl⟩
  refine (continuous_inverse hA h).congr fun z => ?_
  exact (Matrix.coe_units_inv (h z).unit).symm

/-- A family of linear maps is continuous if it is given in frames by continuous matrices. -/
lemma continuous_of_matrices (L : ∀ x, E.Fib x →ₗ[K] F.Fib x)
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k l, ∃ (φ : E.FrameOn U k) (φ' : F.FrameOn U l)
      (A : U → Matrix (Fin l) (Fin k) K), Continuous A ∧
        ∀ (x : U) v, L x (φ.equiv x v) = φ'.equiv x (A x *ᵥ v)) :
    Continuous fun e : E.Total => (⟨e.base, L e.base e.vec⟩ : F.Total) := by
  refine continuous_of_frames fun x => ?_
  obtain ⟨U, hU, hx, k, l, φ, φ', A, hA, hL⟩ := h x
  refine ⟨U, hU, hx, k, φ, ?_⟩
  refine (φ'.cont.comp (continuous_fst.prodMk
    ((hA.comp continuous_fst).matrix_mulVec continuous_snd))).congr fun q => ?_
  exact congrArg (Pt.mk (Fib := F.Fib) (q.1 : X)) (hL q.1 q.2).symm

lemma isUnit_matrixOf (f : Hom E F) (φ : E.FrameOn U k) (φ' : F.FrameOn U k) (x : U)
    (h : Function.Bijective (f.lin x)) : IsUnit (matrixOf f φ φ' x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  apply (φ.equiv x).injective
  apply h.1
  rw [matrixOf_spec f φ φ', matrixOf_spec f φ φ']
  exact congrArg _ hvw

/-- `top.bundles.cocycles.proof`, part (a): a bundle map that is bijective on each fibre is an
isomorphism. -/
theorem iso_of_bijective (f : Hom E F) (h : ∀ x, Function.Bijective (f.lin x)) :
    ∃ g : Iso E F, ∀ x e, g.lin x e = f.lin x e := by
  refine ⟨⟨fun x => LinearEquiv.ofBijective (f.lin x) (h x), f.cont, ?_⟩, fun x e => rfl⟩
  refine continuous_of_matrices
    (fun x => (LinearEquiv.ofBijective (f.lin x) (h x)).symm.toLinearMap) fun x => ?_
  obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨φ'⟩⟩ := exists_frames E F x
  obtain rfl : k = l := by
    rw [← φ.finrank_eq hx, ← φ'.finrank_eq hx]
    exact (LinearEquiv.ofBijective (f.lin x) (h x)).finrank_eq
  have hA : ∀ x, IsUnit (matrixOf f φ φ' x) := fun x => isUnit_matrixOf f φ φ' x (h x)
  refine ⟨U, hU, hx, k, k, φ', φ, fun x => (matrixOf f φ φ' x)⁻¹,
    continuous_inverse (continuous_matrixOf f φ φ') hA, fun x w => ?_⟩
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
    matrixOf_spec f φ φ', Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hA x)), Matrix.one_mulVec]

lemma isom_of_bijective (f : Hom E F) (h : ∀ x, Function.Bijective (f.lin x)) : Isom E F :=
  (iso_of_bijective f h).elim fun g _ => ⟨g⟩

/-! ### Step 2: the cocycle of a bundle -/

variable {ι : Type z} {U : ι → Set X}

/-- A cocycle for the sets `U i` with values in `GL_k(K)`. -/
@[ext] structure Cocycle (K : Type*) [RCLike K] (U : ι → Set X) (k : ℕ) where
  g : ∀ i j, C(↥(U i ∩ U j), GL (Fin k) K)
  mul : ∀ i j l x (hi : x ∈ U i) (hj : x ∈ U j) (hl : x ∈ U l),
    g i j ⟨x, hi, hj⟩ * g j l ⟨x, hj, hl⟩ = g i l ⟨x, hi, hl⟩

/-- `φ_j(x, v) = φ_i(x, g_ij(x) v)`. -/
def Belongs (φ : ∀ i, E.FrameOn (U i) k) (c : Cocycle K U k) : Prop :=
  ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) v,
    (φ j).equiv ⟨x, hj⟩ v = (φ i).equiv ⟨x, hi⟩ ((c.g i j ⟨x, hi, hj⟩).1 *ᵥ v)

/-- `top.bundles.cocycles.proof`, part (b), first sentence. -/
theorem existsUnique_cocycle (φ : ∀ i, E.FrameOn (U i) k) : ∃! c : Cocycle K U k, Belongs φ c := by
  -- the matrices of the identity in the two frames
  let A : ∀ i j, ↥(U i ∩ U j) → Matrix (Fin k) (Fin k) K := fun i j =>
    matrixOf (Iso.refl E).toHom ((φ j).restrict inter_subset_right)
      ((φ i).restrict inter_subset_left)
  have hA : ∀ i j x, IsUnit (A i j x) := fun i j x =>
    isUnit_matrixOf _ _ _ x (LinearEquiv.bijective _)
  have hs : ∀ i j (x : ↥(U i ∩ U j)) v,
      (φ j).equiv ⟨x, x.2.2⟩ v = (φ i).equiv ⟨x, x.2.1⟩ (A i j x *ᵥ v) := fun i j x v =>
    matrixOf_spec (Iso.refl E).toHom ((φ j).restrict inter_subset_right)
      ((φ i).restrict inter_subset_left) x v
  choose g hg using fun i j => exists_toGL (continuous_matrixOf _ _ _) (hA i j)
  refine ⟨⟨g, fun i j l x hi hj hl => ?_⟩, fun i j x hi hj v => ?_, fun c hc => ?_⟩
  · apply Units.ext
    apply Matrix.mulVec_injective
    funext v
    apply ((φ i).equiv ⟨x, hi⟩).injective
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hg, hg]
    exact ((hs i j ⟨x, hi, hj⟩ _).symm.trans (hs j l ⟨x, hj, hl⟩ v).symm).trans
      (hs i l ⟨x, hi, hl⟩ v)
  · rw [hg]; exact hs i j ⟨x, hi, hj⟩ v
  · ext1
    funext i j
    ext1 x
    apply Units.ext
    apply Matrix.mulVec_injective
    funext v
    apply ((φ i).equiv ⟨x, x.2.1⟩).injective
    change _ = (φ i).equiv ⟨x, x.2.1⟩ ((g i j x).1 *ᵥ v)
    rw [hg, ← hs i j x v]
    exact (hc i j x x.2.1 x.2.2 v).symm

/-! ### Step 3: the bundle of a cocycle -/

namespace Cocycle

variable (c : Cocycle K U k)

lemma g_self (i : ι) (x : X) (hi : x ∈ U i) : c.g i i ⟨x, hi, hi⟩ = 1 := by
  simpa using c.mul i i i x hi hi hi

lemma g_symm (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    c.g j i ⟨x, hj, hi⟩ = (c.g i j ⟨x, hi, hj⟩)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, c.mul j i j x hj hi hj, c.g_self j x hj]

/-- The equivalence of the pairs over `x`: `(j, v) ~ (i, g_ij(x) v)`. -/
def rel (x : X) : Setoid ({i // x ∈ U i} × (Fin k → K)) where
  r p q := q.2 = (c.g q.1 p.1 ⟨x, q.1.2, p.1.2⟩).1 *ᵥ p.2
  iseqv :=
    { refl := fun p => by rw [c.g_self _ x p.1.2]; simp
      symm := fun {p q} h => by
        rw [h, Matrix.mulVec_mulVec, ← Units.val_mul, c.mul _ _ _ x p.1.2 q.1.2 p.1.2, c.g_self _ x p.1.2]
        simp
      trans := fun {p q r} h h' => by
        rw [h', h, Matrix.mulVec_mulVec, ← Units.val_mul, c.mul _ _ _ x r.1.2 q.1.2 p.1.2] }

/-- The classes over `x`. -/
def Fib (x : X) := Quotient (c.rel x)

/-- The class of the pair `(x, v)` in the set with the number `i`. -/
def cls (i : ι) (x : X) (hi : x ∈ U i) (v : Fin k → K) : c.Fib x :=
  Quotient.mk (c.rel x) (⟨i, hi⟩, v)

lemma cls_eq_iff {i j : ι} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) (v w : Fin k → K) :
    c.cls j x hj v = c.cls i x hi w ↔ w = (c.g i j ⟨x, hi, hj⟩).1 *ᵥ v :=
  Quotient.eq (r := c.rel x)

/-- `v ↦ [(x, v)]` is a bijection from `K^k` to the classes over `x`. -/
noncomputable def clsEquiv (i : ι) (x : X) (hi : x ∈ U i) : (Fin k → K) ≃ c.Fib x :=
  Equiv.ofBijective (c.cls i x hi) ⟨fun v w h => by
    have := (c.cls_eq_iff hi hi v w).1 h
    rw [c.g_self i x hi] at this; simpa using this.symm, fun e => by
    induction e using Quotient.inductionOn with
    | h p => exact ⟨_, ((c.cls_eq_iff hi p.1.2 p.2 _).2 rfl).symm⟩⟩

/-- The quotient topology of the disjoint union of the sets `U_i × K^k`. -/
instance top : TopologicalSpace (Pt c.Fib) :=
  .coinduced (fun p : Σ i, U i × (Fin k → K) => ⟨p.2.1, c.cls p.1 p.2.1 p.2.1.2 p.2.2⟩)
    inferInstance

variable (cover : ∀ x, ∃ i, x ∈ U i)

/-- The vector space structure on the classes, by one of the frames. -/
@[instance_reducible] noncomputable def acg (x : X) : AddCommGroup (c.Fib x) :=
  (c.clsEquiv _ x (cover x).choose_spec).symm.addCommGroup

@[instance_reducible] noncomputable def mod (x : X) : letI := c.acg cover x; Module K (c.Fib x) :=
  letI := c.acg cover x
  (c.clsEquiv _ x (cover x).choose_spec).symm.addEquiv.module K

/-- The structure does not depend on the frame, because the `g_ij(x)` are linear. -/
noncomputable def lin (i : ι) (x : X) (hi : x ∈ U i) :
    letI := c.acg cover x; letI := c.mod cover x; (Fin k → K) ≃ₗ[K] c.Fib x :=
  letI := c.acg cover x
  letI := c.mod cover x
  let e : (Fin k → K) ≃ₗ[K] c.Fib x :=
    ((c.clsEquiv _ x (cover x).choose_spec).symm.addEquiv.linearEquiv K).symm
  have key : ∀ v, c.cls i x hi v =
      e ((c.g (cover x).choose i ⟨x, (cover x).choose_spec, hi⟩).1 *ᵥ v) := fun v =>
    (c.cls_eq_iff (cover x).choose_spec hi v _).2 rfl
  { c.clsEquiv i x hi with
    map_add' := fun v w => by
      change c.cls i x hi _ = c.cls i x hi _ + c.cls i x hi _
      rw [key, key, key, Matrix.mulVec_add, map_add]
    map_smul' := fun a v => by
      change c.cls i x hi _ = a • c.cls i x hi _
      rw [key, key, Matrix.mulVec_smul, map_smul] }

variable (hU : ∀ i, IsOpen (U i))

/-- `φ_i : U_i × K^k → π⁻¹(U_i)`. -/
def chart (i : ι) (q : U i × (Fin k → K)) : Pt c.Fib := ⟨q.1, c.cls i q.1 q.1.2 q.2⟩

lemma continuous_chart (i : ι) : Continuous (c.chart i) :=
  Continuous.comp (g := fun p : Σ i, U i × (Fin k → K) =>
    (⟨p.2.1, c.cls p.1 p.2.1 p.2.1.2 p.2.2⟩ : Pt c.Fib)) continuous_coinduced_rng
    (continuous_sigmaMk (σ := fun i => U i × (Fin k → K)) (i := i))

include hU in
/-- The map `φ_i` is open. -/
lemma isOpenMap_chart (i : ι) : IsOpenMap (c.chart i) := by
  intro W hW
  rw [isOpen_coinduced, isOpen_sigma_iff]
  intro j
  -- the pairs `(x, v)` with `x ∈ U_i ∩ U_j` and `(x, g_ij(x) v) ∈ W`
  let O : Set (U j × (Fin k → K)) := {q | (q.1 : X) ∈ U i}
  have hO : IsOpen O := (hU i).preimage (continuous_subtypeVal.comp continuous_fst)
  let t : O → U i × (Fin k → K) := fun q =>
    (⟨q.1.1, q.2⟩, (c.g i j ⟨q.1.1, q.2, q.1.1.2⟩).1 *ᵥ q.1.2)
  have hx : Continuous fun q : O => (q.1.1 : X) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
  have ht : Continuous t := by
    refine (hx.subtype_mk _).prodMk (Continuous.matrix_mulVec ?_
      (continuous_snd.comp continuous_subtypeVal))
    exact Units.continuous_val.comp ((c.g i j).continuous.comp (hx.subtype_mk _))
  convert hO.isOpenMap_subtypeVal _ (hW.preimage ht) using 1
  ext q
  constructor
  · rintro ⟨⟨⟨y, hy⟩, w⟩, hw, he⟩
    obtain ⟨⟨x, hxj⟩, v⟩ := q
    simp only [chart, Pt.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    refine ⟨⟨(⟨y, hxj⟩, v), hy⟩, ?_, rfl⟩
    have := (c.cls_eq_iff hy hxj v w).1 (eq_of_heq he).symm
    change (_, _) ∈ W
    rw [← this]; exact hw
  · rintro ⟨⟨q, hq⟩, hw, rfl⟩
    refine ⟨t ⟨q, hq⟩, hw, ?_⟩
    simp only [chart, t]
    congr 1
    exact ((c.cls_eq_iff hq q.1.2 q.2 _).2 rfl).symm

lemma continuous_base : Continuous (Pt.base : Pt c.Fib → X) :=
  continuous_coinduced_dom.2 (continuous_sigma fun _ => continuous_subtypeVal.comp continuous_fst)

/-- The frame `φ_i`. -/
noncomputable def frame (i : ι) :
    letI := c.acg cover; letI := c.mod cover; Frame K c.Fib (U i) k :=
  letI := c.acg cover
  letI := c.mod cover
  Frame.ofHomeo
    ((Equiv.ofBijective (fun q => (⟨c.chart i q, q.1.2⟩ : {e : Pt c.Fib // e.base ∈ U i}))
      ⟨fun q r h => by
        obtain ⟨⟨x, hx⟩, v⟩ := q
        obtain ⟨⟨y, hy⟩, w⟩ := r
        simp only [chart, Subtype.mk.injEq, Pt.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [(c.clsEquiv i x hx).injective (eq_of_heq h)],
      fun e => ⟨(⟨e.1.base, e.2⟩, (c.clsEquiv i _ e.2).symm e.1.vec), Subtype.ext (by
        change (⟨e.1.base, c.clsEquiv i _ e.2 _⟩ : Pt c.Fib) = _
        rw [Equiv.apply_symm_apply])⟩⟩).toHomeomorphOfContinuousOpen
      ((c.continuous_chart i).subtype_mk _) ((c.isOpenMap_chart hU i).subtype_mk _))
    (fun x => c.lin cover i x x.2) (fun _ _ => rfl)

/-- The vector bundle of a cocycle. -/
noncomputable def bundle : VBundle K X where
  Fib := c.Fib
  acg := c.acg cover
  mod := c.mod cover
  top := c.top
  cont_base := c.continuous_base
  exists_frame x := (cover x).elim fun i hi => ⟨U i, hU i, hi, k, ⟨c.frame cover hU i⟩⟩

/-- Its frames. -/
noncomputable def frames (i : ι) : (c.bundle cover hU).FrameOn (U i) k := c.frame cover hU i

lemma belongs : Belongs (c.frames cover hU) c := fun _ _ _ hi hj v =>
  (c.cls_eq_iff hi hj v _).2 rfl

end Cocycle

/-- `top.bundles.cocycles.proof`, part (b), second sentence. -/
theorem exists_bundle (hU : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i) (c : Cocycle K U k) :
    ∃ E : VBundle.{u, max t z} K X, E.HasRank k ∧ ∃ φ : ∀ i, E.FrameOn (U i) k, Belongs φ c :=
  ⟨c.bundle cover hU, fun x => (cover x).elim fun i hi => (c.frames cover hU i).finrank_eq hi,
    c.frames cover hU, c.belongs cover hU⟩

/-! ### Step 4: isomorphic bundles -/

/-- Linear maps on the fibres over `U_i` that agree on the intersections give a bundle map. -/
lemma glue (cover : ∀ x, ∃ i, x ∈ U i) (L : ∀ i (x : U i), E.Fib x →ₗ[K] F.Fib x)
    (h : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), L i ⟨x, hi⟩ = L j ⟨x, hj⟩) :
    ∃ M : ∀ x, E.Fib x →ₗ[K] F.Fib x, ∀ i (x : U i), M x = L i x :=
  ⟨fun x => L _ ⟨x, (cover x).choose_spec⟩, fun _ x => h _ _ x _ x.2⟩

/-- `top.bundles.cocycles.proof`, part (c). -/
theorem isom_iff (hU : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    {φ : ∀ i, E.FrameOn (U i) k} {φ' : ∀ i, F.FrameOn (U i) k} {g h : Cocycle K U k}
    (hg : Belongs φ g) (hh : Belongs φ' h) :
    Isom E F ↔ ∃ a : ∀ i, C(U i, GL (Fin k) K), ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      h.g i j ⟨x, hi, hj⟩ = a i ⟨x, hi⟩ * g.g i j ⟨x, hi, hj⟩ * (a j ⟨x, hj⟩)⁻¹ := by
  constructor
  · rintro ⟨ψ⟩
    choose a ha using fun i => exists_toGL (continuous_matrixOf ψ.toHom (φ i) (φ' i))
      fun x => isUnit_matrixOf ψ.toHom (φ i) (φ' i) x (ψ.lin x).bijective
    have hs : ∀ i (x : U i) v, ψ.lin x ((φ i).equiv x v) = (φ' i).equiv x ((a i x).1 *ᵥ v) :=
      fun i x v => by rw [ha]; exact matrixOf_spec ψ.toHom (φ i) (φ' i) x v
    refine ⟨a, fun i j x hi hj => ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    apply Matrix.mulVec_injective
    funext v
    apply ((φ' i).equiv ⟨x, hi⟩).injective
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
    calc (φ' i).equiv ⟨x, hi⟩ ((h.g i j ⟨x, hi, hj⟩).1 *ᵥ (a j ⟨x, hj⟩).1 *ᵥ v)
        = (φ' j).equiv ⟨x, hj⟩ ((a j ⟨x, hj⟩).1 *ᵥ v) := (hh i j x hi hj _).symm
      _ = ψ.lin x ((φ j).equiv ⟨x, hj⟩ v) := (hs j ⟨x, hj⟩ v).symm
      _ = ψ.lin x ((φ i).equiv ⟨x, hi⟩ ((g.g i j ⟨x, hi, hj⟩).1 *ᵥ v)) := by
          rw [hg i j x hi hj]
      _ = _ := hs i ⟨x, hi⟩ _
  · rintro ⟨a, ha⟩
    -- the map `φ_i(x, v) ↦ φ'_i(x, a_i(x) v)`
    let L : ∀ i (x : U i), E.Fib x →ₗ[K] F.Fib x := fun i x =>
      ((φ' i).equiv x).toLinearMap ∘ₗ (a i x).1.mulVecLin ∘ₗ ((φ i).equiv x).symm.toLinearMap
    have hL : ∀ i (x : U i) v, L i x ((φ i).equiv x v) = (φ' i).equiv x ((a i x).1 *ᵥ v) :=
      fun i x v => by simp [L]
    obtain ⟨M, hM⟩ := glue cover L fun i j x hi hj => by
      refine LinearMap.ext fun e => ?_
      obtain ⟨v, rfl⟩ := ((φ j).equiv ⟨x, hj⟩).surjective e
      have hag := ha i j x hi hj
      rw [eq_mul_inv_iff_mul_eq] at hag
      rw [hL j ⟨x, hj⟩, hh i j x hi hj, Matrix.mulVec_mulVec, ← Units.val_mul, hag,
        hg i j x hi hj, hL i ⟨x, hi⟩, Matrix.mulVec_mulVec, ← Units.val_mul]
    refine isom_of_bijective ⟨M, continuous_of_matrices M fun x => ?_⟩ fun x => ?_
    · obtain ⟨i, hi⟩ := cover x
      exact ⟨U i, hU i, hi, k, k, φ i, φ' i, fun x => (a i x).1,
        Units.continuous_val.comp (a i).continuous, fun x v => by rw [hM]; exact hL i x v⟩
    · obtain ⟨i, hi⟩ := cover x
      change Function.Bijective (M x)
      rw [hM i ⟨x, hi⟩]
      have hb : Function.Bijective (a i ⟨x, hi⟩).1.mulVec :=
        ⟨Matrix.mulVec_injective_of_isUnit (a i ⟨x, hi⟩).isUnit,
          Matrix.mulVec_surjective_iff_isUnit.2 (a i ⟨x, hi⟩).isUnit⟩
      exact ((φ' i).equiv ⟨x, hi⟩).bijective.comp
        (hb.comp ((φ i).equiv ⟨x, hi⟩).symm.bijective)

/-- `top.bundles.cocycles.proof`: parts (a), (b) and (c). -/
theorem cocycles (K : Type t) [RCLike K] (X : Type u) [TopologicalSpace X] :
    (∀ (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) (f : Hom E F),
      (∀ x, Function.Bijective (f.lin x)) → ∃ g : Iso E F, ∀ x e, g.lin x e = f.lin x e) ∧
    ∀ {ι : Type z} (U : ι → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) → ∀ k : ℕ,
      (∀ (E : VBundle.{u, v} K X) (φ : ∀ i, E.FrameOn (U i) k),
        ∃! c : Cocycle K U k, Belongs φ c) ∧
      (∀ c : Cocycle K U k, ∃ E : VBundle.{u, max t z} K X, E.HasRank k ∧
        ∃ φ : ∀ i, E.FrameOn (U i) k, Belongs φ c) ∧
      ∀ (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) (φ : ∀ i, E.FrameOn (U i) k)
        (φ' : ∀ i, F.FrameOn (U i) k) (g h : Cocycle K U k), Belongs φ g → Belongs φ' h →
        (Isom E F ↔ ∃ a : ∀ i, C(U i, GL (Fin k) K), ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
          h.g i j ⟨x, hi, hj⟩ = a i ⟨x, hi⟩ * g.g i j ⟨x, hi, hj⟩ * (a j ⟨x, hj⟩)⁻¹) :=
  ⟨fun _ _ => iso_of_bijective, fun _ hU cover _ => ⟨fun _ => existsUnique_cocycle,
    exists_bundle hU cover, fun _ _ _ _ _ _ => isom_iff hU cover⟩⟩

end Arche.Lessons.VectorBundles.Cocycles
