import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic

/-! Vector bundles of finite rank over `ℝ` or `ℂ`, as in `top.bundles.bundle`.

The total space of a bundle is the disjoint union `Pt Fib` of its fibres `Fib x`, with a topology
that belongs to the bundle.  Every map `π : E → X` has this form.  The rank may vary from point to
point.  A frame over `U` is a family of linear bijections `K^k → Fib x` for `x ∈ U` that is a
homeomorphism from `U × K^k` to `π⁻¹(U)` (`Frame.homeo`, `Frame.ofHomeo`). -/

namespace Arche.Lessons.VectorBundles.Shared

open Set Topology

universe u v w

/-- The disjoint union of a family of fibres: a point of the base and a vector over it. -/
structure Pt {X : Type u} (Fib : X → Type v) where
  base : X
  vec : Fib base

section Frames

variable (K : Type*) [RCLike K] {X : Type u} [TopologicalSpace X] (Fib : X → Type v)
  [∀ x, AddCommGroup (Fib x)] [∀ x, Module K (Fib x)] [TopologicalSpace (Pt Fib)]

/-- A frame over `U` of rank `k`. -/
structure Frame (U : Set X) (k : ℕ) where
  equiv : ∀ x : U, (Fin k → K) ≃ₗ[K] Fib x
  cont : Continuous fun q : U × (Fin k → K) => (⟨q.1, equiv q.1 q.2⟩ : Pt Fib)
  cont_symm : Continuous fun e : {e : Pt Fib // e.base ∈ U} =>
    (equiv ⟨e.1.base, e.2⟩).symm e.1.vec

end Frames

/-- `top.bundles.bundle`: a vector bundle over `X`. -/
structure VBundle (K : Type*) [RCLike K] (X : Type u) [TopologicalSpace X] where
  Fib : X → Type v
  [acg : ∀ x, AddCommGroup (Fib x)]
  [mod : ∀ x, Module K (Fib x)]
  [top : TopologicalSpace (Pt Fib)]
  cont_base : Continuous (Pt.base : Pt Fib → X)
  exists_frame : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k, Nonempty (Frame K Fib U k)

attribute [instance] VBundle.acg VBundle.mod VBundle.top

variable {K : Type*} [RCLike K] {X : Type u} [TopologicalSpace X]

namespace Frame

variable {Fib : X → Type v} [∀ x, AddCommGroup (Fib x)] [∀ x, Module K (Fib x)]
  [TopologicalSpace (Pt Fib)] {U V : Set X} {k l : ℕ}

/-- The map `(x, v) ↦ φ(x, v)` into the total space. -/
def map (φ : Frame K Fib U k) (q : U × (Fin k → K)) : Pt Fib := ⟨q.1, φ.equiv q.1 q.2⟩

@[simp] lemma map_base (φ : Frame K Fib U k) (q : U × (Fin k → K)) : (φ.map q).base = q.1 := rfl

lemma continuous_map (φ : Frame K Fib U k) : Continuous φ.map := φ.cont

/-- A frame as a homeomorphism from `U × K^k` to `π⁻¹(U)`. -/
def homeo (φ : Frame K Fib U k) (hb : Continuous (Pt.base : Pt Fib → X)) :
    U × (Fin k → K) ≃ₜ {e : Pt Fib // e.base ∈ U} where
  toFun q := ⟨φ.map q, q.1.2⟩
  invFun e := (⟨e.1.base, e.2⟩, (φ.equiv ⟨e.1.base, e.2⟩).symm e.1.vec)
  left_inv q := Prod.ext rfl ((φ.equiv q.1).symm_apply_apply q.2)
  right_inv e := by simp [map]
  continuous_toFun := φ.cont.subtype_mk _
  continuous_invFun := ((hb.comp continuous_subtypeVal).subtype_mk _).prodMk φ.cont_symm

/-- Conversely, a homeomorphism that is linear and bijective over each point is a frame. -/
def ofHomeo (h : U × (Fin k → K) ≃ₜ {e : Pt Fib // e.base ∈ U})
    (L : ∀ x : U, (Fin k → K) ≃ₗ[K] Fib x) (hL : ∀ x v, (h (x, v)).1 = ⟨x, L x v⟩) :
    Frame K Fib U k where
  equiv := L
  cont := (continuous_subtypeVal.comp h.continuous).congr fun q => hL q.1 q.2
  cont_symm := by
    refine (continuous_snd.comp h.symm.continuous).congr fun e => ?_
    have : h.symm e = (⟨e.1.base, e.2⟩, (L ⟨e.1.base, e.2⟩).symm e.1.vec) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (by rw [hL]; simp)
    simp [this]

/-- A map into the total space, over `U`, is continuous if its two components in the frame are. -/
lemma continuous_iff (φ : Frame K Fib U k) (hb : Continuous (Pt.base : Pt Fib → X))
    {Z : Type*} [TopologicalSpace Z] {f : Z → Pt Fib} (hf : ∀ z, (f z).base ∈ U) :
    Continuous f ↔ Continuous (fun z => (f z).base) ∧
      Continuous fun z => (φ.equiv ⟨(f z).base, hf z⟩).symm (f z).vec := by
  constructor
  · exact fun h => ⟨hb.comp h, φ.cont_symm.comp (h.subtype_mk hf)⟩
  · rintro ⟨h1, h2⟩
    refine (φ.cont.comp ((h1.subtype_mk hf).prodMk h2)).congr fun z => ?_
    simp

/-- A map out of the total space is continuous on `π⁻¹(U)` if it is so in the frame. -/
lemma continuousOn_iff (φ : Frame K Fib U k) (hb : Continuous (Pt.base : Pt Fib → X))
    {Z : Type*} [TopologicalSpace Z] {f : Pt Fib → Z} :
    ContinuousOn f (Pt.base ⁻¹' U) ↔ Continuous (f ∘ φ.map) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((φ.homeo hb).comp_continuous_iff' (f := (Pt.base ⁻¹' U).domRestrict f)).symm

/-- A frame over `U` restricts to every smaller set. -/
def restrict (φ : Frame K Fib U k) (h : V ⊆ U) : Frame K Fib V k where
  equiv x := φ.equiv ⟨x, h x.2⟩
  cont := φ.cont.comp ((continuous_inclusion h).prodMap continuous_id)
  cont_symm := φ.cont_symm.comp
    (continuous_subtypeVal.subtype_mk fun e : {e : Pt Fib // e.base ∈ V} => h e.2)

/-- The rank of a frame is the dimension of the fibre. -/
lemma finrank_eq (φ : Frame K Fib U k) {x : X} (hx : x ∈ U) : Module.finrank K (Fib x) = k := by
  rw [← (φ.equiv ⟨x, hx⟩).finrank_eq]; simp

end Frame

namespace VBundle

/-- The total space. -/
abbrev Total (E : VBundle.{u, v} K X) := Pt E.Fib

/-- `E` has the rank `k`. -/
def HasRank (E : VBundle.{u, v} K X) (k : ℕ) : Prop := ∀ x, Module.finrank K (E.Fib x) = k

/-- A frame of `E` over `U`. -/
abbrev FrameOn (E : VBundle.{u, v} K X) (U : Set X) (k : ℕ) := Frame K E.Fib U k

variable {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X}

/-- Continuity on the total space is checked in frames around each point. -/
lemma continuous_of_frames {Z : Type*} [TopologicalSpace Z] {f : E.Total → Z}
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k, ∃ φ : E.FrameOn U k, Continuous (f ∘ φ.map)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro e
  obtain ⟨U, hU, hx, k, φ, hφ⟩ := h e.base
  exact ((φ.continuousOn_iff E.cont_base).2 hφ).continuousAt ((hU.preimage E.cont_base).mem_nhds hx)

lemma HasRank.exists_frame (h : E.HasRank n) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (E.FrameOn U n) := by
  obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame x
  obtain rfl : k = n := (φ.finrank_eq hx).symm.trans (h x)
  exact ⟨U, hU, hx, ⟨φ⟩⟩

instance finite_fib (E : VBundle.{u, v} K X) (x : X) : Module.Finite K (E.Fib x) := by
  obtain ⟨U, -, hx, k, ⟨φ⟩⟩ := E.exists_frame x
  exact Module.Finite.equiv (φ.equiv ⟨x, hx⟩)

/-- A common neighbourhood with frames of both bundles. -/
lemma exists_frames (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k l, Nonempty (E.FrameOn U k) ∧ Nonempty (F.FrameOn U l) := by
  obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame x
  obtain ⟨V, hV, hy, l, ⟨ψ⟩⟩ := F.exists_frame x
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hy⟩, k, l, ⟨φ.restrict inter_subset_left⟩,
    ⟨ψ.restrict inter_subset_right⟩⟩

/-- A bundle map. -/
structure Hom (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) where
  lin : ∀ x, E.Fib x →ₗ[K] F.Fib x
  cont : Continuous fun e : E.Total => (⟨e.base, lin e.base e.vec⟩ : F.Total)

/-- The map of the total spaces. -/
def Hom.map (f : Hom E F) (e : E.Total) : F.Total := ⟨e.base, f.lin e.base e.vec⟩

/-- An isomorphism: a bijective bundle map with a continuous inverse. -/
structure Iso (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) where
  lin : ∀ x, E.Fib x ≃ₗ[K] F.Fib x
  cont : Continuous fun e : E.Total => (⟨e.base, lin e.base e.vec⟩ : F.Total)
  cont_symm : Continuous fun e : F.Total => (⟨e.base, (lin e.base).symm e.vec⟩ : E.Total)

/-- `E ≅ F`. -/
def Isom (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) : Prop := Nonempty (Iso E F)

def Iso.toHom (f : Iso E F) : Hom E F := ⟨fun x => (f.lin x).toLinearMap, f.cont⟩

def Iso.refl (E : VBundle.{u, v} K X) : Iso E E :=
  ⟨fun _ => LinearEquiv.refl K _, continuous_id, continuous_id⟩

def Iso.symm (f : Iso E F) : Iso F E := ⟨fun x => (f.lin x).symm, f.cont_symm, f.cont⟩

def Iso.trans {G : VBundle K X} (f : Iso E F) (g : Iso F G) : Iso E G :=
  ⟨fun x => (f.lin x).trans (g.lin x), g.cont.comp f.cont, f.cont_symm.comp g.cont_symm⟩

lemma Isom.refl (E : VBundle.{u, v} K X) : Isom E E := ⟨Iso.refl E⟩
lemma Isom.symm (h : Isom E F) : Isom F E := h.map Iso.symm
lemma Isom.trans {G : VBundle K X} (h : Isom E F) (h' : Isom F G) : Isom E G :=
  h.elim fun f => h'.map fun g => f.trans g

lemma Isom.hasRank {n : ℕ} (h : Isom E F) (hE : E.HasRank n) : F.HasRank n :=
  fun x => h.elim fun f => (f.lin x).finrank_eq.symm.trans (hE x)

/-- An isomorphism carries frames to frames. -/
def Iso.frame (f : Iso E F) {U : Set X} {k : ℕ} (φ : E.FrameOn U k) : F.FrameOn U k where
  equiv x := (φ.equiv x).trans (f.lin x)
  cont := f.cont.comp φ.cont
  cont_symm := φ.cont_symm.comp ((f.cont_symm.comp continuous_subtypeVal).subtype_mk
    fun e : {e : F.Total // e.base ∈ U} => e.2)

/-! ### Trivial bundles -/

/-- A family of spaces with a frame over the whole of `X`, on a given topology. -/
instance trivialTop (X : Type u) [TopologicalSpace X] (k : ℕ) :
    TopologicalSpace (Pt fun _ : X => Fin k → K) :=
  .induced (fun e => (e.base, e.vec)) inferInstance

lemma trivial_continuous_iff {k : ℕ} {Z : Type*} [TopologicalSpace Z]
    {f : Z → Pt fun _ : X => Fin k → K} :
    Continuous f ↔ Continuous (fun z => (f z).base) ∧ Continuous fun z => (f z).vec := by
  rw [continuous_induced_rng]; exact continuous_prodMk

/-- The bundle `X × K^k`. -/
def trivial (K : Type*) [RCLike K] (X : Type u) [TopologicalSpace X] (k : ℕ) : VBundle K X where
  Fib _ := Fin k → K
  top := trivialTop X k
  cont_base := (trivial_continuous_iff.1 continuous_id).1
  exists_frame x := ⟨univ, isOpen_univ, mem_univ x, k, ⟨{
    equiv := fun _ => LinearEquiv.refl K _
    cont := trivial_continuous_iff.2 ⟨by fun_prop, continuous_snd⟩
    cont_symm := (trivial_continuous_iff.1 continuous_id).2.comp continuous_subtypeVal }⟩⟩

lemma trivial_hasRank (k : ℕ) : (trivial K X k).HasRank k := fun _ => Module.finrank_fin_fun K

/-- `E` is trivial. -/
def IsTrivial (E : VBundle.{u, v} K X) : Prop := ∃ k, Isom E (trivial K X k)

/-- A frame over the whole of `X` is the same as an isomorphism with a trivial bundle. -/
def isoOfFrame {k : ℕ} (φ : E.FrameOn univ k) : Iso (trivial K X k) E where
  lin x := φ.equiv ⟨x, mem_univ x⟩
  cont := φ.cont.comp (((trivial_continuous_iff.1 continuous_id).1.subtype_mk
    fun e => mem_univ e.base).prodMk (trivial_continuous_iff.1 continuous_id).2)
  cont_symm := trivial_continuous_iff.2
    ⟨E.cont_base, φ.cont_symm.comp (continuous_id.subtype_mk fun e => mem_univ e.base)⟩

/-- The frame of a trivial bundle over the whole of `X`. -/
def trivialFrame (K : Type*) [RCLike K] (X : Type u) [TopologicalSpace X] (k : ℕ) :
    (trivial K X k).FrameOn univ k where
  equiv := fun _ => LinearEquiv.refl K _
  cont := trivial_continuous_iff.2 ⟨by fun_prop, continuous_snd⟩
  cont_symm := (trivial_continuous_iff.1 continuous_id).2.comp continuous_subtypeVal

/-! ### Sums -/

/-- `K^k × K^l = K^(k+l)`. -/
noncomputable def appendL (K : Type*) [RCLike K] (k l : ℕ) :
    (Fin (k + l) → K) ≃ₗ[K] (Fin k → K) × (Fin l → K) :=
  (LinearEquiv.funCongrLeft K K finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ K K)

lemma continuous_appendL (k l : ℕ) : Continuous (appendL K k l) :=
  (appendL K k l).toLinearMap.continuous_of_finiteDimensional

lemma continuous_appendL_symm (k l : ℕ) : Continuous (appendL K k l).symm :=
  (appendL K k l).symm.toLinearMap.continuous_of_finiteDimensional

/-- The topology of the sum, as a subspace of the product of the total spaces. -/
@[instance_reducible] def sumTop (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) :
    TopologicalSpace (Pt fun x => E.Fib x × F.Fib x) :=
  .induced (fun e => ((⟨e.base, e.vec.1⟩ : E.Total), (⟨e.base, e.vec.2⟩ : F.Total))) inferInstance

lemma sumTop_continuous_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → Pt fun x => E.Fib x × F.Fib x} :
    (letI := sumTop E F; Continuous f) ↔
      Continuous (fun z => (⟨(f z).base, (f z).vec.1⟩ : E.Total)) ∧
      Continuous (fun z => (⟨(f z).base, (f z).vec.2⟩ : F.Total)) := by
  exact continuous_induced_rng.trans continuous_prodMk

/-- Frames of `E` and `F` over `U` give a frame of the sum. -/
noncomputable def sumFrame {U : Set X} {k l : ℕ} (φ : E.FrameOn U k) (ψ : F.FrameOn U l) :
    letI := sumTop E F
    Frame K (fun x => E.Fib x × F.Fib x) U (k + l) :=
  letI := sumTop E F
  { equiv := fun x => (appendL K k l).trans ((φ.equiv x).prodCongr (ψ.equiv x))
    cont := by
      refine sumTop_continuous_iff.2 ⟨?_, ?_⟩
      · exact φ.cont.comp (continuous_fst.prodMk
          (continuous_fst.comp ((continuous_appendL k l).comp continuous_snd)))
      · exact ψ.cont.comp (continuous_fst.prodMk
          (continuous_snd.comp ((continuous_appendL k l).comp continuous_snd)))
    cont_symm := by
      have h := sumTop_continuous_iff (E := E) (F := F).1 continuous_id
      exact (continuous_appendL_symm k l).comp
        ((φ.cont_symm.comp ((h.1.comp continuous_subtypeVal).subtype_mk fun e => e.2)).prodMk
          (ψ.cont_symm.comp ((h.2.comp continuous_subtypeVal).subtype_mk fun e => e.2))) }

/-- The sum `E ⊕ F`. -/
noncomputable def sum (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) : VBundle K X where
  Fib x := E.Fib x × F.Fib x
  top := sumTop E F
  cont_base := by
    let _ := sumTop E F
    exact E.cont_base.comp (sumTop_continuous_iff (E := E) (F := F).1 continuous_id).1
  exists_frame x := by
    obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames E F x
    exact ⟨U, hU, hx, k + l, ⟨sumFrame φ ψ⟩⟩

lemma sum_continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → (E.sum F).Total} :
    Continuous f ↔ Continuous (fun z => (⟨(f z).base, (f z).vec.1⟩ : E.Total)) ∧
      Continuous (fun z => (⟨(f z).base, (f z).vec.2⟩ : F.Total)) := sumTop_continuous_iff

/-- Sums of isomorphisms. -/
noncomputable def Iso.sum {E' F' : VBundle K X} (f : Iso E E') (g : Iso F F') :
    Iso (E.sum F) (E'.sum F') where
  lin x := (f.lin x).prodCongr (g.lin x)
  cont :=
    have h := sum_continuous_iff (E := E) (F := F).1 continuous_id
    sum_continuous_iff.2 ⟨f.cont.comp h.1, g.cont.comp h.2⟩
  cont_symm :=
    have h := sum_continuous_iff (E := E') (F := F').1 continuous_id
    sum_continuous_iff.2 ⟨f.cont_symm.comp h.1, g.cont_symm.comp h.2⟩

lemma Isom.sum {E' F' : VBundle K X} (h : Isom E E') (h' : Isom F F') :
    Isom (E.sum F) (E'.sum F') := h.elim fun f => h'.map fun g => f.sum g

/-! ### Pullbacks -/

variable {Y : Type*} [TopologicalSpace Y]

/-- The topology of the pullback, as a subspace of `Y × E`. -/
@[instance_reducible] def pullTop (E : VBundle.{u, v} K X) (h : C(Y, X)) : TopologicalSpace (Pt fun y => E.Fib (h y)) :=
  .induced (fun e => (e.base, (⟨h e.base, e.vec⟩ : E.Total))) inferInstance

lemma pullTop_continuous_iff {h : C(Y, X)} {Z : Type*} [TopologicalSpace Z]
    {f : Z → Pt fun y => E.Fib (h y)} :
    (letI := pullTop E h; Continuous f) ↔ Continuous (fun z => (f z).base) ∧
      Continuous (fun z => (⟨h (f z).base, (f z).vec⟩ : E.Total)) := by
  exact continuous_induced_rng.trans continuous_prodMk

/-- A frame over `U` gives a frame of the pullback over `h⁻¹(U)`. -/
def pullFrame (h : C(Y, X)) {U : Set X} {k : ℕ} (φ : E.FrameOn U k) :
    letI := pullTop E h
    Frame K (fun y => E.Fib (h y)) (h ⁻¹' U) k :=
  letI := pullTop E h
  { equiv := fun y => φ.equiv ⟨h y, y.2⟩
    cont := pullTop_continuous_iff.2 ⟨by fun_prop, φ.cont.comp
      (((h.continuous.comp (continuous_subtypeVal.comp continuous_fst)).subtype_mk
        fun q : (h ⁻¹' U) × (Fin k → K) => q.1.2).prodMk continuous_snd)⟩
    cont_symm := φ.cont_symm.comp
      (((pullTop_continuous_iff (E := E) (h := h).1 continuous_id).2.comp
        continuous_subtypeVal).subtype_mk fun e => e.2) }

/-- The pullback `h^*E`. -/
def pull (E : VBundle.{u, v} K X) (h : C(Y, X)) : VBundle K Y where
  Fib y := E.Fib (h y)
  top := pullTop E h
  cont_base := by
    let _ := pullTop E h
    exact (pullTop_continuous_iff (E := E) (h := h).1 continuous_id).1
  exists_frame y := by
    obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame (h y)
    exact ⟨h ⁻¹' U, hU.preimage h.continuous, hx, k, ⟨pullFrame h φ⟩⟩

lemma pull_continuous_iff {h : C(Y, X)} {Z : Type*} [TopologicalSpace Z]
    {f : Z → (E.pull h).Total} :
    Continuous f ↔ Continuous (fun z => (f z).base) ∧
      Continuous (fun z => (⟨h (f z).base, (f z).vec⟩ : E.Total)) := pullTop_continuous_iff

/-- The canonical map from the total space of the pullback. -/
lemma continuous_pull_total (E : VBundle.{u, v} K X) (h : C(Y, X)) :
    Continuous fun e : (E.pull h).Total => (⟨h e.base, e.vec⟩ : E.Total) :=
  (pull_continuous_iff.1 continuous_id).2

lemma HasRank.pull {n : ℕ} (hE : E.HasRank n) (h : C(Y, X)) : (E.pull h).HasRank n :=
  fun y => hE (h y)

/-- Pullbacks of isomorphisms. -/
def Iso.pull (f : Iso E F) (h : C(Y, X)) : Iso (E.pull h) (F.pull h) where
  lin y := f.lin (h y)
  cont := pull_continuous_iff.2
    ⟨(E.pull h).cont_base, f.cont.comp (continuous_pull_total E h)⟩
  cont_symm := pull_continuous_iff.2
    ⟨(F.pull h).cont_base, f.cont_symm.comp (continuous_pull_total F h)⟩

lemma Isom.pull (hh : Isom E F) (h : C(Y, X)) : Isom (E.pull h) (F.pull h) :=
  hh.map fun f => f.pull h

/-- `(h ∘ g)^*E ≅ g^*(h^*E)`. -/
def pullComp (E : VBundle.{u, v} K X) {Z : Type*} [TopologicalSpace Z] (h : C(Y, X)) (g : C(Z, Y)) :
    Iso (E.pull (h.comp g)) ((E.pull h).pull g) where
  lin z := LinearEquiv.refl K (E.Fib (h (g z)))
  cont := pull_continuous_iff.2 ⟨(E.pull (h.comp g)).cont_base, pull_continuous_iff.2
    ⟨g.continuous.comp (E.pull (h.comp g)).cont_base, continuous_pull_total E (h.comp g)⟩⟩
  cont_symm := pull_continuous_iff.2 ⟨((E.pull h).pull g).cont_base,
    (continuous_pull_total E h).comp (continuous_pull_total (E.pull h) g)⟩

/-- The pullback along the identity. -/
def pullId (E : VBundle.{u, v} K X) : Iso (E.pull (ContinuousMap.id X)) E where
  lin x := LinearEquiv.refl K (E.Fib x)
  cont := continuous_pull_total E (ContinuousMap.id X)
  cont_symm := pull_continuous_iff.2 ⟨E.cont_base, continuous_id⟩

lemma Isom.of_eq {h h' : C(Y, X)} (e : h = h') : Isom (E.pull h) (E.pull h') := e ▸ Isom.refl _

/-- The pullback of a trivial bundle is trivial. -/
def pullTrivial (h : C(Y, X)) (k : ℕ) : Iso ((trivial K X k).pull h) (trivial K Y k) where
  lin _ := LinearEquiv.refl K (Fin k → K)
  cont := trivial_continuous_iff.2 ⟨((trivial K X k).pull h).cont_base,
    (trivial_continuous_iff.1 (continuous_pull_total (trivial K X k) h)).2⟩
  cont_symm := pull_continuous_iff.2 ⟨(trivial K Y k).cont_base, trivial_continuous_iff.2
    ⟨h.continuous.comp (trivial K Y k).cont_base, (trivial_continuous_iff.1 continuous_id).2⟩⟩

/-- The restriction `E|_S` to a subset. -/
abbrev restr (E : VBundle.{u, v} K X) (S : Set X) : VBundle K S :=
  E.pull ⟨Subtype.val, continuous_subtypeVal⟩

/-! ### Sections -/

/-- A section of `E`. -/
structure Sec (E : VBundle.{u, v} K X) where
  val : ∀ x, E.Fib x
  cont : Continuous fun x => (⟨x, val x⟩ : E.Total)

/-- In a frame a section is a continuous map to `K^k`. -/
lemma continuousOn_section_iff {U : Set X} {k : ℕ} (φ : E.FrameOn U k) {s : ∀ x, E.Fib x} :
    ContinuousOn (fun x => (⟨x, s x⟩ : E.Total)) U ↔
      Continuous fun x : U => (φ.equiv x).symm (s x) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (φ.continuous_iff E.cont_base (f := fun x : U => (⟨x, s x⟩ : E.Total)) fun x => x.2).trans
    (and_iff_right continuous_subtypeVal)

/-- Continuity of a section is checked in frames around each point. -/
lemma continuous_section_of_frames {s : ∀ x, E.Fib x}
    (h : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k, ∃ φ : E.FrameOn U k,
      Continuous fun x : U => (φ.equiv x).symm (s x)) :
    Continuous fun x => (⟨x, s x⟩ : E.Total) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, hx, k, φ, hφ⟩ := h x
  exact ((continuousOn_section_iff φ).2 hφ).continuousAt (hU.mem_nhds hx)

end VBundle

end Arche.Lessons.VectorBundles.Shared
