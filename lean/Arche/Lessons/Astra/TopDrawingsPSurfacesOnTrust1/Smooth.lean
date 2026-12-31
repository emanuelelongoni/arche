import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Links
import Arche.Lessons.Cells.Cylinder
import Arche.Lessons.SurfaceWords.Triangulated
import Arche.Lessons.SurfaceWords.SurfaceList
import Arche.Lessons.Singular.Cellular

set_option autoImplicit false
noncomputable section

open Set Topology Function Filter unitInterval
open Arche.Lessons.SurfaceWords
open Words Words.Gluing Realisation Complexes NormalForm SurfaceList
open Arche.Lessons.Cells.Complex (CW D D_le)
open Arche.Lessons.Singular
open Chains

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- Exactly the triangulation supplied by strips (b) together with the dimension
bound and vertex cycles of links (a,c). Connectivity is deduced below. -/
def Triangles (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V) (K : Finset (Finset V)),
    Nonempty (Realisation.Real K ≃ₜ M) ∧ ∅ ∉ K ∧ (∀ v, {v} ∈ K) ∧
    (∀ s ∈ K, ∀ t ⊆ s, t ≠ ∅ → t ∈ K) ∧ (∀ s ∈ K, s.card ≤ 3) ∧
    ∀ v, ∃ (k : ℕ) (c : Fin (k + 3) → V), Injective c ∧
      (∀ w, (∃ i, c i = w) ↔ (graph K).Adj v w) ∧
      ∀ i j, i ≠ j → ({v, c i, c j} ∈ K ↔ (SimpleGraph.cycleGraph (k + 3)).Adj i j)

section Connected
variable {V : Type} [DecidableEq V] [Fintype V] {K : Finset (Finset V)}

lemma connected [ConnectedSpace (Realisation.Real K)] (vertex : ∀ v, {v} ∈ K)
    (down : ∀ s ∈ K, ∀ t ⊆ s, t ≠ ∅ → t ∈ K) : (graph K).Connected := by
  let X := ↥(Realisation.Real K)
  let point (v : V) : X := ⟨fun i => if i = v then 1 else 0, by
    refine ⟨fun i => ?_,by simp,?_⟩
    · by_cases h : i = v <;> simp [h]
    · convert vertex v using 1
      ext i
      by_cases h : i = v <;> simp [mem_supp,h]⟩
  let star (v : V) : Set X := {x | 0 < x.val v}
  have st (v : V) : IsOpen (star v) := isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtypeVal)
  have both (v w : V) (x : X) (hv : x ∈ star v) (hw : x ∈ star w) :
      (graph K).Reachable v w := by
    by_cases h : v = w
    · exact h ▸ SimpleGraph.Reachable.rfl
    have e : (graph K).Adj v w := ⟨h,down _ x.2.2.2 _ (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨mem_supp.mpr hv, mem_supp.mpr hw⟩) (by simp)⟩
    exact e.reachable
  have some (x : X) : ∃ v, x ∈ star v := by
    obtain ⟨v,hv⟩ := supp_nonempty x.2.2.1
    exact ⟨v,mem_supp.mp hv⟩
  have ne : Nonempty V := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Realisation.Real K))
    exact (some x).nonempty
  refine ⟨?_⟩
  intro v w
  let U := {x : X | ∃ a, (graph K).Reachable v a ∧ x ∈ star a}
  have cl : IsClopen U := by
    constructor
    rotate_left
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨a,r,h⟩
      exact mem_of_superset ((st a).mem_nhds h) fun y hy => ⟨a,r,hy⟩
    · rw [← isOpen_compl_iff]
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      obtain ⟨b,hb⟩ := some x
      refine mem_of_superset ((st b).mem_nhds hb) ?_
      rintro y hy ⟨a,r,ha⟩
      exact hx ⟨b,r.trans (both a b y ha hy),hb⟩
  have pt (i : V) : point i ∈ star i := by change 0 < (if i = i then (1:ℝ) else 0); simp
  have all := cl.eq_univ ⟨point v,v,.rfl,pt v⟩
  obtain ⟨a,r,ha⟩ := all.symm.subset (mem_univ (point w))
  exact r.trans (both a w _ ha (pt w))

end Connected

abbrev Label := ℕ ⊕ {k : ℕ // 1 ≤ k}

def model : Label → Word ℕ
  | .inl g => S g
  | .inr k => crosscaps k.1

def matchesModel (M : Type) [TopologicalSpace M] (i : Label) : Prop :=
  Nonempty (M ≃ₜ Surface (model i))

lemma unique {i j : Label} (hi : matchesModel M i) (hj : matchesModel M j) : i = j := by
  obtain ⟨e⟩ := hi
  obtain ⟨f⟩ := hj
  have h := e.symm.trans f
  obtain ⟨_,_,a,b,c⟩ := SurfaceList.classification.{0,0} |>.2.2.2
  rcases i with g | ⟨k,hk⟩ <;> rcases j with g' | ⟨k',hk'⟩
  · exact congrArg Sum.inl (a g g' ⟨h⟩)
  · exact False.elim <| (c g k' hk').false h
  · exact False.elim <| (c g' k hk).false h.symm
  · exact congrArg Sum.inr (Subtype.ext (b k hk k' hk' ⟨h⟩))

/-- Step 1. -/
theorem classify [ConnectedSpace M] (h : Triangles M) : ∃! i, matchesModel M i := by
  obtain ⟨V,dec,ft,K,⟨e⟩,hne,vert,down,dim,links⟩ := h
  have : ConnectedSpace (Realisation.Real K) := e.connectedSpace_iff.mpr inferInstance
  have surf : IsSurface K := ⟨hne,vert,down,dim,connected vert down,links⟩
  obtain ⟨W,hw,⟨f⟩⟩ := Triangulated.words.{0,0}.2 surf
  have ex : ∃ i, matchesModel M i := by
    let u := e.symm.trans f
    rcases normal_form W hw with h | ⟨g,hg,h⟩ | ⟨k,hk,h⟩
    · exact ⟨.inl 0,⟨u.trans (Classical.choice h)⟩⟩
    · cases g with
      | zero => omega
      | succ g => exact ⟨.inl (g+1),⟨u.trans (Classical.choice h)⟩⟩
    · exact ⟨.inr ⟨k,hk⟩,⟨u.trans (Classical.choice h)⟩⟩
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,hi,fun _ hj => unique hj hi⟩


/-- Net data used here are only the finitely many characteristic maps of
corners, edges and faces, with disjoint interiors covering the surface and
boundaries landing in lower dimensions. No topology of attachment assumed. -/
structure Net (M : Type) [TopologicalSpace M] where
  Cell : ℕ → Type
  fin : ∀ n, Finite (Cell n)
  dim : ∀ n, 3 ≤ n → IsEmpty (Cell n)
  Φ : ∀ {n}, Cell n → C(D n,M)
  cover : ∀ x, ∃ c : (Σ n, Cell n), ∃ z : D c.1, ‖z.1‖ < 1 ∧ Φ c.2 z = x
  inj : ∀ (c c' : Σ n, Cell n) (z : D c.1) (z' : D c'.1), ‖z.1‖ < 1 → ‖z'.1‖ < 1 →
    Φ c.2 z = Φ c'.2 z' → (⟨c,z⟩ : Σ c : (Σ n, Cell n), D c.1) = ⟨c',z'⟩
  border : ∀ {n} (e : Cell n) (z : D n), ‖z.1‖ = 1 →
    ∃ c : (Σ n, Cell n), c.1 < n ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ Φ c.2 w = Φ e z

def Net.count (A : Net M) : ℤ :=
  (Nat.card (A.Cell 0) : ℤ) - Nat.card (A.Cell 1) + Nat.card (A.Cell 2)

def Net.cw [T2Space M] (A : Net M) : CW.{0,0} M where
  Cell := A.Cell
  Φ := A.Φ
  cover := A.cover
  inj := A.inj
  border := A.border
  closed_attach n S cov h := by
    have := A.fin
    have eq : S = ⋃ m ∈ Finset.range n, ⋃ e : A.Cell m, A.Φ e '' (A.Φ e ⁻¹' S) := by
      ext x
      simp only [mem_iUnion,Finset.mem_range]
      constructor
      · intro hx
        obtain ⟨⟨m,e⟩,hm,w,_,rfl⟩ := cov x hx
        exact ⟨m,hm,e,w,hx,rfl⟩
      · rintro ⟨m,_,e,w,hx,rfl⟩
        exact hx
    rw [eq]
    exact (Finset.range n).finite_toSet.isClosed_biUnion fun m hm =>
      isClosed_iUnion_of_finite fun e =>
        ((h m (Finset.mem_range.mp hm) e).isCompact.image (A.Φ e).continuous).isClosed
  closed_union S h := by
    convert h 3 using 1
    refine (inter_eq_self_of_subset_left fun x _ => ?_).symm
    obtain ⟨⟨m,e⟩,w,hw,hx⟩ := A.cover x
    exact ⟨⟨m,e⟩,lt_of_not_ge (fun he => (A.dim m he).false e),w,hw,hx⟩

variable (F : Type) [Field F]

def chi (M : Type) [TopologicalSpace M] : ℤ :=
  ∑ n ∈ Finset.range 3, (-1 : ℤ)^n * Module.finrank F (HAbs F M n)

/-- Step 2. -/
theorem count [T2Space M] (A : Net M) : A.count = chi F M := by
  have : ∀ n, Finite (A.cw.Cell n) := A.fin
  have h := (CellChains.partD (F := F) A.cw 3 A.dim).2
  rw [← show _ = chi F M from h]
  simp [Finset.sum_range_succ,Net.count,Net.cw,sub_eq_add_neg]

lemma undo (e : M ≃ₜ N) (n : ℕ) (x : HAbs F M n) :
    mapAbs F e.symm.toContinuousMap n (mapAbs F e.toContinuousMap n x) = x := by
  obtain ⟨z,hz,rfl⟩ := Pairs.rep x
  rw [mapAbs,mapAbs,mapRel,mapRel,Pairs.map_cls,Pairs.map_cls,Pairs.cls_eq]
  have eq : e.symm.toContinuousMap.comp e.toContinuousMap = ContinuousMap.id M := by
    ext x; exact e.symm_apply_apply x
  rw [push_comp,eq,push_id,sub_self]
  exact Submodule.zero_mem _

lemma invariant (e : M ≃ₜ N) : chi F M = chi F N := by
  unfold chi
  refine Finset.sum_congr rfl fun n _ => ?_
  let L : HAbs F M n ≃ₗ[F] HAbs F N n :=
    LinearEquiv.ofLinearMap (mapAbs F e.toContinuousMap n) (mapAbs F e.symm.toContinuousMap n)
      (LinearMap.ext (undo F e.symm n)) (LinearMap.ext (undo F e n))
  rw [L.finrank_eq]


section Polygon

open Arche.Lessons.Cells.Cylinder (θ θ_inner)
open Discs Points WordGroup Classification SideGraph DiscAttached

def origin : D 0 := ⟨0,by simp⟩
lemma origin_lt : ‖origin.1‖ < 1 := by simp [origin]

def param : C(D 1,I) := ⟨fun z => ((θ 0).symm z).2,by fun_prop⟩

lemma param_inj : Injective param := by
  intro z w h
  exact (θ 0).symm.injective (Prod.ext (Subsingleton.elim _ _) h)

lemma param_lt (z : D 1) : ‖z.1‖ < 1 ↔ ¬ IsEnd (param z) := by
  obtain ⟨⟨a,t⟩,rfl⟩ := (θ 0).surjective z
  rw [θ_inner,Subsingleton.elim a origin,and_iff_right origin_lt]
  simp [param,IsEnd]

def iso : Arche.Lessons.Cells.Complex.E 2 ≃ₗᵢ[ℝ] ℂ :=
  ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)).repr.symm

def disc : D 2 ≃ₜ Disc where
  toFun z := ⟨iso z.val, mem_closedBall_zero_iff.mpr (by rw [iso.norm_map]; exact D_le z)⟩
  invFun z := ⟨iso.symm z.val,mem_closedBall_zero_iff.mpr (by
    rw [iso.symm.norm_map]; exact mem_closedBall_zero_iff.mp z.2)⟩
  left_inv z := Subtype.ext (iso.symm_apply_apply _)
  right_inv z := Subtype.ext (iso.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma disc_norm (z : D 2) : ‖(disc z : ℂ)‖ = ‖z.1‖ := iso.norm_map _

variable {α : Type} (W : Word α)

def Cell : ℕ → Type
  | 0 => corners W
  | 1 => Letters W
  | 2 => Unit
  | _+3 => Empty

def polygon : ∀ {n}, Cell W n → C(D n,Surface W)
  | 0, v => .const _ (v : corners W).val
  | 1, a => ⟨fun z => (sides W (a,param z)).1,
      continuous_subtypeVal.comp ((continuous_sides W).comp
        (continuous_const.prodMk param.continuous))⟩
  | 2, _ => ⟨fun z => (poly W).pt (disc z), continuous_quot_mk.comp disc.continuous⟩
  | _+3, a => Empty.elim a

variable {W}

lemma corner_on {x : Surface W} (hx : x ∈ corners W) : ∃ a : Border W, a.val = x := by
  obtain ⟨i,rfl⟩ := hx
  exact ⟨bp W i,rfl⟩

lemma at_end (a : Letters W) (t : I) (h : IsEnd t) : (sides W (a,t)).val ∈ corners W := by
  obtain ⟨b,rfl⟩ := h.eq_tip
  exact (mem_verts _).mp ⟨(a,b),rfl⟩

lemma off_corner (h : W ≠ []) (a : Letters W) (t : I) (ht : ¬ IsEnd t) :
    (sides W (a,t)).val ∉ corners W := by
  intro h'
  obtain ⟨⟨b,i⟩,eq⟩ := (mem_verts _).mpr h'
  rcases (WordGroup.edges h).meet b a (tip i) t eq with ⟨_,rfl⟩ | ⟨_,e⟩
  · exact ht (isEnd_tip i)
  · exact ht e

lemma border_covered (h : W ≠ []) (y : Border W) :
    ∃ c : (Σ n, Cell W n), c.1 < 2 ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ polygon W c.2 w = y.val := by
  obtain ⟨⟨a,t⟩,rfl⟩ := surjective_sides h y
  by_cases ht : IsEnd t
  · exact ⟨⟨0,(⟨_,at_end a t ht⟩ : corners W)⟩,by simp,origin,origin_lt,rfl⟩
  let z := θ 0 (origin,t)
  have he : param z = t := by simp [param,z]
  refine ⟨⟨1,a⟩,by simp,z,(param_lt z).mpr (he.symm ▸ ht),?_⟩
  change (sides W (a,param z)).val = _
  rw [he]



def polygonNet (h : W ≠ []) : Net (Surface W) where
  Cell := Cell W
  fin n := by
    rcases n with _|_|_|n
    · exact (finite_range _ : (corners W).Finite)
    · exact inferInstanceAs (Finite (Letters W))
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite Empty)
  dim n hn := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm]
    exact inferInstanceAs (IsEmpty Empty)
  Φ := polygon W
  cover x := by
    rcases (attached h).onto x with ⟨y,rfl⟩ | ⟨z,hz,rfl⟩
    · obtain ⟨c,_,w,hw,e⟩ := border_covered h y
      exact ⟨c,w,hw,e⟩
    · obtain ⟨w,rfl⟩ := disc.surjective z
      rw [disc_norm] at hz
      exact ⟨⟨2,()⟩,w,hz,rfl⟩
  inj := by
    rintro ⟨(_|_|_|n),a⟩ ⟨(_|_|_|m),b⟩ z w hz hw eq
    all_goals try first | exact Empty.elim (a : Empty) | exact Empty.elim (b : Empty)
    · have e : a = b := Subtype.ext (p := fun v => v ∈ corners W) eq
      rw [e,Subsingleton.elim z w]
    · exact (off_corner h b _ ((param_lt w).mp hw) (by change polygon W b w ∈ corners W; exact (congrArg (fun x => x ∈ corners W) eq).mp (a : corners W).2)).elim
    · obtain ⟨y,hy⟩ := corner_on (a : corners W).2
      exact ((attached h).apart (disc w) (by rwa [disc_norm]) y (eq.symm.trans hy.symm)).elim
    · exact (off_corner h a _ ((param_lt z).mp hz) (by exact (congrArg (fun x => x ∈ corners W) eq).mpr (b : corners W).2)).elim
    · rcases (WordGroup.edges h).meet a b (param z) (param w) (Subtype.ext eq) with e | e
      · rw [e.1,param_inj e.2]
      · exact ((param_lt z).mp hz e.1).elim
    · exact ((attached h).apart (disc w) (by rwa [disc_norm]) (sides W (a,param z)) eq.symm).elim
    · obtain ⟨y,hy⟩ := corner_on (b : corners W).2
      exact ((attached h).apart (disc z) (by rwa [disc_norm]) y (eq.trans hy.symm)).elim
    · exact ((attached h).apart (disc z) (by rwa [disc_norm]) (sides W (b,param w)) eq).elim
    · have e : z = w := disc.injective ((attached h).inside _ _ (by rwa [disc_norm]) eq)
      have ab : a = b := Subsingleton.elim (α := Unit) a b
      rw [e,ab]
  border := by
    rintro (_|_|_|n) a z hz
    · exact (origin_lt.ne (Subsingleton.elim z origin ▸ hz)).elim
    · have ht : IsEnd (param z) := by
        by_contra he
        exact ((param_lt z).mpr he).ne hz
      exact ⟨⟨0,(⟨_,at_end a _ ht⟩ : corners W)⟩,by simp,origin,origin_lt,rfl⟩
    · exact border_covered h ⟨_, (border_iff h (disc z)).mp ((disc_norm z).trans hz)⟩
    · exact Empty.elim (a : Empty)

/-- Step 3. The polygon contributes one face. -/
lemma word_value [DecidableEq α] (h : IsWord W) :
    Smooth.chi F (Surface W) = Classification.chi W := by
  have := (Triangulated.words.{0,0}.1 h).2.2.1
  rw [← count F (polygonNet h.1)]
  change (Nat.card (corners W) : ℤ) - Nat.card (Letters W) + Nat.card Unit = _
  rw [show Nat.card Unit = 1 from Nat.card_unique, Nat.cast_one, Nat.card_coe_set_eq]
  rfl

end Polygon

theorem orientable (g : ℕ) (e : M ≃ₜ Surface (S g)) : chi F M = 2 - 2 * g := by
  rw [invariant F e,word_value F (isWord_S g),(values_S g).1]

theorem nonorientable {k : ℕ} (hk : 1 ≤ k) (e : M ≃ₜ Surface (crosscaps k)) :
    chi F M = 2 - k := by
  rw [invariant F e,word_value F (isWord_crosscaps hk),(values.2.2 k hk).1]

theorem zero (M : Type) [TopologicalSpace M] [ConnectedSpace M] (h : Triangles M)
    (hz : chi ℚ M = 0) :
    Nonempty (M ≃ₜ Surface (S 1)) ∨ Nonempty (M ≃ₜ Surface (crosscaps 2)) := by
  obtain ⟨g|⟨k,hk⟩,⟨e⟩,_⟩ := classify h
  · have := orientable ℚ g e
    obtain rfl : g = 1 := by omega
    exact .inl ⟨e⟩
  · have := nonorientable ℚ hk e
    obtain rfl : k = 2 := by omega
    exact .inr ⟨e⟩


section Bridge
open SimpleGraph
open Arche.Lessons.Simplicial.Chains (Complex)
open Arche.Lessons.Simplicial.Components (Vertex)

lemma number_cycle {A : Type} [Finite A] {G : SimpleGraph A} (h : Links.IsRingGraph G) :
    ∃ (k : ℕ) (c : Fin (k+3) → A), Bijective c ∧
      ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph (k+3)).Adj i j := by
  classical
  obtain ⟨a,p,hp,hall,he⟩ := h
  let k := p.length - 3
  have len : p.length = k + 3 := (Nat.sub_add_cancel hp.three_le_length).symm
  obtain ⟨c⟩ := (cycleGraph_isContained_iff (n := k+3) (by omega)).mpr ⟨a,p,hp,len⟩
  have mem (x : A) : x ∈ p.support := p.mem_verts_toSubgraph.mp (hall.symm.subset (mem_univ x))
  have onto : Surjective (fun i : Fin p.length => p.getVert i.val) := by
    intro x
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (mem x)
    rcases hi.lt_or_eq with h|rfl
    · exact ⟨⟨i,h⟩,rfl⟩
    · exact ⟨⟨0,by omega⟩,by simp⟩
  have ci : Injective c := c.injective
  have sr : range c = univ := by
    refine Set.eq_of_subset_of_ncard_le (subset_univ _) ?_
    rw [Set.ncard_univ,Set.ncard_range_of_injective ci, Nat.card_fin,← len]
    simpa using Nat.card_le_card_of_surjective _ onto
  refine ⟨k,c,⟨ci,range_eq_univ.mp sr⟩,fun i j => ?_⟩
  have eq : c '' (cycleGraph (k+3)).neighborSet i = G.neighborSet (c i) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      exact c.toHom.map_adj hu
    · rw [← he,hp.ncard_neighborSet_toSubgraph_eq_two (mem _),
        Set.ncard_image_of_injective _ ci,ncard_neighborSet,cycleGraph_degree_three_le]
  change c j ∈ G.neighborSet (c i) ↔ j ∈ (cycleGraph (k+3)).neighborSet i
  rw [← eq]
  constructor
  · rintro ⟨x,hx,e⟩
    exact ci e ▸ hx
  · exact fun h => ⟨_,h,rfl⟩

variable {V : Type} [Fintype V] [LinearOrder V]

/-- Passing between augmented simplicial chains and unaugmented triangulations
removes just the empty face. -/
def removeEmpty (K : Complex V) : Finset (Finset V) := (Set.toFinite K.faces).toFinset.erase ∅

lemma mem_remove {K : Complex V} {s : Finset V} :
    s ∈ removeEmpty K ↔ s ≠ ∅ ∧ s ∈ K.faces := by simp [removeEmpty]

def realization (K : Complex V) : Realisation.Real (removeEmpty K) ≃ₜ Space.sp K where
  toFun x := ⟨⟨x.1,fun v => (x.2.1 v).1,x.2.2.1⟩,(mem_remove.mp x.2.2.2).2⟩
  invFun x := ⟨x.1.1,fun v => ⟨x.1.2.1 v,by
    rw [← x.1.2.2]
    exact Finset.single_le_sum (fun i _ => x.1.2.1 i) (Finset.mem_univ v)⟩,x.1.2.2,
    mem_remove.mpr ⟨(Space.supp_ne x.1).ne_empty,x.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem from_links (K : Complex V) (vert : ∀ v, ({v} : Finset V) ∈ K.faces)
    (e : Space.sp K ≃ₜ M) (pl : LinksLocal.Plane (Space.sp K)) : Triangles M := by
  refine ⟨V,inferInstance,inferInstance,removeEmpty K,⟨(realization K).trans e⟩,by simp [mem_remove],
    fun v => mem_remove.mpr ⟨by simp,vert v⟩,
    fun _ hs _ ht hn => mem_remove.mpr ⟨hn,K.down (mem_remove.mp hs).2 ht⟩,
    fun s hs => (Links.certificate K pl).2.2.1 s (mem_remove.mp hs).2 |>.1,?_⟩
  intro v
  obtain ⟨neigh,joins,ring⟩ := (Links.certificate K pl).2.2.2.2.1 v (vert v)
  obtain ⟨k,c,hc,adj⟩ := number_cycle ring
  refine ⟨k,fun i => (c i).val,Subtype.val_injective.comp hc.1,?_,?_⟩
  · intro w
    change _ ↔ v ≠ w ∧ ({v,w} : Finset V) ∈ removeEmpty K
    rw [mem_remove, and_iff_right (by simp : ({v,w} : Finset V) ≠ ∅),← neigh]
    constructor
    · rintro ⟨i,rfl⟩
      exact (c i).property
    · intro hw
      obtain ⟨i,hi⟩ := hc.2 ⟨w,hw⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  · intro i j h
    rw [mem_remove,← adj,joins,and_iff_right (hc.1.ne h)]
    simp

end Bridge


/-- The topological output of strips (b). Vertices are indexed by the corners,
edges and faces of its net, hence each singleton belongs to the complex. -/
def Strips (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (K : Arche.Lessons.Simplicial.Chains.Complex V),
    (∀ v, ({v} : Finset V) ∈ K.faces) ∧ Nonempty (Space.sp K ≃ₜ M)

lemma of_strips (h : Strips M) (pl : LinksLocal.Plane M) : Triangles M := by
  obtain ⟨V,ft,ord,K,vert,⟨e⟩⟩ := h
  apply from_links K vert e
  intro x
  obtain ⟨U,op,hx,⟨u⟩⟩ := pl (e x)
  exact ⟨e.symm '' U,e.symm.isOpenMap U op,⟨_,hx,e.symm_apply_apply x⟩,
    ⟨(e.symm.image U).symm.trans u⟩⟩

lemma around {X : Type} [TopologicalSpace X] (c : OpenPartialHomeomorph M X)
    (b : OpenPartialHomeomorph X X) (x : M) (hx : x ∈ c.source)
    (hs : b.source = univ) (ht : b.target ⊆ c.target) (hm : c x ∈ b.target) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ X) := by
  let d := c.trans b.symm
  have hd : d.target = univ := by
    refine eq_univ_of_forall fun y => ?_
    have h : y ∈ b.source := hs.symm.subset (mem_univ _)
    exact ⟨h,ht (b.map_source h)⟩
  exact ⟨d.source,d.open_source,⟨hx,hm⟩,
    ⟨d.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr hd).trans (Homeomorph.Set.univ _))⟩⟩

lemma plane (M : Type) [TopologicalSpace M] [ChartedSpace (Excision.Eu 2) M] :
    LinksLocal.Plane M := by
  intro x
  let c := chartAt (Excision.Eu 2) x
  have hx : x ∈ c.source := mem_chart_source _ _
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp c.open_target (c x) (c.map_source hx)
  let b : OpenPartialHomeomorph (Excision.Eu 2) (Excision.Eu 2) :=
    OpenPartialHomeomorph.univBall (c x) r
  have hb : b.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  exact around c b x hx (OpenPartialHomeomorph.univBall_source _ _) (hb.subset.trans sub)
    (hb.symm.subset (Metric.mem_ball_self hr))

theorem zero_of_strips [ChartedSpace (Excision.Eu 2) M] [ConnectedSpace M]
    (h : Strips M) (hz : chi ℚ M = 0) :
    Nonempty (M ≃ₜ Surface (S 1)) ∨ Nonempty (M ≃ₜ Surface (crosscaps 2)) :=
  zero M (of_strips h (plane M)) hz

/-- top.drawings.smooth-surfaces.proof. Only the cited triangulation is needed
for classification. The net formula works on any Hausdorff space. -/
theorem certificate :
    (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Excision.Eu 2) M] [ConnectedSpace M],
      Strips M → ∃! i, matchesModel M i) ∧
    (∀ (M : Type) [TopologicalSpace M] [T2Space M] (A : Net M),
      (∀ (F : Type) [Field F], A.count = chi F M) ∧ ∀ B : Net M, A.count = B.count) ∧
    (∀ (F : Type) [Field F] (M N : Type) [TopologicalSpace M] [TopologicalSpace N],
      (M ≃ₜ N) → chi F M = chi F N) ∧
    ∀ (F : Type) [Field F] (M : Type) [TopologicalSpace M],
      (∀ g, (M ≃ₜ Surface (S g)) → chi F M = 2 - 2 * g) ∧
      (∀ k ≥ 1, (M ≃ₜ Surface (crosscaps k)) → chi F M = 2 - k) :=
  ⟨fun M _ _ _ h => classify (of_strips h (plane M)),
    fun _ _ _ A => ⟨fun F _ => count F A,fun B => (count ℚ A).trans (count ℚ B).symm⟩,
    fun F _ _ _ _ _ => invariant F,
    fun F _ _ _ => ⟨orientable F,fun _ => nonorientable F⟩⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth

