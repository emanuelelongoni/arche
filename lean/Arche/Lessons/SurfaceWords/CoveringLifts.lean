import Arche.Lessons.SurfaceWords.CoveringSpace
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! top.surfaces.coverings.proof, Step 1: a connected covering of `|K|` with finitely many sheets is the space of
the complex of the copies of the simplices of `K` (`triangulated_covering`). Each simplex is simply connected,
so its inclusion has exactly one lift through each point over one of its vertices (`lft`). -/

open Set Topology
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Plans
open Arche.Lessons.SurfaceWords.Realisation Arche.Lessons.SurfaceWords.CoveringComplex
open Arche.Lessons.SurfaceWords.CoveringSpace
namespace Arche.Lessons.SurfaceWords.CoveringLifts
noncomputable section
attribute [local instance] Classical.propDecidable

/-! ### Simplices -/

section
variable {V : Type*} [Fintype V]

lemma simplex_convex (r : Finset V) : Convex ℝ (Simplex r) := by
  rintro y ⟨h0, h1, h2⟩ z ⟨k0, k1, k2⟩ a b ha hb ab
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · change 0 ≤ a * y v + b * z v
    have := h0 v; have := k0 v; positivity
  · change ∑ v, (a * y v + b * z v) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, k1]; linarith
  · by_contra no
    have hv : 0 < (a • y + b • z) v := mem_supp.mp hv
    change 0 < a * y v + b * z v at hv
    have e1 : y v ≤ 0 := not_lt.mp fun h => no (h2 (mem_supp.mpr h))
    have e2 : z v ≤ 0 := not_lt.mp fun h => no (k2 (mem_supp.mpr h))
    nlinarith

lemma simplex_closed (r : Finset V) : IsClosed (Simplex r) := by
  have e : Simplex r = (⋂ v, {y : V → ℝ | 0 ≤ y v}) ∩ ({y | ∑ v, y v = 1} ∩ ⋂ v : {v // v ∉ r}, {y | y v.1 ≤ 0}) := by
    ext y
    simp only [mem_inter_iff, mem_iInter]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h v => not_lt.mp fun k => v.2 (h (mem_supp.mpr k)), fun h v hv => ?_⟩)
    by_contra no
    exact absurd (mem_supp.mp hv) (not_lt.mpr (h ⟨v, no⟩))
  rw [e]
  refine (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun v => isClosed_le (continuous_apply _) continuous_const))

lemma simplex_compact (r : Finset V) : IsCompact (Simplex r) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (simplex_closed r) ?_
  exact fun y hy v _ => ⟨hy.1 v, simplex_le hy v⟩

variable [DecidableEq V]

lemma vert_simplex {r : Finset V} {v : V} (hv : v ∈ r) : (Pi.single v 1 : V → ℝ) ∈ Simplex r := by
  refine ⟨fun w => ?_, by simp, by rw [supp_single]; simpa using hv⟩
  rw [Pi.single_apply]; split_ifs <;> simp

lemma simplex_real {K : Finset (Finset V)} (s : IsSurface K) {r : Finset V} (hr : r ∈ K) {y : V → ℝ}
    (hy : y ∈ Simplex r) : y ∈ Real K :=
  real_of hy.1 hy.2.1 (s.down r hr _ hy.2.2 (supp_nonempty hy.2.1).ne_empty)

end

/-! ### The complex of the copies -/

lemma compact_total {W : Type*} [DecidableEq W] [Fintype W] {L : Finset (Finset W)}
    (down : ∀ s ∈ L, ∀ t ⊆ s, t ≠ ∅ → t ∈ L) : CompactSpace (Real L) := by
  have : Real L = ⋃ r ∈ L, Simplex r := by
    ext y
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨_, h.2.2, simplex_of h⟩, fun ⟨r, hr, h⟩ =>
      real_of h.1 h.2.1 (down r hr _ h.2.2 (supp_nonempty h.2.1).ne_empty)⟩
  rw [← isCompact_iff_compactSpace, this]
  exact L.isCompact_biUnion fun r _ => simplex_compact r

section
universe u w
variable {V : Type u} [DecidableEq V] [Fintype V] {K : Finset (Finset V)} {Fib : V → Type w}
  [∀ v, Fintype (Fib v)] (τ : Transport K Fib) (s : IsSurface K)
include s

lemma total_down : ∀ q ∈ total τ, ∀ r ⊆ q, r ≠ ∅ → r ∈ total τ := by
  intro q hq r sub ne
  obtain ⟨-, h1, h2⟩ := mem_total.mp hq
  exact mem_total.mpr ⟨ne, s.down _ h1 _ (Finset.image_subset_image sub) fun e => ne (Finset.image_eq_empty.mp e),
    fun a ha b hb => h2 a (sub ha) b (sub hb)⟩

/-- If the space of the copies is connected, the complex has all properties in part (a). -/
lemma pack {E : Type*} [TopologicalSpace E] [ConnectedSpace E] (e : E ≃ₜ Real (total τ)) {d : ℕ}
    (hd : ∀ v, Fintype.card (Fib v) = d) :
    ∃ (V' : Type (max u w)) (_ : DecidableEq V') (_ : Fintype V') (L : Finset (Finset V')), IsSurface L ∧
      Nonempty (E ≃ₜ Real L) ∧ Complexes.chi L = d * Complexes.chi K ∧ (Orientable K → Orientable L) := by
  have vertex (a) : {a} ∈ total τ := by
    have := (lift_mem (τ := τ) s (s.vertex a.1) (Finset.mem_singleton_self _) a.2).1
    convert this using 1
    simp only [lift, Finset.image_singleton, τ.refl]
  have : ConnectedSpace (Real (total τ)) := e.surjective.connectedSpace e.continuous
  exact ⟨Σ v, Fib v, _, _, total τ, isSurface s (connected_graph (total_down τ s) vertex), ⟨e⟩,
    chi_eq s hd, orientable s⟩

end

/-! ### The lifts -/

universe u w
variable {V : Type u} [DecidableEq V] [Fintype V] {K : Finset (Finset V)} (s : IsSurface K)
  {E : Type w} [TopologicalSpace E] {p : E → Real K} (hp : IsCoveringMap p)

/-- The vertex `v` as a point of `|K|`. -/
def vert (v : V) : Real K := ⟨Pi.single v 1, simplex_real s (s.vertex v) (vert_simplex (Finset.mem_singleton_self v))⟩

/-- The points over the vertex `v`. -/
abbrev Over (p : E → Real K) (v : V) : Type _ := {e // p e = vert s v}

/-- The inclusion of a simplex. -/
def incl {r : Finset V} (hr : r ∈ K) : C(Simplex r, Real K) :=
  ⟨fun y => ⟨y, simplex_real s hr y.2⟩, continuous_subtypeVal.subtype_mk _⟩

/-- The vertex `v` as a point of a simplex. -/
def pnt {r : Finset V} {v : V} (hv : v ∈ r) : Simplex r := ⟨Pi.single v 1, vert_simplex hv⟩

include hp in
lemma exists_lft {r : Finset V} (hr : r ∈ K) {v : V} (hv : v ∈ r) (x : Over s p v) :
    ∃ F : C(Simplex r, E), F (pnt hv) = x ∧ p ∘ F = incl s hr := by
  have := (simplex_convex r).contractibleSpace ⟨_, vert_simplex hv⟩
  have := (simplex_convex r).locallyPathConnectedSpace
  exact (hp.existsUnique_continuousMap_lifts (incl s hr) (pnt hv) x x.2).exists

/-- The copy of the simplex `r` with the point `x` over its vertex `v`. -/
def lft {r : Finset V} (hr : r ∈ K) {v : V} (hv : v ∈ r) (x : Over s p v) : C(Simplex r, E) :=
  (exists_lft s hp hr hv x).choose

lemma lft_at {r : Finset V} (hr : r ∈ K) {v : V} (hv : v ∈ r) (x : Over s p v) : lft s hp hr hv x (pnt hv) = x :=
  (exists_lft s hp hr hv x).choose_spec.1

lemma lft_over {r : Finset V} (hr : r ∈ K) {v : V} (hv : v ∈ r) (x : Over s p v) (y) :
    p (lft s hp hr hv x y) = incl s hr y := congrFun (exists_lft s hp hr hv x).choose_spec.2 y

/-- Two copies of a simplex with a common point are equal. This also holds for a face. -/
lemma lft_eq {r r' : Finset V} (hr : r ∈ K) (hr' : r' ∈ K) (sub : r' ⊆ r) {v w : V} (hv : v ∈ r) (hw : w ∈ r')
    {x : Over s p v} {x' : Over s p w} {y : V → ℝ} (hy : y ∈ Simplex r')
    (e : lft s hp hr hv x ⟨y, hy.1, hy.2.1, hy.2.2.trans sub⟩ = lft s hp hr' hw x' ⟨y, hy⟩) {z : V → ℝ} (hz : z ∈ Simplex r') :
    lft s hp hr hv x ⟨z, hz.1, hz.2.1, hz.2.2.trans sub⟩ = lft s hp hr' hw x' ⟨z, hz⟩ := by
  have : PreconnectedSpace (Simplex r') := isPreconnected_iff_preconnectedSpace.mp (simplex_convex r').isPreconnected
  let i : Simplex r' → Simplex r := fun z => ⟨z, z.2.1, z.2.2.1, z.2.2.2.trans sub⟩
  have ci : Continuous i := continuous_subtypeVal.subtype_mk _
  exact congrFun (hp.eq_of_comp_eq ((lft s hp hr hv x).continuous.comp ci) (lft s hp hr' hw x').continuous
    (funext fun z => (lft_over s hp hr hv x _).trans (lft_over s hp hr' hw x' z).symm) ⟨y, hy⟩ e) ⟨z, hz⟩

/-- The end over `w` of the copy of the edge `vw` that starts in `x`. -/
def way [∀ v, Nonempty (Over s p v)] (v w : V) (x : Over s p v) : Over s p w :=
  if h : {v, w} ∈ K then ⟨lft s hp h (Finset.mem_insert_self _ _) x
    (pnt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), lft_over s hp h _ x _⟩
  else Classical.arbitrary _

variable [∀ v, Nonempty (Over s p v)]

lemma way_eq {r : Finset V} (hr : r ∈ K) {v w : V} (hv : v ∈ r) (hw : w ∈ r) (x : Over s p v) :
    lft s hp hr hv x (pnt hw) = way s hp v w x := by
  have h : {v, w} ∈ K := s.down r hr _ (by simp [Finset.insert_subset_iff, hv, hw]) (by simp)
  unfold way
  rw [dite_eq_left h]
  refine lft_eq s hp hr h (by simp [Finset.insert_subset_iff, hv, hw]) hv (Finset.mem_insert_self _ _)
    (vert_simplex (Finset.mem_insert_self v {w})) ?_ _
  exact (lft_at s hp hr hv x).trans (lft_at s hp h _ x).symm

lemma way_comp {r : Finset V} (hr : r ∈ K) {v w u : V} (hv : v ∈ r) (hw : w ∈ r) (hu : u ∈ r) (x : Over s p v) :
    way s hp w u (way s hp v w x) = way s hp v u x := by
  apply Subtype.ext
  rw [← way_eq s hp hr hv hu, ← way_eq s hp hr hw hu]
  refine (lft_eq s hp hr hr subset_rfl hv hw (vert_simplex hw) ?_ _).symm
  exact (way_eq s hp hr hv hw x).trans (lft_at s hp hr hw _).symm

/-- The points over the vertices, joined by the copies of the edges. -/
def ways : Transport K (Over s p) where
  t := way s hp
  refl v x := by
    apply Subtype.ext
    rw [← way_eq s hp (s.vertex v) (Finset.mem_singleton_self v) (Finset.mem_singleton_self v)]
    exact lft_at s hp _ _ x
  symm v w h x := by
    have a := Finset.mem_insert_self v {w}
    rw [way_comp s hp h.2 a (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) a]
    apply Subtype.ext
    rw [← way_eq s hp h.2 a a]
    exact lft_at s hp _ _ x
  tri v w u h x := way_comp s hp h.2.2.2 (by simp) (by simp) (by simp) x

/-! ### The homeomorphism -/

variable [∀ v, Fintype (Over s p v)]

omit [TopologicalSpace E] [∀ v, Nonempty (Over s p v)] in
lemma push_simplex {r : Finset (Σ v, Over s p v)} {y : (Σ v, Over s p v) → ℝ} (h : y ∈ Simplex r) :
    push y ∈ Simplex (r.image Sigma.fst) := by
  refine ⟨fun v => Finset.sum_nonneg fun x _ => h.1 _, by rw [push_sum]; exact h.2.1, ?_⟩
  rw [push_supp h.1]; exact Finset.image_subset_image h.2.2

/-- The copy of a simplex `r` of the complex of the copies, as a map to `E`. -/
def copy {r : Finset (Σ v, Over s p v)} (hr : r ∈ total (ways s hp)) {a : Σ v, Over s p v} (ha : a ∈ r) :
    C(Simplex r, E) :=
  (lft s hp (mem_total.mp hr).2.1 (Finset.mem_image_of_mem _ ha) a.2).comp
    ⟨fun y => ⟨push y, push_simplex s y.2⟩, (continuous_push.comp continuous_subtypeVal).subtype_mk _⟩

/-- The copies agree on common faces. -/
lemma copy_eq {r r' : Finset (Σ v, Over s p v)} (hr : r ∈ total (ways s hp)) (hr' : r' ∈ total (ways s hp))
    (sub : r' ⊆ r) {a b : Σ v, Over s p v} (ha : a ∈ r) (hb : b ∈ r') {y} (hy : y ∈ Simplex r') :
    copy s hp hr ha ⟨y, hy.1, hy.2.1, hy.2.2.trans sub⟩ = copy s hp hr' hb ⟨y, hy⟩ := by
  refine lft_eq s hp _ _ (Finset.image_subset_image sub) _ _ (vert_simplex (Finset.mem_image_of_mem _ hb)) ?_ _
  refine (way_eq s hp (mem_total.mp hr).2.1 _ (Finset.mem_image_of_mem _ (sub hb)) a.2).trans ?_
  refine Eq.trans ?_ (lft_at s hp _ _ b.2).symm
  exact congrArg Subtype.val ((mem_total.mp hr).2.2 a ha b (sub hb))

/-- The map from the space of the complex to `E`. -/
def G (y : Real (total (ways s hp))) : E :=
  copy s hp y.2.2.2 (supp_nonempty y.2.2.1).choose_spec ⟨y, simplex_of y.2⟩

lemma G_eq {r : Finset (Σ v, Over s p v)} (hr : r ∈ total (ways s hp)) {a : Σ v, Over s p v} (ha : a ∈ r)
    (y : Real (total (ways s hp))) (hy : (y : (Σ v, Over s p v) → ℝ) ∈ Simplex r) : G s hp y = copy s hp hr ha ⟨y, hy⟩ :=
  (copy_eq s hp hr y.2.2.2 hy.2.2 ha _ (simplex_of y.2)).symm

lemma p_G (y : Real (total (ways s hp))) : p (G s hp y) = P (ways s hp) y := lft_over s hp _ _ _ _

lemma continuous_G : Continuous (G s hp) := by
  have fin : LocallyFinite fun r : {r // r ∈ total (ways s hp)} =>
      {y : Real (total (ways s hp)) | (y : (Σ v, Over s p v) → ℝ) ∈ Simplex r.1} := locallyFinite_of_finite _
  refine fin.continuous ?_ (fun r => (simplex_closed r.1).preimage continuous_subtypeVal) fun r => ?_
  · exact eq_univ_of_forall fun y => mem_iUnion.mpr ⟨⟨_, y.2.2.2⟩, simplex_of y.2⟩
  · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mem_total.mp r.2).1
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun y : {y : Real (total (ways s hp)) | (y : (Σ v, Over s p v) → ℝ) ∈ Simplex r.1} =>
        copy s hp r.2 ha ⟨y.1, y.2⟩ :=
      (copy s hp r.2 ha).continuous.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    exact this.congr fun y => (G_eq s hp r.2 ha y.1 y.2).symm

lemma injective_G : Function.Injective (G s hp) := by
  intro y y' e
  have e1 : push (y : (Σ v, Over s p v) → ℝ) = push (y' : (Σ v, Over s p v) → ℝ) := by
    have := (p_G s hp y).symm.trans ((congrArg p e).trans (p_G s hp y'))
    exact congrArg Subtype.val this
  -- the two simplices have the same image
  have im : (supp (y : (Σ v, Over s p v) → ℝ)).image Sigma.fst = (supp (y' : (Σ v, Over s p v) → ℝ)).image Sigma.fst := by
    rw [← push_supp fun a => (y.2.1 a).1, ← push_supp fun a => (y'.2.1 a).1, e1]
  obtain ⟨a, ha⟩ := supp_nonempty y.2.2.1
  obtain ⟨b, hb, ab⟩ := Finset.mem_image.mp (im ▸ Finset.mem_image_of_mem _ ha)
  obtain ⟨v, x⟩ := a
  obtain ⟨w, x'⟩ := b
  obtain rfl : w = v := ab
  rw [G_eq s hp y.2.2.2 ha y (simplex_of y.2), G_eq s hp y'.2.2.2 hb y' (simplex_of y'.2)] at e
  -- so they are equal, since they have a common point
  have hx : x = x' := by
    apply Subtype.ext
    have h1 := mem_total.mp y.2.2.2 |>.2.1
    have h2 := mem_total.mp y'.2.2.2 |>.2.1
    have m1 := Finset.mem_image_of_mem Sigma.fst ha
    have m2 := Finset.mem_image_of_mem Sigma.fst hb
    have k := lft_eq s hp h1 h2 im.symm.subset m1 m2 (x := x) (x' := x') (push_simplex s (simplex_of y'.2)) (by
      refine Eq.trans ?_ e
      exact congrArg (lft s hp h1 m1 x) (Subtype.ext e1.symm)) (vert_simplex m2)
    exact (lft_at s hp h1 m1 x).symm.trans (k.trans (lft_at s hp h2 m2 x'))
  subst hx
  have same : supp (y : (Σ v, Over s p v) → ℝ) = supp (y' : (Σ v, Over s p v) → ℝ) := by
    rw [eq_lift y.2.2.2 ha, eq_lift y'.2.2.2 hb, im]
  apply Subtype.ext
  funext c
  by_cases hc : c ∈ supp (y : (Σ v, Over s p v) → ℝ)
  · rw [← push_eq y.2.2.2 (simplex_of y.2) hc, ← push_eq y'.2.2.2 (simplex_of y'.2) (same ▸ hc), e1]
  · rw [zero_of (simplex_of y.2) hc, zero_of (simplex_of y'.2) (same ▸ hc)]

lemma surjective_G : Function.Surjective (G s hp) := by
  intro e
  -- the copy through `e` of the simplex around the image of `e`
  have hz := (p e).2
  obtain ⟨v, hv⟩ := supp_nonempty hz.2.1
  have hr := hz.2.2
  have := (simplex_convex (supp (p e : V → ℝ))).contractibleSpace ⟨_, vert_simplex hv⟩
  have := (simplex_convex (supp (p e : V → ℝ))).locallyPathConnectedSpace
  obtain ⟨F, hF, ov⟩ := (hp.existsUnique_continuousMap_lifts (incl s hr) ⟨p e, simplex_of hz⟩ e rfl).exists
  let x : Over s p v := ⟨F (pnt hv), congrFun ov _⟩
  have hF' : F = lft s hp hr hv x := by
    refine DFunLike.coe_injective ?_
    exact hp.eq_of_comp_eq F.continuous (lft s hp hr hv x).continuous
      (ov.trans (funext fun y => (lft_over s hp hr hv x y).symm)) (pnt hv) (lft_at s hp hr hv x).symm
  have pos : 0 < (p e : V → ℝ) v := mem_supp.mp hv
  let y : Real (total (ways s hp)) := ⟨pull (ways s hp) ⟨v, x⟩ (p e), pull_mem s hz pos⟩
  have hy : push (y : (Σ v, Over s p v) → ℝ) = p e := push_pull s hz pos
  have ha : (⟨v, x⟩ : Σ v, Over s p v) ∈ supp (y : (Σ v, Over s p v) → ℝ) := by
    rw [mem_supp]
    change 0 < pull (ways s hp) ⟨v, x⟩ (p e) ⟨v, x⟩
    unfold pull
    rw [ite_eq_left ⟨Or.inl rfl, (ways s hp).refl v x⟩]; exact pos
  refine ⟨y, ?_⟩
  rw [G_eq s hp y.2.2.2 ha y (simplex_of y.2), ← hF, hF']
  have im : (supp (y : (Σ v, Over s p v) → ℝ)).image Sigma.fst = supp (p e : V → ℝ) := by
    rw [← push_supp fun a => (y.2.1 a).1, hy]
  have key {r r' : Finset V} (h : r = r') (hr : r ∈ K) (hr' : r' ∈ K) (hv : v ∈ r) (hv' : v ∈ r') {z z' : V → ℝ}
      (hz : z ∈ Simplex r) (hz' : z' ∈ Simplex r') (e : z = z') :
      lft s hp hr hv x ⟨z, hz⟩ = lft s hp hr' hv' x ⟨z', hz'⟩ := by subst h; subst e; rfl
  exact key im _ _ _ _ _ _ hy

include s hp in
omit [∀ v, Nonempty (Over s p v)] [∀ v, Fintype (Over s p v)] in
/-- Part (a) of top.surfaces.coverings, for `|K|` itself: a connected covering with `d` sheets is the space of a
complex `L` as in (b) of top.surfaces.words with `χ(L) = d χ(K)`, and `L` is orientable if `K` is. -/
theorem triangulated_covering [ConnectedSpace E] {d : ℕ} (hd : 0 < d) (sheets : ∀ z, Nat.card (p ⁻¹' {z}) = d) :
    ∃ (V' : Type (max u w)) (_ : DecidableEq V') (_ : Fintype V') (L : Finset (Finset V')), IsSurface L ∧
      Nonempty (E ≃ₜ Real L) ∧ Complexes.chi L = d * Complexes.chi K ∧ (Orientable K → Orientable L) := by
  have cd (v : V) : Nat.card (Over s p v) = d := sheets (vert s v)
  have fin (v) : Finite (Over s p v) := Nat.finite_of_card_ne_zero (by rw [cd]; omega)
  let ft (v) : Fintype (Over s p v) := Fintype.ofFinite _
  have ne (v) : Nonempty (Over s p v) := (Nat.card_pos_iff.mp (by rw [cd]; exact hd)).1
  have t2 : T2Space E := by
    refine ⟨fun x y xy => ?_⟩
    by_cases h : p x = p y
    · exact hp.isSeparatedMap x y h xy
    · obtain ⟨U, W, hU, hW, hx, hy, k⟩ := t2_separation h
      exact ⟨_, _, hU.preimage hp.continuous, hW.preimage hp.continuous, hx, hy, k.preimage p⟩
  have := compact_total (total_down (ways s hp) s)
  let e : Real (total (ways s hp)) ≃ₜ E := (continuous_G s hp).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨injective_G s hp, surjective_G s hp⟩)
  exact pack (ways s hp) s e.symm fun v => by rw [← Nat.card_eq_fintype_card, cd]

end
end Arche.Lessons.SurfaceWords.CoveringLifts
