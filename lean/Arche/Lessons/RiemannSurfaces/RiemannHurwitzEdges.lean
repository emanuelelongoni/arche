import Arche.Lessons.RiemannSurfaces.RiemannHurwitzTriangles
import Arche.Lessons.Degree.Invariance
import Mathlib.Geometry.Manifold.ChartedSpace

/-! In a surface divided into triangles each edge belongs to exactly two triangles, by the
invariance of domain. This is used for the independence of the Euler number of the division. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzEdges
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology
open RiemannHurwitzTriangles

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- An injective continuous map from an open set of the plane to a surface has an open image. -/
lemma open_range {U : Set ℂ} (oU : IsOpen U) {g : U → X} (cg : Continuous g)
    (ig : Function.Injective g) : IsOpen (range g) := by
  rw [isOpen_iff_mem_nhds]
  classical
  rintro _ ⟨u, rfl⟩
  let c := chartAt ℂ (g u)
  let G : ℂ → X := fun z => if h : z ∈ U then g ⟨z, h⟩ else g u
  have eG (z) (h : z ∈ U) : G z = g ⟨z, h⟩ := dite_eq_left h
  have cG : ContinuousOn G U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert cg using 1
    ext z; exact eG z z.2
  have oW : IsOpen (U ∩ G ⁻¹' c.source) := cG.isOpen_inter_preimage oU c.open_source
  have key := Arche.Lessons.Degree.Invariance.open_image oW (f := fun z => c (G z))
    (c.continuousOn.comp (cG.mono inter_subset_left) fun z hz => hz.2) (by
      intro z hz w hw h
      have := c.injOn hz.2 hw.2 h
      rw [eG z hz.1, eG w hw.1] at this
      exact congrArg Subtype.val (ig this))
  have sub : (fun z => c (G z)) '' (U ∩ G ⁻¹' c.source) ⊆ c.target := by
    rintro _ ⟨z, hz, rfl⟩; exact c.map_source hz.2
  have o2 := c.symm.isOpen_image_of_subset_source key sub
  refine mem_of_superset (o2.mem_nhds ⟨c (g u), ⟨u, ⟨u.2, ?_⟩, by simp only [eG u u.2]⟩,
    c.left_inv (mem_chart_source ℂ _)⟩) ?_
  · rw [mem_preimage, eG u u.2]; exact mem_chart_source ℂ _
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [c.left_inv hz.2, eG z hz.1]
    exact ⟨_, rfl⟩

/-- The point on the segment from the point `p` of the side opposite to the corner `k` to `k`. -/
def cone (k : Fin 3) (p : Tri) (hp : p.1 k = 0) (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : Tri :=
  ⟨fun l => if l = k then h else (1 - h) * p.1 l, fun l => by
    dsimp only; split
    · exact h0
    · exact mul_nonneg (by linarith) (p.2.1 l), by
    have : ∀ l, (if l = k then h else (1 - h) * p.1 l) = (if l = k then h else 0) + (1 - h) * p.1 l := by
      intro l; split
      · next e => rw [e, hp]; ring
      · ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, p.2.2]
    simp⟩

lemma cone_inj {k : Fin 3} {p q : Tri} {hp hq} {h h' : ℝ} {h0 h1 h0' h1'}
    (e : cone k p hp h h0 h1 = cone k q hq h' h0' h1') (lt : h < 1) : h = h' ∧ p = q := by
  have a := congrFun (congrArg Subtype.val e) k
  simp only [cone, ite_true] at a
  subst a
  refine ⟨rfl, Subtype.ext (funext fun l => ?_)⟩
  by_cases hl : l = k
  · rw [hl, hp, hq]
  · have b := congrFun (congrArg Subtype.val e) l
    simp only [cone, hl, ite_false] at b
    exact mul_left_cancel₀ (by linarith) b

lemma cone_zero {k : Fin 3} {p : Tri} {hp h0 h1} : cone k p hp 0 h0 h1 = p := by
  refine Subtype.ext (funext fun l => ?_)
  by_cases hl : l = k
  · simp [cone, hl, hp]
  · simp [cone, hl]

lemma supp_compl {k : Fin 3} {p : Tri} (h : supp p = {k}ᶜ) (l : Fin 3) : p.1 l = 0 ↔ l = k := by
  have := congrArg (l ∈ ·) h
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
    Finset.mem_singleton, eq_iff_iff] at this
  exact not_iff_not.mp this

lemma cone_supp {k : Fin 3} {p : Tri} {hp} {h : ℝ} {h0 h1} (hs : supp p = {k}ᶜ) (pos : 0 < h)
    (lt : h < 1) : supp (cone k p hp h h0 h1) = Finset.univ := by
  ext l
  simp only [mem_supp, Finset.mem_univ, iff_true, cone]
  split
  · exact pos.ne'
  · next hl => exact mul_ne_zero (by linarith) fun e => hl ((supp_compl hs l).mp e)

/-- The point of the side opposite to `k` with the parameter `s`. -/
def side (k : Fin 3) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : Tri :=
  ⟨fun l => if l = k then 0 else if l = k + 1 then 1 - s else s, fun l => by
    dsimp only; split
    · exact le_rfl
    · split <;> linarith, by
    rw [Fin.sum_univ_three]; fin_cases k <;> simp⟩

lemma side_supp {k : Fin 3} {s : ℝ} {h0 h1} (a : 0 < s) (b : s < 1) :
    supp (side k s h0 h1) = {k}ᶜ := by
  ext l
  simp only [mem_supp, side, Finset.mem_compl, Finset.mem_singleton]
  by_cases hl : l = k
  · simp [hl]
  · simp only [hl, ite_false]
    split
    · simp; linarith
    · simp [a.ne']

variable (𝒯 : Triangulation X)

/-- The open side of the triangle `t` opposite to the corner `k`. -/
def edge (t : 𝒯.T) (k : Fin 3) : Set X := 𝒯.φ t '' face {k}ᶜ

/-- Two triangles with a common side cover a neighbourhood of the points of the side. -/
lemma two_cover {t t' : 𝒯.T} (ne : t ≠ t') {k k' : Fin 3} (he : edge 𝒯 t k = edge 𝒯 t' k') :
    ∃ O : Set X, IsOpen O ∧ O ⊆ range (𝒯.φ t) ∪ range (𝒯.φ t') ∧ (O ∩ edge 𝒯 t k).Nonempty := by
  let U : Set ℂ := Complex.re ⁻¹' Ioo 0 1 ∩ Complex.im ⁻¹' Ioo (-1) 1
  have oU : IsOpen U :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  let p (u : U) : Tri := side k u.1.re u.2.1.1.le u.2.1.2.le
  have sp (u : U) : supp (p u) = {k}ᶜ := side_supp u.2.1.1 u.2.1.2
  have cre : Continuous fun u : U => u.1.re := Complex.continuous_re.comp continuous_subtypeVal
  have cim : Continuous fun u : U => u.1.im := Complex.continuous_im.comp continuous_subtypeVal
  have cp : Continuous p := by
    refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
    by_cases h : l = k
    · simp only [h, ite_true]; exact continuous_const
    · by_cases h' : l = k + 1
      · simp only [h', ite_true]
        split
        · exact continuous_const
        · exact continuous_const.sub cre
      · simp only [h, h', ite_false]; exact cre
  have ip (u v : U) (h : p u = p v) : u.1.re = v.1.re := by
    have := congrFun (congrArg Subtype.val h) (k + 2)
    simp only [p, side] at this
    have a : k + 2 ≠ k := by fin_cases k <;> decide
    have b : k + 2 ≠ k + 1 := by fin_cases k <;> decide
    simpa [a, b] using this
  -- the points of the common side in the coordinates of the second triangle
  have ex (u : U) : ∃ q ∈ face {k'}ᶜ, 𝒯.φ t' q = 𝒯.φ t (p u) :=
    (he ▸ (⟨p u, sp u, rfl⟩ : 𝒯.φ t (p u) ∈ edge 𝒯 t k) : _ ∈ edge 𝒯 t' k')
  choose q hq eq using ex
  have cq : Continuous q := by
    have em : IsEmbedding (𝒯.φ t') := ((𝒯.cont t').isClosedEmbedding (𝒯.inj t')).isEmbedding
    rw [em.isInducing.continuous_iff, show 𝒯.φ t' ∘ q = fun u => 𝒯.φ t (p u) from funext eq]
    exact (𝒯.cont t).comp cp
  let P (u : U) : Tri := cone k (p u) ((supp_compl (sp u) k).mpr rfl) (max u.1.im 0)
    (le_max_right _ _) (max_le u.2.2.2.le zero_le_one)
  let Q (u : U) : Tri := cone k' (q u) ((supp_compl (hq u) k').mpr rfl) (max (-u.1.im) 0)
    (le_max_right _ _) (max_le (by linarith [u.2.2.1]) zero_le_one)
  have cone_cont {k : Fin 3} {p : U → Tri} (cp : Continuous p) {h : U → ℝ} (ch : Continuous h) (l) :
      Continuous fun u => if l = k then h u else (1 - h u) * (p u).1 l := by
    split
    · exact ch
    · exact (continuous_const.sub ch).mul ((continuous_apply l).comp (continuous_subtypeVal.comp cp))
  have cP : Continuous P := Continuous.subtype_mk (continuous_pi fun l =>
    cone_cont cp (cim.max continuous_const) l) _
  have cQ : Continuous Q := Continuous.subtype_mk (continuous_pi fun l =>
    cone_cont cq (cim.neg.max continuous_const) l) _
  let g : U → X := fun u => if 0 ≤ u.1.im then 𝒯.φ t (P u) else 𝒯.φ t' (Q u)
  have cg : Continuous g := by
    refine Continuous.if_le ((𝒯.cont t).comp cP) ((𝒯.cont t').comp cQ) continuous_const cim ?_
    intro u hu
    have a : P u = p u := by simp only [P, ← hu, max_self, cone_zero]
    have b : Q u = q u := by simp only [Q, ← hu, neg_zero, max_self, cone_zero]
    rw [a, b, eq]
  have full (v : U) (h : ¬ 0 ≤ v.1.im) : supp (Q v) = Finset.univ :=
    cone_supp (hq v) (lt_max_of_lt_left (by linarith)) (max_lt (by linarith [v.2.2.1]) one_pos)
  have ig : Function.Injective g := by
    have mixed (u v : U) (h : ¬ 0 ≤ v.1.im) : 𝒯.φ t (P u) ≠ 𝒯.φ t' (Q v) := fun e =>
      ne (𝒯.distinct _ _ _ _ e.symm (full v h)).symm
    intro u v e
    simp only [g] at e
    split at e <;> split at e
    · next hu hv =>
      obtain ⟨a, b⟩ := cone_inj (𝒯.inj t e) (max_lt u.2.2.2 one_pos)
      rw [max_eq_left hu, max_eq_left hv] at a
      exact Subtype.ext (Complex.ext (ip u v b) a)
    · next hu hv => exact absurd e (mixed u v hv)
    · next hu hv => exact absurd e.symm (mixed v u hu)
    · next hu hv =>
      obtain ⟨a, b⟩ := cone_inj (𝒯.inj t' e) (max_lt (by linarith [u.2.2.1]) one_pos)
      rw [max_eq_left (by linarith), max_eq_left (by linarith)] at a
      have c : p u = p v := 𝒯.inj t (by rw [← eq, ← eq, b])
      exact Subtype.ext (Complex.ext (ip u v c) (by linarith))
  let m : U := ⟨⟨1 / 2, 0⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨range g, open_range oU cg ig, ?_, g m, ⟨m, rfl⟩, p m, sp m, ?_⟩
  · rintro _ ⟨u, rfl⟩
    simp only [g]
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  · have : P m = p m := by simp only [P, m, max_self, cone_zero]
    simp only [g, m, le_refl, ite_true]
    exact congrArg _ this.symm

/-- One triangle does not cover a neighbourhood of a point of its side. -/
lemma one_cover {t : 𝒯.T} {k : Fin 3} {O : Set X} (oO : IsOpen O) (sO : O ⊆ range (𝒯.φ t)) {m : X}
    (hm : m ∈ O) : m ∉ edge 𝒯 t k := by
  rintro ⟨a, ha, rfl⟩
  let c := chartAt ℂ (𝒯.φ t a)
  have em : IsEmbedding (𝒯.φ t) := ((𝒯.cont t).isClosedEmbedding (𝒯.inj t)).isEmbedding
  have oW := c.isOpen_image_of_subset_source (oO.inter c.open_source) inter_subset_right
  have ex (z : ℂ) (hz : z ∈ c '' (O ∩ c.source)) : ∃ x, 𝒯.φ t x = c.symm z := by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [c.left_inv hy.2]
    exact sO hy.1
  choose! ρ hρ using ex
  have cρ : ContinuousOn ρ (c '' (O ∩ c.source)) := by
    rw [em.isInducing.continuousOn_iff]
    refine (c.continuousOn_symm.mono ?_).congr fun z hz => hρ z hz
    rintro _ ⟨y, hy, rfl⟩; exact c.map_source hy.2
  let f : ℂ → ℂ := fun z => ⟨(ρ z).1 k, (ρ z).1 (k + 1)⟩
  have cf : ContinuousOn f (c '' (O ∩ c.source)) := by
    have h (l : Fin 3) : ContinuousOn (fun z => (ρ z).1 l) (c '' (O ∩ c.source)) :=
      ((continuous_apply l).comp continuous_subtypeVal).comp_continuousOn cρ
    have e : f = fun z => (((ρ z).1 k : ℝ) : ℂ) + (((ρ z).1 (k + 1) : ℝ) : ℂ) * Complex.I := by
      ext z; exact (Complex.re_add_im (f z)).symm
    rw [e]
    exact (Complex.continuous_ofReal.comp_continuousOn (h _)).add
      ((Complex.continuous_ofReal.comp_continuousOn (h _)).mul continuousOn_const)
  have op := Arche.Lessons.Degree.Invariance.open_image oW cf (by
    intro z hz w hw h
    have a1 : (ρ z).1 k = (ρ w).1 k := congrArg Complex.re h
    have a2 : (ρ z).1 (k + 1) = (ρ w).1 (k + 1) := congrArg Complex.im h
    have s1 := (ρ z).2.2
    have s2 := (ρ w).2.2
    rw [Fin.sum_univ_three] at s1 s2
    have : ρ z = ρ w := by
      refine Subtype.ext (funext fun l => ?_)
      fin_cases k <;> simp at a1 a2 <;> fin_cases l <;> simp <;> linarith
    have e : c.symm z = c.symm w := by rw [← hρ z hz, ← hρ w hw, this]
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', rfl⟩ := hw
    rw [c.left_inv hy.2, c.left_inv hy'.2] at e
    rw [e])
  have ma : c (𝒯.φ t a) ∈ c '' (O ∩ c.source) := ⟨_, ⟨hm, mem_chart_source ℂ _⟩, rfl⟩
  have ra : ρ (c (𝒯.φ t a)) = a := 𝒯.inj t (by
    rw [hρ _ ma, c.left_inv (mem_chart_source ℂ _)])
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp op _ ⟨_, ma, rfl⟩
  have : f (c (𝒯.φ t a)) - (r / 2 : ℝ) ∈ Metric.ball (f (c (𝒯.φ t a))) r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨z, -, hz⟩ := h this
  have a1 := congrArg Complex.re hz
  have : (ρ z).1 k = a.1 k - r / 2 := by
    rw [Complex.sub_re, Complex.ofReal_re] at a1
    simpa only [f, ra] using a1
  rw [(supp_compl ha k).mpr rfl] at this
  have := (ρ z).2.1 k
  linarith

/-- Each edge belongs to exactly two triangles. -/
theorem two_triangles (t : 𝒯.T) (k : Fin 3) : {t' | ∃ k', edge 𝒯 t' k' = edge 𝒯 t k}.ncard = 2 := by
  have := 𝒯.finite
  let A : Set 𝒯.T := {t' | ∃ k', edge 𝒯 t' k' = edge 𝒯 t k}
  have tA : t ∈ A := ⟨k, rfl⟩
  have sp : supp (side k (1 / 2) (by norm_num) (by norm_num)) = {k}ᶜ :=
    side_supp (by norm_num) (by norm_num)
  -- a second triangle
  have two : ∃ t' ∈ A, t' ≠ t := by
    by_contra hn
    push Not at hn
    let m := 𝒯.φ t (side k (1 / 2) (by norm_num) (by norm_num))
    have mk : m ∈ edge 𝒯 t k := ⟨_, sp, rfl⟩
    have cl : IsClosed (⋃ t' ∈ ({t}ᶜ : Set 𝒯.T), range (𝒯.φ t')) :=
      (toFinite _).isClosed_biUnion fun t' _ => (isCompact_range (𝒯.cont t')).isClosed
    refine one_cover 𝒯 (t := t) cl.isOpen_compl (fun y hy => ?_) ?_ mk
    · obtain ⟨t', x, rfl⟩ := 𝒯.cover y
      by_cases e : t' = t
      · subst e; exact ⟨x, rfl⟩
      · refine absurd ?_ hy
        simp only [mem_iUnion]
        exact ⟨t', e, x, rfl⟩
    · intro h
      obtain ⟨t', ht', x, hx⟩ := mem_iUnion₂.mp h
      obtain ⟨c, f⟩ := 𝒯.meet _ _ _ _ hx
      rw [sp] at c f
      have : ∃ k', supp x = {k'}ᶜ := by
        have : (supp x)ᶜ.card = 1 := by
          rw [Finset.card_compl, c, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
        obtain ⟨k', hk'⟩ := Finset.card_eq_one.mp this
        exact ⟨k', by rw [← hk', compl_compl]⟩
      obtain ⟨k', hk'⟩ := this
      rw [hk'] at f
      exact ht' (hn t' ⟨k', f⟩)
  obtain ⟨t', ⟨k', h'⟩, ne⟩ := two
  -- no third triangle
  have : A = {t, t'} := by
    refine subset_antisymm ?_ (insert_subset tA (singleton_subset_iff.mpr ⟨k', h'⟩))
    rintro s ⟨l, hl⟩
    by_contra hs
    obtain ⟨O, oO, sO, y, yO, yE⟩ := two_cover 𝒯 (Ne.symm ne) h'.symm
    rw [← hl] at yE
    obtain ⟨x, -, rfl⟩ := yE
    obtain ⟨w, hw, wf⟩ := mem_closure_iff_nhds.mp (interior_dense x) _
      ((𝒯.cont s).continuousAt.preimage_mem_nhds (oO.mem_nhds yO))
    rcases sO hw with ⟨x', e⟩ | ⟨x', e⟩
    · exact hs (.inl (𝒯.distinct _ _ _ _ e.symm wf))
    · exact hs (.inr (𝒯.distinct _ _ _ _ e.symm wf))
  change A.ncard = 2
  rw [this, ncard_pair ne.symm]

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzEdges
