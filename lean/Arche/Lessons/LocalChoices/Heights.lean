import Arche.Lessons.LocalChoices.SharedClasses
import Arche.Lessons.Sheaves.EgFunctions
import Arche.Lessons.Heights.Tree
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Monoid

/-! Certificate for `top.choices.heights.proof`: for the cover of a graph by the stars of its vertices
the cocycles are the differences along the edges, the coboundaries are the differences of heights, and
the classes are the free choices on the edges outside a spanning tree. -/

namespace Arche.Lessons.LocalChoices.Heights
open TopologicalSpace Sheaves SharedClasses SimpleGraph
open Arche.Lessons.Heights.Basic
open scoped unitInterval

/-! ### The space of a graph -/

section Space
variable {V : Type}

open Classical in
/-- The point that divides the edge from `v` to `w` in the ratio `t : 1 - t`: the function on the
vertices with the value `1 - t` at `v` and `t` at `w`. For `v = w` it is the vertex `v`. -/
noncomputable def pt (v w : V) (t : ℝ) : V → ℝ := fun u =>
  (if u = v then 1 - t else 0) + if u = w then t else 0

/-- `|Γ|`, as the subspace of `ℝ^V` that consists of the vertices and the segments between
neighbours. -/
def Space (G : SimpleGraph V) : Type :=
  {p : V → ℝ // ∃ (v w : V) (t : I), (v = w ∨ G.Adj v w) ∧ p = pt v w t}

variable {G : SimpleGraph V}

instance : TopologicalSpace (Space G) := inferInstanceAs (TopologicalSpace (Subtype _))

lemma pt_left {v w : V} (h : v ≠ w) (t : ℝ) : pt v w t v = 1 - t := by simp [pt, h]
lemma pt_right {v w : V} (h : v ≠ w) (t : ℝ) : pt v w t w = t := by simp [pt, h.symm]
lemma pt_self (v : V) (t : ℝ) : pt v v t v = 1 := by simp [pt]
lemma pt_other {u v w : V} (hv : u ≠ v) (hw : u ≠ w) (t : ℝ) : pt v w t u = 0 := by simp [pt, hv, hw]
lemma pt_same (v : V) (t : ℝ) : pt v v t = pt v v 0 := by
  funext u; by_cases h : u = v <;> simp [pt, h]
lemma pt_swap (v w : V) (t : ℝ) : pt v w t = pt w v (1 - t) := by
  funext u; simp [pt, add_comm]
lemma pt_zero (v w : V) : pt v w 0 = pt v v 0 := by
  funext u; simp [pt]

/-- The edge from `v` to `w` as a copy of `[0, 1]`, or the constant map to `v` for `v = w`. -/
noncomputable def seg {v w : V} (h : v = w ∨ G.Adj v w) (t : I) : Space G := ⟨pt v w t, v, w, t, h, rfl⟩

/-- The vertices as points. -/
noncomputable def vert (G : SimpleGraph V) (v : V) : Space G := seg (.inl (rfl : v = v)) 0

lemma continuous_seg {v w : V} (h : v = w ∨ G.Adj v w) : Continuous (seg h) := by
  refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
  unfold pt
  split_ifs <;> fun_prop

/-- All edges and all vertices together: each edge occurs once in each direction. -/
noncomputable def glueMap (G : SimpleGraph V) : V ⊕ (G.Dart × I) → Space G :=
  Sum.elim (vert G) fun y => seg (.inr y.1.adj) y.2

/-- The model is the space of the text: it has the quotient topology of the vertices and the copies
of `[0, 1]`; -/
lemma glueMap_quotient [Finite V] : letI : TopologicalSpace V := ⊥
    letI : TopologicalSpace G.Dart := ⊥
    Topology.IsQuotientMap (glueMap G) := by
  let _ : TopologicalSpace V := ⊥
  let _ : TopologicalSpace G.Dart := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  have _ : DiscreteTopology G.Dart := ⟨rfl⟩
  have _ : Finite G.Dart := Finite.of_injective (fun d => d.toProd) Dart.toProd_injective
  have _ : T2Space (Space G) := inferInstanceAs (T2Space (Subtype _))
  have c : Continuous (glueMap G) := continuous_of_discreteTopology.sumElim
    (continuous_prod_of_discrete_left.2 fun d => continuous_seg (.inr d.adj))
  refine c.isClosedMap.isQuotientMap c ?_
  rintro ⟨-, v, w, t, h, rfl⟩
  rcases h with rfl | h
  · exact ⟨.inl v, Subtype.ext (pt_same v t).symm⟩
  · exact ⟨.inr (⟨(v, w), h⟩, t), rfl⟩

/-- its ends are glued to the two vertices, different vertices stay different, and an inner point of
an edge is glued only to the same point of the same edge in the other direction. -/
lemma glueMap_fibres : (∀ v w : V, vert G v = vert G w → v = w) ∧
    (∀ (v w : V) (h : G.Adj v w), seg (.inr h) 0 = vert G v ∧ seg (.inr h) 1 = vert G w) ∧
    (∀ (v w : V) (h : G.Adj v w) (t : I), 0 < t → t < 1 → ∀ u, seg (.inr h) t ≠ vert G u) ∧
    ∀ (v w v' w' : V) (h : G.Adj v w) (h' : G.Adj v' w') (t t' : I), 0 < t → t < 1 →
      (seg (.inr h) t = seg (.inr h') t' ↔
        (v = v' ∧ w = w' ∧ t = t') ∨ (v = w' ∧ w = v' ∧ t = σ t')) := by
  have zero : ∀ {v : V}, (vert G v).1 = pt v v 0 := by intro v; simp [vert, seg]
  refine ⟨fun v w h => ?_, fun v w h => ⟨?_, ?_⟩, fun v w h t h₀ h₁ u e => ?_, ?_⟩
  · by_contra hne
    have := congrFun (congrArg Subtype.val h) v
    rw [zero, zero, pt_self, pt_other hne hne] at this
    exact one_ne_zero this
  · exact Subtype.ext ((pt_zero v w).trans zero.symm)
  · refine Subtype.ext (Eq.trans ?_ zero.symm)
    change pt v w ((1 : I) : ℝ) = _
    rw [pt_swap, Set.Icc.coe_one, sub_self, pt_zero]
  · have h₀' : (0 : ℝ) < t := h₀
    have h₁' : (t : ℝ) < 1 := h₁
    have e' : pt v w t = pt u u 0 := (congrArg Subtype.val e).trans zero
    by_cases hu : u = v
    · subst hu
      have := congrFun e' w
      rw [pt_right h.ne, pt_other h.ne' h.ne'] at this
      linarith
    · have := congrFun e' v
      rw [pt_left h.ne, pt_other (Ne.symm hu) (Ne.symm hu)] at this
      linarith
  · intro v w v' w' h h' t t' h₀ h₁
    have h₀' : (0 : ℝ) < t := h₀
    have h₁' : (t : ℝ) < 1 := h₁
    constructor
    · intro e
      have e' : pt v w t = pt v' w' t' := congrArg Subtype.val e
      have ev := congrFun e' v
      have ew := congrFun e' w
      rw [pt_left h.ne] at ev
      rw [pt_right h.ne] at ew
      have hv : v = v' ∨ v = w' := by
        by_contra hn
        push Not at hn
        rw [pt_other hn.1 hn.2] at ev
        linarith
      have hw : w = v' ∨ w = w' := by
        by_contra hn
        push Not at hn
        rw [pt_other hn.1 hn.2] at ew
        linarith
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (h.ne rfl).elim
      · rw [pt_right h'.ne] at ew
        exact .inl ⟨rfl, rfl, Subtype.ext ew⟩
      · rw [pt_left h'.ne] at ew
        exact .inr ⟨rfl, rfl, Subtype.ext ew⟩
      · exact (h.ne rfl).elim
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · rfl
      · refine Subtype.ext ?_
        change pt v w (1 - (t' : ℝ)) = pt w v t'
        rw [pt_swap, sub_sub_cancel]

/-! ### Step 1: the stars -/

/-- The star of `v`: the points whose value at `v` is not `0`. -/
def star (G : SimpleGraph V) (v : V) : Opens (Space G) :=
  ⟨{p | 0 < p.1 v}, isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtypeVal)⟩

/-- This is `v` together with all edges at `v` without their other ends. -/
lemma mem_star {v : V} {p : Space G} : p ∈ star G v ↔
    p = vert G v ∨ ∃ (w : V) (h : G.Adj v w) (t : I), t < 1 ∧ p = seg (.inr h) t := by
  constructor
  · obtain ⟨-, a, b, t, h, rfl⟩ := p
    intro hp
    replace hp : 0 < pt a b t v := hp
    rcases h with rfl | h
    · obtain rfl : v = a := by
        by_contra hn
        rw [pt_other hn hn] at hp
        exact lt_irrefl _ hp
      exact .inl (Subtype.ext (pt_same v t))
    · by_cases ha : v = a
      · subst ha
        rw [pt_left h.ne] at hp
        exact .inr ⟨b, h, t, by change (t : ℝ) < 1; linarith, rfl⟩
      · obtain rfl : v = b := by
          by_contra hn
          rw [pt_other ha hn] at hp
          exact lt_irrefl _ hp
        rw [pt_right h.ne] at hp
        refine .inr ⟨a, h.symm, σ t, ?_, Subtype.ext (pt_swap a v t)⟩
        change 1 - (t : ℝ) < 1
        linarith
  · rintro (rfl | ⟨w, h, t, ht, rfl⟩)
    · change 0 < pt v v _ v
      rw [pt_self]; exact one_pos
    · change 0 < pt v w t v
      rw [pt_left h.ne]
      have : (t : ℝ) < 1 := ht
      linarith

lemma vert_mem (v : V) : vert G v ∈ star G v := mem_star.2 (.inl rfl)

/-- The stars cover `|Γ|`. -/
lemma star_cover (p : Space G) : ∃ v, p ∈ star G v := by
  obtain ⟨-, v, w, t, h, rfl⟩ := p
  rcases h with rfl | h
  · exact ⟨v, mem_star.2 (.inl (Subtype.ext (pt_same v t)))⟩
  · rcases lt_or_ge (t : ℝ) 1 with ht | ht
    · exact ⟨v, mem_star.2 (.inr ⟨w, h, t, ht, rfl⟩)⟩
    · refine ⟨w, ?_⟩
      change 0 < pt v w t w
      rw [pt_right h.ne]
      linarith

/-- The stars are connected. -/
lemma star_connected (v : V) : IsConnected (star G v : Set (Space G)) := by
  refine ⟨⟨_, vert_mem v⟩, isPreconnected_of_forall (vert G v) fun p hp => ?_⟩
  rcases mem_star.1 hp with rfl | ⟨w, h, t, ht, rfl⟩
  · exact ⟨{vert G v}, Set.singleton_subset_iff.2 (vert_mem v), rfl, rfl, isPreconnected_singleton⟩
  · refine ⟨seg (.inr h) '' Set.Iio 1, ?_, ⟨0, show (0 : I) < 1 from zero_lt_one, (glueMap_fibres.2.1 v w h).1⟩,
      ⟨t, ht, rfl⟩, isPreconnected_Iio.image _ (continuous_seg _).continuousOn⟩
    rintro - ⟨s, hs, rfl⟩
    exact mem_star.2 (.inr ⟨w, h, s, hs, rfl⟩)

/-- For neighbours `v`, `w` the intersection of the stars is the edge without its ends. -/
lemma star_inter {v w : V} (h : G.Adj v w) :
    ((star G v ⊓ star G w : Opens _) : Set (Space G)) = seg (.inr h) '' Set.Ioo 0 1 := by
  ext p
  constructor
  · rintro ⟨hv, hw⟩
    have hw : 0 < p.1 w := hw
    rcases mem_star.1 hv with rfl | ⟨u, h', t, ht, rfl⟩
    · change 0 < pt v v _ w at hw
      rw [pt_other h.ne' h.ne'] at hw
      exact (lt_irrefl _ hw).elim
    · change 0 < pt v u t w at hw
      obtain rfl : w = u := by
        by_contra hn
        rw [pt_other h.ne' hn] at hw
        exact lt_irrefl _ hw
      rw [pt_right h.ne] at hw
      exact ⟨t, ⟨hw, ht⟩, rfl⟩
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    refine ⟨mem_star.2 (.inr ⟨w, h, t, h₁, rfl⟩), ?_⟩
    change 0 < pt v w t w
    rw [pt_right h.ne]
    exact h₀

lemma inter_connected {v w : V} (h : G.Adj v w) :
    IsConnected ((star G v ⊓ star G w : Opens _) : Set (Space G)) := by
  rw [star_inter h]
  exact (isConnected_Ioo zero_lt_one).image _ (continuous_seg _).continuousOn

/-- If two different stars meet, their vertices are neighbours. -/
lemma adj_of_mem {v w : V} (hne : v ≠ w) {p : Space G} (hv : p ∈ star G v) (hw : p ∈ star G w) :
    G.Adj v w := by
  have hw : 0 < p.1 w := hw
  rcases mem_star.1 hv with rfl | ⟨u, h', t, ht, rfl⟩
  · change 0 < pt v v _ w at hw
    rw [pt_other hne.symm hne.symm] at hw
    exact (lt_irrefl _ hw).elim
  · change 0 < pt v u t w at hw
    obtain rfl : w = u := by
      by_contra hn
      rw [pt_other hne.symm hn] at hw
      exact lt_irrefl _ hw
    exact h'

/-- Three different stars have no common point. -/
lemma no_triple {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {p : Space G}
    (hu : p ∈ star G u) (hv : p ∈ star G v) (hw : p ∈ star G w) : False := by
  have h : p ∈ ((star G u ⊓ star G v : Opens _) : Set (Space G)) := ⟨hu, hv⟩
  rw [star_inter (adj_of_mem huv hu hv)] at h
  obtain ⟨t, -, ht⟩ := h
  replace hw : 0 < pt u v t w := (congrArg (· ∈ star G w) ht).mpr hw
  rw [pt_other huw.symm hvw.symm] at hw
  exact lt_irrefl _ hw

end Space

/-! ### Step 2: cocycles are differences -/

section Cocycles
variable {V : Type} {G : SimpleGraph V} {A : Type} [AddCommGroup A] {n : ℕ}

/-- The cover by the stars; the vertices are numbered by `e`. -/
def stars (G : SimpleGraph V) (e : Fin n ≃ V) (i : Fin n) : Opens (Space G) := star G (e i)

lemma stars_cover (e : Fin n ≃ V) : ⨆ i, stars G e i = ⊤ :=
  top_le_iff.1 fun p _ => by
    obtain ⟨v, hv⟩ := star_cover p
    exact Opens.mem_iSup.2 ⟨e.symm v, by rwa [stars, e.apply_symm_apply]⟩

/-- The constant sheaf `A` on `|Γ|`. -/
abbrev Con (G : SimpleGraph V) (A : Type) [AddCommGroup A] : Presheaf (Space G) :=
  constantSheaf (Space G) A

/-- The equation for cocycles is asked only where the three sets meet, so every cochain of degree `1`
is a cocycle. -/
lemma all_cocycles (e : Fin n ≃ V) (f : C (Con G A) (stars G e) 1) :
    δ (Con G A) (stars G e) 1 f = 0 := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases h : Function.Injective i
  · refine Subtype.ext (funext fun x => ?_)
    have hx (k) : x.1 ∈ star G (e (i k)) := mem_inter.1 x.2 k
    have hne {k l : Fin 3} (hkl : k ≠ l) : e (i k) ≠ e (i l) := fun h' => hkl (h (e.injective h'))
    exact (no_triple (hne (by decide : (0 : Fin 3) ≠ 1)) (hne (by decide : (0 : Fin 3) ≠ 2))
      (hne (by decide : (1 : Fin 3) ≠ 2)) (hx 0) (hx 1) (hx 2)).elim
  · simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, h, hab⟩ := h
    exact (δ (Con G A) (stars G e) 1 f).2.2 i a b hab h

variable (G A) in
/-- The group of the differences on `Γ` with values in `A`; pairs that are not neighbours get `0`. -/
def Diffs : AddSubgroup (V → V → A) where
  carrier := {d | IsDiff G d ∧ ∀ x y, ¬ G.Adj x y → d x y = 0}
  zero_mem' := ⟨fun _ _ _ => neg_zero.symm, fun _ _ _ => rfl⟩
  add_mem' := fun {d d'} h h' => ⟨fun x y e => by
      simp only [Pi.add_apply, h.1 x y e, h'.1 x y e, neg_add],
    fun x y e => by simp only [Pi.add_apply, h.2 x y e, h'.2 x y e, add_zero]⟩
  neg_mem' := fun {d} h => ⟨fun x y e => by simp only [Pi.neg_apply, h.1 x y e],
    fun x y e => by simp only [Pi.neg_apply, h.2 x y e, neg_zero]⟩

lemma Diffs.anti (d : Diffs G A) (x y : V) : d.1 y x = -d.1 x y := by
  by_cases h : G.Adj x y
  · exact d.2.1 x y h
  · rw [d.2.2 x y h, d.2.2 y x fun h' => h h'.symm, neg_zero]

lemma Diffs.self (d : Diffs G A) (x : V) : d.1 x x = 0 := d.2.2 x x (G.loopless.irrefl x)

/-- Differences as a cocycle: the section over `U_v ∩ U_w` is the constant `d(v, w)`. For three
different vertices there is no common point, and otherwise the equation follows from
`d(w, v) = -d(v, w)` and `d(v, v) = 0`. -/
def cocycle (e : Fin n ≃ V) : Diffs G A →+ Z1 (Con G A) (stars G e) where
  toFun d := ⟨fun i j => EgFunctions.const _ (d.1 (e i) (e j)), fun i j k => by
    refine Subtype.ext (funext fun x => ?_)
    change d.1 (e i) (e j) + d.1 (e j) (e k) = d.1 (e i) (e k)
    by_cases h₁ : e i = e j
    · rw [h₁, Diffs.self d, zero_add]
    by_cases h₂ : e j = e k
    · rw [h₂, Diffs.self d, add_zero]
    by_cases h₃ : e i = e k
    · rw [h₃, Diffs.self d, Diffs.anti d (e k) (e j), add_neg_cancel]
    exact (no_triple h₁ h₃ h₂ x.2.1.1 x.2.1.2 x.2.2).elim⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A section over a nonempty connected set is a constant, so every cocycle is given by
differences. -/
lemma cocycle_bijective (e : Fin n ≃ V) : Function.Bijective (cocycle (G := G) (A := A) e) := by
  constructor
  · intro d d' h
    refine Subtype.ext (funext fun v => funext fun w => ?_)
    by_cases hvw : G.Adj v w
    · obtain ⟨p, hp⟩ := (inter_connected hvw).nonempty
      have := congrArg (fun f : Z1 (Con G A) (stars G e) => f.1 (e.symm v) (e.symm w)) h
      have := congrFun (congrArg Subtype.val this) ⟨p, by
        change p ∈ star G (e _) ⊓ star G (e _)
        rwa [e.apply_symm_apply, e.apply_symm_apply]⟩
      change d.1 (e (e.symm v)) (e (e.symm w)) = d'.1 (e (e.symm v)) (e (e.symm w)) at this
      rwa [e.apply_symm_apply, e.apply_symm_apply] at this
    · rw [d.2.2 v w hvw, d'.2.2 v w hvw]
  · intro f
    have ex (i j) : ∃ a : A, (G.Adj (e i) (e j) → EgFunctions.const _ a = f.1 i j) ∧
        (¬ G.Adj (e i) (e j) → a = 0) := by
      by_cases h : G.Adj (e i) (e j)
      · obtain ⟨a, ha⟩ := (EgFunctions.const_bijective (A := A) (inter_connected h)).2 (f.1 i j)
        exact ⟨a, fun _ => ha, fun h' => (h' h).elim⟩
      · exact ⟨0, fun h' => (h h').elim, fun _ => rfl⟩
    choose a ha h0 using ex
    let d : V → V → A := fun v w => a (e.symm v) (e.symm w)
    have hd : d ∈ Diffs G A := by
      constructor
      · intro v w h
        obtain ⟨v, rfl⟩ := e.surjective v
        obtain ⟨w, rfl⟩ := e.surjective w
        simp only [d, e.symm_apply_apply]
        obtain ⟨p, hp⟩ := (inter_connected h).nonempty
        have s := congrFun (congrArg Subtype.val (Z1.symm f.2 (i := v) (j := w)
          (V := stars G e v ⊓ stars G e w) le_rfl (le_inf inf_le_right inf_le_left))) ⟨p, hp⟩
        rw [← ha v w h, ← ha w v h.symm] at s
        exact s
      · intro v w h
        exact h0 _ _ (by rwa [e.apply_symm_apply, e.apply_symm_apply])
    refine ⟨⟨d, hd⟩, Subtype.ext (funext fun i => funext fun j => Subtype.ext (funext fun x => ?_))⟩
    change a (e.symm (e i)) (e.symm (e j)) = (f.1 i j).1 x
    rw [e.symm_apply_apply, e.symm_apply_apply]
    by_cases hij : e i = e j
    · obtain rfl := e.injective hij
      rw [h0 i i (G.loopless.irrefl _), Z1.self f.2 i]
      rfl
    · rw [← ha i j (adj_of_mem hij x.2.1 x.2.2)]
      rfl

/-- A cochain of degree `0` is a family of constants `h(v)`, and its coboundary is `h(w) - h(v)`. -/
lemma class_zero (e : Fin n ≃ V) (d : Diffs G A) :
    cls _ _ (cocycle e d) = 0 ↔ FromHeights G d.1 := by
  rw [cls_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    choose h hh using fun i => (EgFunctions.const_bijective (A := A) (star_connected (e i))).2 (g i)
    refine ⟨fun v => h (e.symm v), fun v w hvw => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    obtain ⟨p, hp⟩ := (inter_connected hvw).nonempty
    have s := congrFun (congrArg Subtype.val (hg v w)) ⟨p, hp⟩
    rw [← hh v, ← hh w] at s
    simp only [e.symm_apply_apply]
    exact s
  · rintro ⟨h, hh⟩
    refine ⟨fun i => EgFunctions.const _ (h (e i)), fun i j => Subtype.ext (funext fun x => ?_)⟩
    change d.1 (e i) (e j) = h (e j) - h (e i)
    by_cases hij : e i = e j
    · rw [hij, Diffs.self d, sub_self]
    · exact hh _ _ (adj_of_mem hij x.2.1 x.2.2)

/-! ### Step 3: counting with a spanning tree -/

/-- Each class contains exactly one `d` that is `0` on all edges of the spanning tree. -/
lemma representative (e : Fin n ≃ V) {T : SimpleGraph V} (le : T ≤ G) (hT : T.IsTree)
    (c : H (Con G A) (stars G e) 1) :
    ∃! d : Diffs G A, (∀ v w, T.Adj v w → d.1 v w = 0) ∧ cls _ _ (cocycle e d) = c := by
  classical
  obtain ⟨f, rfl⟩ := cls_surjective _ _ c
  obtain ⟨d, rfl⟩ := (cocycle_bijective e).2 f
  -- the restriction to the tree comes from heights, because the tree has no cycles
  obtain ⟨h, hh⟩ := Lessons.Heights.Tree.step1 le hT d.2.1
  let b : Diffs G A := ⟨fun v w => if G.Adj v w then h w - h v else 0, fun v w hvw => by
    simp only [ite_eq_left hvw, ite_eq_left hvw.symm, neg_sub], fun v w hvw => ite_eq_right hvw⟩
  have hb : FromHeights G b.1 := ⟨h, fun v w hvw => ite_eq_left hvw⟩
  refine ⟨d - b, ⟨fun v w hvw => ?_, ?_⟩, ?_⟩
  · change d.1 v w - (if G.Adj v w then h w - h v else 0) = 0
    rw [ite_eq_left (le hvw), hh v w hvw, sub_self]
  · rw [map_sub, map_sub, (class_zero e b).2 hb, sub_zero]
  · -- only one: heights with the difference `0` on the tree are constant
    rintro d' ⟨h0, hc⟩
    have : cls _ _ (cocycle e (d' - (d - b))) = 0 := by
      rw [map_sub, map_sub, hc, map_sub, map_sub, (class_zero e b).2 hb, sub_zero, sub_self]
    obtain ⟨k, hk⟩ := (class_zero e _).1 this
    have const := First.W9Graphs.Connected.constant hT.connected A k fun v w hvw => by
      have := hk v w (le hvw)
      change d'.1 v w - (d.1 v w - if G.Adj v w then h w - h v else 0) = _ at this
      rw [h0 v w hvw, ite_eq_left (le hvw), hh v w hvw, sub_self, sub_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    refine sub_eq_zero.1 (Subtype.ext (funext fun v => funext fun w => ?_))
    by_cases hvw : G.Adj v w
    · rw [hk v w hvw, const v w, sub_self]; rfl
    · exact (d' - (d - b)).2.2 v w hvw

open Lessons.Heights.Tree in
/-- Differences that are `0` on the tree are given by one element of `A` for each other edge. -/
theorem free_choices [Finite V] (e : Fin n ≃ V) {T : SimpleGraph V} (le : T ≤ G) (hT : T.IsTree)
    {r : ℕ} {x y : Fin r → V} (num : Numbered G T x y) :
    Nonempty (H (Con G A) (stars G e) 1 ≃+ (Fin r → A)) := by
  classical
  have away (c : Fin r → A) (u v : V) (h : ¬ G.Adj u v) : put x y c u v = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [step, ite_eq_right, ite_eq_right, zero_smul]
    · rintro ⟨rfl, rfl⟩; exact h (num.adj i).symm
    · rintro ⟨rfl, rfl⟩; exact h (num.adj i)
  let D (c : Fin r → A) : Diffs G A := ⟨put x y c, put_isDiff num c, away c⟩
  let ψ : (Fin r → A) →+ H (Con G A) (stars G e) 1 :=
    AddMonoidHom.mk' (fun c => cls _ _ (cocycle e (D c))) fun c c' => by
      rw [← map_add, ← map_add]
      refine congrArg (fun d => cls _ _ (cocycle e d)) (Subtype.ext (funext fun u => funext fun v => ?_))
      change put x y (c + c') u v = put x y c u v + put x y c' u v
      simp only [put, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  refine ⟨(AddEquiv.ofBijective ψ ⟨fun c c' h => ?_, fun a => ?_⟩).symm⟩
  · have := (representative e le hT (ψ c)).unique ⟨put_tree num c, rfl⟩
      (⟨put_tree num c', h.symm⟩ : (∀ v w, T.Adj v w → (D c').1 v w = 0) ∧ _)
    funext i
    rw [← put_self num c i, ← put_self num c' i]
    exact congrArg (fun d : Diffs G A => d.1 (x i) (y i)) this
  · obtain ⟨d, ⟨h0, rfl⟩, -⟩ := representative e le hT a
    refine ⟨fun i => d.1 (x i) (y i), congrArg (fun d => cls _ _ (cocycle e d))
      (Subtype.ext (funext fun u => funext fun v => ?_))⟩
    by_cases h : G.Adj u v
    · exact (value num d.2.1 h0 h).symm
    · exact (away _ u v h).trans (d.2.2 u v h).symm

/-- `top.choices.heights.proof`. The graph has the `n` vertices `V`, numbered by `e`.
(a) The cocycles in `C¹(U, A)` are the differences on `Γ`: the section over `U_v ∩ U_w` is the
constant `d(v, w)`, which is `0` if `v` and `w` are not neighbours; and the coboundaries are the
differences that come from heights. (b) If `Γ` is connected, `Ȟ¹(U, A) ≅ A^r` with
`r = |E| - n + 1`. -/
theorem heights (V : Type) (G : SimpleGraph V) (A : Type) [AddCommGroup A] (n : ℕ)
    (e : Fin n ≃ V) :
    ⨆ i, stars G e i = ⊤ ∧
    (∃ Φ : Diffs G A ≃+ (δ (Con G A) (stars G e) 1).ker,
      (∀ (d : Diffs G A) (i : Fin 2 → Fin n) (x : inter (stars G e) i),
        ((Φ d).1.1 i).1 x = d.1 (e (i 0)) (e (i 1))) ∧
      ∀ d : Diffs G A, (Φ d).1 ∈ B (Con G A) (stars G e) 1 ↔ FromHeights G d.1) ∧
    (G.Connected → ∃ r : ℕ, r + n = Nat.card G.edgeSet + 1 ∧
      Nonempty (H (Con G A) (stars G e) 1 ≃+ (Fin r → A))) := by
  have fin : Finite V := .of_equiv _ e
  refine ⟨stars_cover e, ⟨AddEquiv.ofBijective ((oneCocycle _ _).comp (cocycle e))
    ((oneCocycle_bijective _ _).comp (cocycle_bijective e)), fun d i x => rfl, fun d => ?_⟩,
    fun hG => ?_⟩
  · have h : cls _ _ (cocycle e d) = 0 ↔
        (oneCocycle (Con G A) (stars G e) (cocycle e d)).1 ∈ B (Con G A) (stars G e) 1 :=
      QuotientAddGroup.eq_zero_iff _
    exact h.symm.trans (class_zero e d)
  · obtain ⟨T, le, hT⟩ := hG.exists_isTree_le
    obtain ⟨x, y, num⟩ := Lessons.Heights.Tree.numbering le hT
    refine ⟨_, ?_, free_choices e le hT num⟩
    have := Lessons.Heights.Tree.count le hT num
    have hV : Nat.card V = n := by rw [← Nat.card_congr e, Nat.card_fin]
    exact (congrArg (_ + ·) hV).symm.trans this

end Cocycles

end Arche.Lessons.LocalChoices.Heights
