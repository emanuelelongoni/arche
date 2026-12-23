import Arche.Lessons.Morse.HatLoop
import Arche.Lessons.Morse.SurfaceTrees
import Mathlib.Topology.Covering.AddCircle

/-! A complex of dimension 1 whose space is contractible is a tree, and it collapses to a vertex (the
paragraph "What is true" of top.morse.false-collapsible.witness). -/
noncomputable section
namespace Arche.Lessons.Morse.TreeSpace
open Finset Space Relation unitInterval Matching
open HatLoop (seg segMem segOnly)
open Arche.Lessons.Simplicial.Chains (Complex simplex)
open Arche.Lessons.Simplicial.Collapse
open Arche.Lessons.Simplicial.Components (Vertex edge)

/-- A continuous function on a connected space with integral values is constant. -/
lemma integral {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {ψ : X → ℝ} (c : Continuous ψ)
    (h : ∀ x, ∃ n : ℤ, ψ x = n) (x y : X) : ψ x = ψ y := by
  choose n hn using h
  have cn : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    exact c.congr hn
  rw [hn,hn,cn.isConst_of_preconnectedSpace x y]

lemma sameClass {x y : ℝ} : (x : AddCircle (1 : ℝ)) = y ↔ ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V}

/-- The path in `|K|` along an edge. -/
def path {a b : V} (h : ({a,b} : Finset V) ∈ K.faces) : C(I,space K) where
  toFun s := ⟨seg a b s,segMem h s.prop.1 s.prop.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    by_cases p : a = v <;> by_cases q : b = v <;> simp only [seg,p,q,ite_true,ite_false] <;> fun_prop

/-- If `|K|` is connected, one can go from each vertex to each other one along edges. -/
lemma joined [PreconnectedSpace (space K)] (a b : Vertex K) :
    EqvGen (edge K) a b := by
  classical
  let S : Finset V := univ.filter fun v => ∃ h : ({v} : Finset V) ∈ K.faces, EqvGen (edge K) a ⟨v,h⟩
  have mem (v : Vertex K) : v.val ∈ S ↔ EqvGen (edge K) a v := by
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨v.prop,h⟩⟩
  have vert (v : Vertex K) : seg v.val v.val 0 ∈ space K :=
    segMem (by simpa using v.prop) le_rfl zero_le_one
  have sum (v : Vertex K) : ∑ w ∈ S, seg v.val v.val 0 w = if v.val ∈ S then 1 else 0 := by
    simp [seg]
  have key := integral (X := space K) (ψ := fun x => ∑ v ∈ S, x.val v) (by fun_prop) (fun x => ?_)
    ⟨_,vert a⟩ ⟨_,vert b⟩
  · change ∑ w ∈ S, seg a.val a.val 0 w = ∑ w ∈ S, seg b.val b.val 0 w at key
    rw [sum,sum,ite_eq_left ((mem a).mpr (.refl _))] at key
    by_contra g
    rw [ite_eq_right (fun h => g ((mem b).mp h))] at key
    exact one_ne_zero key
  · -- the support of a point lies in one part
    obtain ⟨_,total,s,hs,c⟩ := x.prop
    have x0 (v : V) (hv : v ∉ s) : x.val v = 0 :=
      ((x.prop.1 v).eq_or_lt.resolve_right fun g => hv ((c v).mpr g)).symm
    by_cases g : ∃ v ∈ s, v ∈ S
    · refine ⟨1,?_⟩
      obtain ⟨v,hv,vS⟩ := g
      have v' := K.down hs (singleton_subset_iff.mpr hv)
      have all : s ⊆ S := by
        intro w hw
        by_cases e : v = w
        · exact e ▸ vS
        · have w' := K.down hs (singleton_subset_iff.mpr hw)
          refine (mem ⟨w,w'⟩).mpr (.trans _ _ _ ((mem ⟨v,v'⟩).mp vS) (.rel _ _ ⟨fun h => e
            (congrArg Subtype.val h),K.down hs ?_⟩))
          exact insert_subset hv (singleton_subset_iff.mpr hw)
      rw [Int.cast_one,← total]
      exact sum_subset (subset_univ _) fun v _ h => x0 v fun g => h (all g)
    · refine ⟨0,?_⟩
      rw [Int.cast_zero]
      exact sum_eq_zero fun v hv => x0 v fun h => g ⟨v,h,hv⟩

/-- The map of `|K|` to the circle `ℝ/ℤ` that runs once around along the edge `{a,b}` and is constant
outside of this edge. -/
lemma round (dim : ∀ s ∈ K.faces, s.card ≤ 2) {a b : V} (ab : a ≠ b) :
    ∃ θ : C(space K,AddCircle (1 : ℝ)), ∀ x, θ x =
      if x.val b ≤ x.val a then ((min (x.val a) (x.val b) : ℝ) : AddCircle (1 : ℝ))
        else ((-min (x.val a) (x.val b) : ℝ) : AddCircle (1 : ℝ)) := by
  have cont : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.continuous_mk' 1
  refine ⟨⟨fun x => _,?_⟩,fun x => rfl⟩
  have ev (v : V) : Continuous fun x : space K => x.val v :=
    (continuous_apply v).comp continuous_subtypeVal
  refine Continuous.if_le (cont.comp ((ev a).min (ev b))) (cont.comp ((ev a).min (ev b)).neg) (ev b)
    (ev a) fun x h => ?_
  obtain ⟨_,total,s,hs,c⟩ := x.prop
  rcases (x.prop.1 a).eq_or_lt with z | z
  · rw [h,← z]; simp
  · have sub : ({a,b} : Finset V) ⊆ s :=
      insert_subset ((c a).mpr z) (singleton_subset_iff.mpr ((c b).mpr (h ▸ z)))
    have e : ({a,b} : Finset V) = s := eq_of_subset_of_card_le sub (by rw [card_pair ab]; exact dim s hs)
    have half : x.val a + x.val b = 1 := by
      rw [← total,← sum_pair ab]
      refine sum_subset (subset_univ _) fun v _ g => ?_
      rw [e] at g
      exact ((x.prop.1 v).eq_or_lt.resolve_right fun p => g ((c v).mpr p)).symm
    have : x.val a = 1/2 := by linarith
    rw [h,min_self,this,sameClass]
    exact ⟨1,by norm_num⟩

/-- If `|K|` is contractible, no edge lies on a closed path: without the edge `{a,b}` one cannot go from
`a` to `b`. -/
lemma bridge [ContractibleSpace (space K)] (dim : ∀ s ∈ K.faces, s.card ≤ 2) {a b : Vertex K}
    (ab : edge K a b) :
    ¬ EqvGen (fun v w => edge K v w ∧ ({v.val,w.val} : Finset V) ≠ {a.val,b.val}) a b := by
  have ne : a.val ≠ b.val := fun h => ab.1 (Subtype.ext h)
  obtain ⟨θ,hθ⟩ := round dim ne
  -- the map to the circle is homotopic to a constant one, so it has a lift to the line
  obtain ⟨x₀,hx⟩ := (contractible_iff_id_nullhomotopic (space K)).mp ‹_›
  obtain ⟨H⟩ := (ContinuousMap.Homotopic.refl θ).comp hx.symm
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (θ x₀)
  have start : ∀ x, H.toContinuousMap (0,x) = ((ContinuousMap.const (space K) r x : ℝ) : AddCircle (1 : ℝ)) :=
    fun x => (H.apply_zero x).trans hr.symm
  let φ : C(space K,ℝ) := (cov.liftHomotopy H.toContinuousMap (.const _ r) start).comp
    ⟨fun x => (1,x),by fun_prop⟩
  have lift (x) : ((φ x : ℝ) : AddCircle (1 : ℝ)) = θ x :=
    (congrFun (cov.liftHomotopy_lifts H.toContinuousMap (.const _ r) start) (1,x)).trans
      (H.apply_one x)
  have same (v w : V) (h h') : φ ⟨seg v w 1,h⟩ = φ ⟨seg w w 0,h'⟩ := by
    congr 2
    funext u
    by_cases p : v = u <;> by_cases q : w = u <;> simp [seg,p,q]
  have same' (v w : V) (h h') : φ ⟨seg v w 0,h⟩ = φ ⟨seg v v 0,h'⟩ := by
    congr 2
    funext u
    by_cases p : v = u <;> by_cases q : w = u <;> simp [seg,p,q]
  have vert (v : Vertex K) : seg v.val v.val 0 ∈ space K :=
    segMem (by simpa using v.prop) le_rfl zero_le_one
  -- along the edge the lift grows by 1
  have grow : φ ⟨_,vert b⟩ = φ ⟨_,vert a⟩ + 1 := by
    have c := integral (X := I) (ψ := fun s => φ (path ab.2 s) - s) (by fun_prop) (fun s => ?_) 0 1
    · have e0 : φ (path ab.2 0) = φ ⟨_,vert a⟩ := same' _ _ _ _
      have e1 : φ (path ab.2 1) = φ ⟨_,vert b⟩ := same _ _ _ _
      simp only [e0,e1,Set.Icc.coe_zero,Set.Icc.coe_one] at c
      linarith
    · rw [← sameClass,lift,hθ]
      have pa : (path ab.2 s).val a.val = 1 - s := by simp [path,seg,ne.symm]
      have pb : (path ab.2 s).val b.val = s := by simp [path,seg,ne]
      rw [pa,pb]
      split
      · next h => rw [min_eq_right h]
      · next h =>
        rw [min_eq_left (not_le.mp h).le,sameClass]
        exact ⟨-1,by push_cast; ring⟩
  -- along each other edge it is constant
  have flat (v w : Vertex K) (h : EqvGen (fun v w => edge K v w ∧ ({v.val,w.val} : Finset V) ≠
      {a.val,b.val}) v w) : φ ⟨_,vert v⟩ = φ ⟨_,vert w⟩ := by
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q
    | rel v w h =>
      have c := integral (X := I) (ψ := fun s => φ (path h.1.2 s)) (by fun_prop) (fun s => ?_) 0 1
      · exact (same' _ _ (path h.1.2 0).prop _).symm.trans (c.trans (same _ _ (path h.1.2 1).prop _))
      · have zero : min ((path h.1.2 s).val a.val) ((path h.1.2 s).val b.val) = 0 := by
          have off : a.val ∉ ({v.val,w.val} : Finset V) ∨ b.val ∉ ({v.val,w.val} : Finset V) := by
            by_contra g
            push Not at g
            refine h.2 (eq_of_subset_of_card_le (insert_subset g.1 (singleton_subset_iff.mpr g.2)) ?_).symm
            rw [card_pair ne]
            exact card_le_two
          have out (u : V) (g : u ∉ ({v.val,w.val} : Finset V)) : (path h.1.2 s).val u = 0 := by
            simp only [mem_insert,mem_singleton,not_or] at g
            simp [path,seg,Ne.symm g.1,Ne.symm g.2]
          have pos := (path h.1.2 s).prop.1
          rcases off with g | g
          · rw [out _ g]; exact min_eq_left (pos _)
          · rw [out _ g]; exact min_eq_right (pos _)
        have : ((φ (path h.1.2 s) : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
          rw [lift,hθ,zero,neg_zero,ite_self]
        obtain ⟨n,hn⟩ := sameClass.mp this
        exact ⟨n,by rw [← hn,sub_zero]⟩
  intro h
  have := flat a b h
  linarith

/-- What is true for dimension 1: a complex of dimension at most 1 with a contractible space is a tree.
The matching of each vertex with the edge in the direction of a chosen vertex has only this critical
simplex, so the complex collapses to this vertex. -/
theorem collapses [ContractibleSpace (space K)] (dim : ∀ s ∈ K.faces, s.card ≤ 2) : Collapsible K := by
  classical
  -- a vertex
  obtain ⟨r⟩ : Nonempty (Vertex K) := by
    obtain ⟨x⟩ : Nonempty (space K) := inferInstance
    obtain ⟨_,total,s,hs,c⟩ := x.prop
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (total ▸ one_ne_zero)
    exact ⟨⟨v,K.down hs (singleton_subset_iff.mpr ((c v).mpr ((x.prop.1 v).lt_of_ne' hv)))⟩⟩
  have sym (x y : Vertex K) (h : edge K x y) : edge K y x := ⟨h.1.symm,by rw [pair_comm]; exact h.2⟩
  obtain ⟨d,p,hp⟩ := SurfaceTrees.tree (edge K) sym r fun x => joined x r
  have cardE {x : Vertex K} (hx : x ≠ r) : ({x.val,(p x).val} : Finset V).card = 2 :=
    card_pair fun h => (hp x hx).1.1 (Subtype.ext h)
  let M : SimplexMatching K := {
    pairs := {q | ∃ x : Vertex K, x ≠ r ∧ q = ({x.val},{x.val,(p x).val})}
    lower := by rintro _ ⟨x,_,rfl⟩; exact ⟨x.prop,singleton_nonempty _⟩
    upper := by rintro _ ⟨x,hx,rfl⟩; exact ⟨(hp x hx).1.2,insert_nonempty _ _⟩
    under := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨singleton_subset_iff.mpr (mem_insert_self _ _),by rw [cardE hx,card_singleton]⟩
    disjoint := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
      have xy : x.val ≠ y.val := fun h => ne (by rw [Subtype.ext h])
      refine ⟨fun h => xy (singleton_injective h),fun h => ?_,fun h => ?_,fun h => ?_⟩
      · have := congrArg card h; rw [cardE hy,card_singleton] at this; omega
      · have := congrArg card h; rw [cardE hx,card_singleton] at this; omega
      · -- the same edge cannot lead closer to `r` in both directions
        have h : ({x.val,(p x).val} : Finset V) = {y.val,(p y).val} := h
        have a : x.val = (p y).val := (mem_insert.mp (h ▸ mem_insert_self x.val _ :
          x.val ∈ ({y.val,(p y).val} : Finset V))).elim (fun g => (xy g).elim) mem_singleton.mp
        have b : y.val = (p x).val := (mem_insert.mp (h ▸ mem_insert_self y.val _ :
          y.val ∈ ({x.val,(p x).val} : Finset V))).elim (fun g => (xy g.symm).elim) mem_singleton.mp
        have a' := (hp y hy).2
        have b' := (hp x hx).2
        rw [← (Subtype.ext a : x = p y)] at a'
        rw [← (Subtype.ext b : y = p x)] at b'
        omega }
  have hM : M.Acyclic := by
    refine Paths.acyclicOf (f := fun s => (univ.filter fun v : Vertex K => v.val ∈ s).sup d) ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne _ sub
    have one (v : Vertex K) : (univ.filter fun w : Vertex K => w.val ∈ ({v.val} : Finset V)) = {v} := by
      ext w; simp [Subtype.ext_iff]
    have e : y = p x := by
      have := sub (mem_singleton_self y.val)
      simp only [mem_insert,mem_singleton] at this
      rcases this with g | g
      · exact (ne (by rw [Subtype.ext g])).elim
      · exact Subtype.ext g
    simp only [one,sup_singleton]
    exact e ▸ (hp x hx).2
  -- all simplices except `r` are matched
  have crit (c : Finset V) (hc : M.Critical c) : c = {r.val} := by
    have two := dim c hc.1.1
    have pos := card_pos.mpr hc.1.2
    by_cases one : c.card = 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp one
      by_contra g
      exact (hc.2 _ ⟨⟨v,hc.1.1⟩,fun h => g (by rw [← h]),rfl⟩).1 rfl
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (by omega : c.card = 2)
      let a' : Vertex K := ⟨a,K.down hc.1.1 (by simp)⟩
      let b' : Vertex K := ⟨b,K.down hc.1.1 (by simp)⟩
      have E : edge K a' b' := ⟨fun h => ab (congrArg Subtype.val h),hc.1.1⟩
      have down (x : Vertex K) : EqvGen (fun v w => edge K v w ∧ ({v.val,w.val} : Finset V) ≠
          {a'.val,b'.val}) x r := by
        induction hn : d x using Nat.strong_induction_on generalizing x with
        | _ n ih =>
          by_cases hx : x = r
          · rw [hx]; exact .refl _
          · subst hn
            exact .trans _ _ _ (.rel _ _ ⟨(hp x hx).1,fun h => (hc.2 _ ⟨x,hx,rfl⟩).2 h.symm⟩)
              (ih _ (hp x hx).2 _ rfl)
      exact (bridge dim E (.trans _ _ _ (down a') (.symm _ _ (down b')))).elim
  refine ⟨r.val,(Building.building K M hM).2 (simplex {r.val}) (fun t ht => K.down r.prop ht)
    (fun c hc => crit c hc ▸ Subset.refl _) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have ne : x.val ≠ r.val := fun h => hx (Subtype.ext h)
  exact iff_of_false (fun g => ne (mem_singleton.mp (g (mem_singleton_self _))))
    fun g => ne (mem_singleton.mp (g (mem_insert_self _ _)))

end Arche.Lessons.Morse.TreeSpace
