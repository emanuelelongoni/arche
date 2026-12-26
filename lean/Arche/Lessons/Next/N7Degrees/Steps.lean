import Arche.Lessons.Graphs.Tree
import Arche.Lessons.Counting.Signs

/-!
# Each point chooses a neighbour

A choice sends every vertex `x ≠ r` to one of its neighbours. The choices without a circle are the
spanning trees. With inclusion and exclusion this counts the spanning trees of two graphs.
-/

open SimpleGraph Finset
namespace Arche.Lessons.Next.N7Degrees.Steps

noncomputable section
open scoped Classical

open Arche.Lessons.Graphs

variable {V : Type} (G : SimpleGraph V) (r : V)

/-- A choice gives each vertex `x ≠ r` one of its neighbours. -/
abbrev Choice := (x : {x : V // x ≠ r}) → {y : V // G.Adj x.1 y}

/-- The spanning trees of `G`: the trees on all its vertices whose edges are edges of `G`. -/
abbrev SpanningTree := {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

variable {G r}

/-- A circle of `f`: different vertices `x₁, …, xₘ` with `m ≥ 2`, all different from `r`, with
`f(x₁) = x₂`, and so on up to `f(xₘ) = x₁`. The indices are the numbers modulo `m`. -/
def IsCircle (f : Choice G r) {m : ℕ} (x : ZMod m → {x : V // x ≠ r}) : Prop :=
  2 ≤ m ∧ Function.Injective x ∧ ∀ i, (f (x i)).1 = (x (i + 1)).1

def HasCircle (f : Choice G r) : Prop :=
  ∃ (m : ℕ) (x : ZMod m → {x : V // x ≠ r}), IsCircle f x

/-- The graph with the edges `x f(x)`. -/
def edges (f : Choice G r) : SimpleGraph V :=
  fromEdgeSet (Set.range fun x : {x : V // x ≠ r} => s(x.1, (f x).1))

lemma adj_edges (f : Choice G r) (x : {x : V // x ≠ r}) : (edges f).Adj x.1 (f x).1 :=
  (fromEdgeSet_adj _).mpr ⟨⟨x, rfl⟩, (f x).2.ne⟩

lemma edgeSet_edges (f : Choice G r) :
    (edges f).edgeSet = Set.range fun x : {x : V // x ≠ r} => s(x.1, (f x).1) := by
  rw [edges, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ h
  exact (f x).2.ne (by simpa [Sym2.diagSet] using h)

lemma edges_le (f : Choice G r) : edges f ≤ G := by
  intro x y h
  rw [← mem_edgeSet, edgeSet_edges] at h
  obtain ⟨z, hz⟩ := h
  rw [← mem_edgeSet, ← hz]
  exact (f z).2

/-! ### Step 1. From a choice without a circle to a tree -/

/-- Follow `f`, and stay in `r`. -/
def follow (f : Choice G r) (x : V) : V := if h : x = r then r else (f ⟨x, h⟩).1

lemma follow_of_ne (f : Choice G r) (x : {x : V // x ≠ r}) : follow f x.1 = (f x).1 := by
  simp [follow, x.2]

/-- If a vertex comes twice on a way that never meets `r`, the part between is a circle. -/
lemma circle_of_return (f : Choice G r) {y : V} (per : y ∈ Function.periodicPts (follow f))
    (away : ∀ k, (follow f)^[k] y ≠ r) : HasCircle f := by
  let m := Function.minimalPeriod (follow f) y
  have pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts per
  have : NeZero m := ⟨pos.ne'⟩
  have step (k : ℕ) : (f ⟨_, away k⟩).1 = (follow f)^[k + 1] y := by
    rw [Function.iterate_succ_apply', ← follow_of_ne]
  have two : 2 ≤ m := by
    by_contra lt
    have one : (follow f)^[1] y = y := by
      have := Function.iterate_minimalPeriod (f := follow f) (x := y)
      rwa [show Function.minimalPeriod (follow f) y = 1 by change m = 1; omega] at this
    exact (f ⟨_, away 0⟩).2.ne ((step 0).trans one).symm
  refine ⟨m, fun k => ⟨_, away k.val⟩, two, fun a b e => ?_, fun a => ?_⟩
  · exact ZMod.val_injective m (Function.iterate_injOn_Iio_minimalPeriod
      (ZMod.val_lt a) (ZMod.val_lt b) (congrArg Subtype.val e))
  · rw [step]
    change _ = (follow f)^[(a + 1).val] y
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
    exact (Function.iterate_mod_minimalPeriod_eq (f := follow f) (x := y)).symm

/-- If the way that begins at a vertex never met `r`, a vertex would come twice, and there would be
a circle. So without a circle the way ends in `r`. -/
lemma ends [Finite V] {f : Choice G r} (h : ¬ HasCircle f) (x : V) :
    ∃ k, (follow f)^[k] x = r := by
  by_contra! never
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (follow f)^[k] x
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (by omega)
  refine h (circle_of_return f (y := (follow f)^[i] x) ⟨j - i, by omega, ?_⟩ fun k => ?_)
  · change (follow f)^[j - i] ((follow f)^[i] x) = (follow f)^[i] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact eq.symm
  · rw [← Function.iterate_add_apply]
    exact never _

/-- The way that follows `f` from `x` to `r` is a path in the graph with the edges `x f(x)`. -/
lemma way [Finite V] {f : Choice G r} (h : ¬ HasCircle f) (x : V) :
    ∃ p : (edges f).Walk x r, p.IsPath ∧ ∀ hx : x ≠ r, p.snd = (f ⟨x, hx⟩).1 := by
  let rest (x : V) := Nat.find (ends h x)
  -- All later vertices are nearer to the end, so no vertex comes twice.
  suffices ∀ (k : ℕ) (x : V), rest x = k → ∃ p : (edges f).Walk x r, p.IsPath ∧
      (∀ y ∈ p.support, rest y ≤ rest x) ∧ ∀ hx : x ≠ r, p.snd = (f ⟨x, hx⟩).1 by
    obtain ⟨p, a, _, b⟩ := this _ x rfl
    exact ⟨p, a, b⟩
  intro k
  induction k with
  | zero =>
    intro x hx
    obtain rfl : x = r := (Nat.find_eq_zero (ends h x)).mp hx
    exact ⟨.nil, .nil, by simp, fun h => (h rfl).elim⟩
  | succ k ih =>
    intro x hx
    have ne : x ≠ r := fun e => by
      have : rest x = 0 := (Nat.find_eq_zero (ends h x)).mpr e
      omega
    have next : rest (f ⟨x, ne⟩).1 = k := by
      have spec : (follow f)^[k + 1] x = r := hx ▸ Nat.find_spec (ends h x)
      rw [Function.iterate_succ_apply, follow_of_ne f ⟨x, ne⟩] at spec
      refine (Nat.find_eq_iff _).mpr ⟨spec, fun j hj e => ?_⟩
      refine Nat.find_min (ends h x) (m := j + 1) (by change _ < rest x; omega) ?_
      rw [Function.iterate_succ_apply, follow_of_ne f ⟨x, ne⟩]
      exact e
    obtain ⟨p, path, near, _⟩ := ih _ next
    refine ⟨.cons (adj_edges f ⟨x, ne⟩) p, path.cons fun mem => ?_, fun y hy => ?_, fun _ => Walk.snd_cons _ _⟩
    · have := near x mem
      omega
    · rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact le_rfl
      · have := near y hy
        omega

/-- The edges `x f(x)` are different: otherwise `f(x) = y` and `f(y) = x`, which is a circle. -/
lemma edge_injective {f : Choice G r} (h : ¬ HasCircle f) :
    Function.Injective fun x : {x : V // x ≠ r} => s(x.1, (f x).1) := by
  intro x y e
  by_contra ne
  rcases Sym2.eq_iff.mp e with ⟨a, _⟩ | ⟨a, b⟩
  · exact ne (Subtype.ext a)
  · refine h ⟨2, ![x, y], le_rfl, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne hij).elim | exact (ne hij.symm).elim
    · intro i
      fin_cases i
      · exact b
      · exact a.symm

lemma card_others [Finite V] : Nat.card {x : V // x ≠ r} = Nat.card V - 1 := by
  have := Fintype.ofFinite V
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- Step 1. There are `n - 1` different edges, and every vertex is connected with `r`. By
`comb.graphs.tree` this is a tree. -/
lemma isTree_edges [Finite V] {f : Choice G r} (h : ¬ HasCircle f) : (edges f).IsTree := by
  have := Fintype.ofFinite V
  have : Nonempty V := ⟨r⟩
  refine (Tree.equivalent (edges f)).1.mpr ⟨⟨fun x y => ?_⟩, ?_⟩
  · obtain ⟨p, _⟩ := way h x
    obtain ⟨q, _⟩ := way h y
    exact ⟨p.append q.reverse⟩
  · rw [edgeSet_edges, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (edge_injective h),
      card_others, Nat.card_eq_fintype_card]

/-- Two paths with the same ends in a tree are equal, by `comb.graphs.tree`. -/
lemma path_unique [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {x y : V} {p q : T.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  have := Fintype.ofFinite V
  have : Nonempty V := ⟨x⟩
  exact ((Tree.equivalent T).2.2.mp hT x y).unique hp hq

/-- Step 1. `f(x)` is the first vertex after `x` on the path from `x` to `r`. -/
lemma first_vertex [Finite V] {f : Choice G r} (h : ¬ HasCircle f) (x : {x : V // x ≠ r})
    (p : (edges f).Walk x.1 r) (hp : p.IsPath) : p.snd = (f x).1 := by
  obtain ⟨q, hq, e⟩ := way h x.1
  rw [path_unique (isTree_edges h) hp hq]
  exact e x.2

/-! ### Step 2. From a tree to a choice -/

section Tree
variable [Finite V] (T : SpanningTree G)

/-- The path from `x` to `r` in the tree. -/
def path (x : V) : T.1.Walk x r := (T.2.2.connected.exists_isPath x r).choose

omit [Finite V] in
lemma path_isPath (x : V) : (path (r := r) T x).IsPath :=
  (T.2.2.connected.exists_isPath x r).choose_spec

omit [Finite V] in
lemma adj_snd {x : V} (hx : x ≠ r) (p : T.1.Walk x r) : T.1.Adj x p.snd := by
  cases p with
  | nil => exact (hx rfl).elim
  | cons a _ => simpa using a

/-- `f(x)` is the first vertex after `x` on the path from `x` to `r`. -/
def toChoice : Choice G r := fun x => ⟨(path (r := r) T x.1).snd, T.2.1 (adj_snd T x.2 _)⟩

/-- The path from `f(x)` to `r` is the rest of the path from `x` to `r`. -/
lemma shorter (x : {x : V // x ≠ r}) :
    (path (r := r) T (toChoice T x).1).length + 1 = (path (r := r) T x.1).length := by
  have rest : path T (toChoice (r := r) T x).1 = (path (r := r) T x.1).tail :=
    path_unique T.2.2 (path_isPath T _) (path_isPath T _).tail
  rw [rest]
  exact Walk.length_tail_add_one (Walk.not_nil_of_ne x.2)

/-- Step 2. So there is no circle. -/
lemma toChoice_noCircle : ¬ HasCircle (toChoice (r := r) T) := by
  rintro ⟨m, x, two, _, hx⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => (path (r := r) T (x i).1).length
  have a := shorter T (x i)
  rw [hx i] at a
  have := hi (i + 1)
  omega

/-- Step 2. The edges of the choice belong to the tree, and both trees have `n - 1` edges. -/
lemma edges_toChoice : edges (toChoice (r := r) T) = T.1 := by
  have := Fintype.ofFinite V
  have : Nonempty V := ⟨r⟩
  have sub : (edges (toChoice (r := r) T)).edgeSet ⊆ T.1.edgeSet := by
    rw [edgeSet_edges]
    rintro _ ⟨x, rfl⟩
    exact adj_snd T x.2 _
  have a := ((Tree.equivalent _).1.mp (isTree_edges (toChoice_noCircle (r := r) T))).2
  have b := ((Tree.equivalent _).1.mp T.2.2).2
  exact edgeSet_injective (Set.eq_of_subset_of_ncard_le sub (by rw [a, b]) (Set.toFinite _))

end Tree

/-! ### Step 3 -/

/-- The two steps are inverse to each other. -/
def treeEquiv [Finite V] (G : SimpleGraph V) (r : V) :
    {f : Choice G r // ¬ HasCircle f} ≃ SpanningTree G where
  toFun f := ⟨edges f.1, edges_le f.1, isTree_edges f.2⟩
  invFun T := ⟨toChoice T, toChoice_noCircle T⟩
  left_inv f := Subtype.ext <| funext fun x => Subtype.ext <|
    first_vertex f.2 x _ (path_isPath (r := r) ⟨edges f.1, edges_le f.1, isTree_edges f.2⟩ x.1)
  right_inv T := Subtype.ext (edges_toChoice T)

/-- There are `∏ d(x)` choices in all. -/
lemma card_choices [Fintype V] (G : SimpleGraph V) (r : V) :
    Nat.card (Choice G r) = ∏ x ∈ univ.erase r, G.degree x := by
  rw [Nat.card_pi, Finset.prod_subtype (univ.erase r) (p := fun x => x ≠ r) (by simp)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

/-- `comb.degrees.first-steps.proof`. Let `G` be a finite graph with a vertex `r`.
(a) The choices without a circle correspond to the spanning trees. The tree of `f` has the edges
`x f(x)`, and `f(x)` is the first vertex after `x` on every path (there is one) from `x` to `r`.
(b) There are at most `∏ d(x)` spanning trees, where `x` runs over the vertices `x ≠ r`. -/
theorem firstSteps [Fintype V] (G : SimpleGraph V) (r : V) :
    (∃ e : {f : Choice G r // ¬ HasCircle f} ≃ SpanningTree G, ∀ f,
      (e f).1.edgeSet = Set.range (fun x : {x : V // x ≠ r} => s(x.1, (f.1 x).1)) ∧
      ∀ x : {x : V // x ≠ r}, (∃ p : (e f).1.Walk x.1 r, p.IsPath) ∧
        ∀ p : (e f).1.Walk x.1 r, p.IsPath → p.snd = (f.1 x).1) ∧
    Nat.card (SpanningTree G) ≤ ∏ x ∈ univ.erase r, G.degree x := by
  refine ⟨⟨treeEquiv G r, fun f => ⟨edgeSet_edges f.1, fun x =>
    ⟨(way f.2 x.1).imp fun _ h => h.1, first_vertex f.2 x⟩⟩⟩, ?_⟩
  rw [← Nat.card_congr (treeEquiv G r), ← card_choices]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-! ### Counting the choices without a circle -/

section Count
variable [Fintype V]

/-- The possible circles, as permutations of the vertices `x ≠ r`: the vertices of the circle are
moved in a cycle, each to one of its neighbours, and all others stay. -/
def circles (G : SimpleGraph V) (r : V) : Finset (Equiv.Perm {x : V // x ≠ r}) :=
  univ.filter fun s => s.IsCycle ∧ ∀ x, s x ≠ x → G.Adj x.1 (s x).1

/-- The choice `f` contains the circle `s`. -/
def Contains (f : Choice G r) (s : Equiv.Perm {x : V // x ≠ r}) : Prop :=
  ∀ x, s x ≠ x → (f x).1 = (s x).1

lemma hasCircle_iff (f : Choice G r) : HasCircle f ↔ ∃ s ∈ circles G r, Contains f s := by
  constructor
  · rintro ⟨m, x, two, inj, hx⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' two
    change Fin (n + 2) → _ at x
    let e := Equiv.ofInjective x inj
    let s : Equiv.Perm {x : V // x ≠ r} := (finRotate (n + 2)).extendDomain e
    have on (i : Fin (n + 2)) : s (x i) = x (i + 1) := by
      have := (finRotate (n + 2)).extendDomain_apply_image e i
      rwa [finRotate_apply] at this
    have has : Contains f s := by
      intro y hy
      by_cases h : y ∈ Set.range x
      · obtain ⟨i, rfl⟩ := h
        rw [on]
        exact hx i
      · exact (hy ((finRotate (n + 2)).extendDomain_apply_not_subtype e h)).elim
    refine ⟨s, ?_, has⟩
    rw [circles, mem_filter]
    exact ⟨mem_univ _, isCycle_finRotate.extendDomain e, fun y hy => has y hy ▸ (f y).2⟩
  · rintro ⟨s, hs, has⟩
    obtain ⟨y, hy, _⟩ := ((mem_filter.mp hs).2).1
    have on (k : ℕ) : (follow f)^[k] y.1 = ((s ^ k) y).1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, follow_of_ne, has _ ?_, pow_succ']
        · rfl
        · intro e
          rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply] at e
          exact hy ((s ^ k).injective e)
    refine circle_of_return f (y := y.1) ⟨orderOf s, orderOf_pos s, ?_⟩ fun k => ?_
    · change (follow f)^[orderOf s] y.1 = y.1
      rw [on, pow_orderOf_eq_one]
      rfl
    · rw [on]
      exact ((s ^ k) y).2

/-- The circles in `C` have no common points. -/
def Apart (C : Finset (Equiv.Perm {x : V // x ≠ r})) : Prop :=
  ∀ s ∈ C, ∀ t ∈ C, s ≠ t → Disjoint s.supportFinset t.supportFinset

/-- Two different circles of one choice have no common point. -/
lemma apart_of_contains (f : Choice G r) {C : Finset (Equiv.Perm {x : V // x ≠ r})}
    (hC : C ⊆ circles G r) (h : ∀ s ∈ C, Contains f s) : Apart C := by
  intro s hs t ht ne
  rw [Finset.disjoint_left]
  intro x hx hx'
  have agree (y) (hy : y ∈ s.supportFinset ∩ t.supportFinset) : s y = t y := by
    rw [mem_inter, Equiv.Perm.mem_supportFinset_iff, Equiv.Perm.mem_supportFinset_iff] at hy
    exact Subtype.ext ((h s hs y hy.1).symm.trans (h t ht y hy.2))
  exact ne ((mem_filter.mp (hC hs)).2.1.eq_on_supportFinset_inter_nonempty_congr
    (mem_filter.mp (hC ht)).2.1 agree (agree x (mem_inter.mpr ⟨hx, hx'⟩)) hx)

/-- If all degrees are `d`, there are `d^(n-1-m)` choices that contain all circles in `C`, where
`m` is the number of points on these circles. -/
lemma card_contains {d : ℕ} (reg : ∀ x, G.degree x = d)
    {C : Finset (Equiv.Perm {x : V // x ≠ r})} (hC : C ⊆ circles G r) (apart : Apart C) :
    #{f : Choice G r | ∀ s ∈ C, Contains f s} =
      d ^ (Fintype.card V - 1 - ∑ s ∈ C, #s.supportFinset) := by
  let S (x : {x : V // x ≠ r}) : Finset {y : V // G.Adj x.1 y} :=
    {y | ∀ s ∈ C, s x ≠ x → y.1 = (s x).1}
  let U := C.biUnion fun s => s.supportFinset
  have split : ({f : Choice G r | ∀ s ∈ C, Contains f s} : Finset _) = Fintype.piFinset S := by
    ext f
    rw [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h x => mem_filter.mpr ⟨mem_univ _, fun s hs => h.2 s hs x⟩,
      fun h => ⟨mem_univ _, fun s hs x => (mem_filter.mp (h x)).2 s hs⟩⟩
  have size (x) : #(S x) = if x ∈ U then 1 else d := by
    split_ifs with hx
    · obtain ⟨s, hs, hx⟩ := mem_biUnion.mp hx
      rw [Equiv.Perm.mem_supportFinset_iff] at hx
      rw [card_eq_one]
      refine ⟨⟨(s x).1, (mem_filter.mp (hC hs)).2.2 x hx⟩, ?_⟩
      ext y
      simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => Subtype.ext (h s hs hx), ?_⟩
      rintro rfl t ht hx'
      by_cases e : s = t
      · subst e
        rfl
      · exact (Finset.disjoint_left.mp (apart s hs t ht e) (Equiv.Perm.mem_supportFinset_iff.mpr hx)
          (Equiv.Perm.mem_supportFinset_iff.mpr hx')).elim
    · have all : S x = univ := by
        refine filter_true_of_mem fun y _ s hs hx' => (hx ?_).elim
        exact mem_biUnion.mpr ⟨s, hs, Equiv.Perm.mem_supportFinset_iff.mpr hx'⟩
      rw [all, card_univ, Fintype.card_subtype, ← reg x.1, ← card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp
  have points : #U = ∑ s ∈ C, #s.supportFinset := card_biUnion fun s hs t ht => apart s hs t ht
  rw [split, Fintype.card_piFinset]
  simp_rw [size]
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← points]
  congr 1
  have : ({x | x ∉ U} : Finset {x : V // x ≠ r}) = Uᶜ := by ext; simp
  rw [this, card_compl, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Inclusion and exclusion. If all degrees are `d`, the number of spanning trees is the sum of
`(-1)^|C| d^(n-1-m)` over all sets `C` of circles without common points. -/
lemma count {d : ℕ} (reg : ∀ x, G.degree x = d) (r : V) :
    (Nat.card (SpanningTree G) : ℤ) = ∑ C ∈ (circles G r).powerset with Apart C,
      (-1) ^ #C * (d : ℤ) ^ (Fintype.card V - 1 - ∑ s ∈ C, #s.supportFinset) := by
  let A (s : Equiv.Perm {x : V // x ≠ r}) : Finset (Choice G r) := {f | Contains f s}
  have ie := Counting.Signs.product (s := (univ : Finset (Choice G r))) (u := circles G r) (A := A)
  unfold Counting.Signs.formula at ie
  have left : Nat.card (SpanningTree G) =
      #(univ.filter (Counting.Signs.avoids (circles G r) A)) := by
    rw [← Nat.card_congr (treeEquiv G r), Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext f
    simp [hasCircle_iff, Counting.Signs.avoids, A]
  rw [left, ie, sum_filter]
  refine sum_congr rfl fun C hC => ?_
  rw [mem_powerset] at hC
  have inside : univ.filter (Counting.Signs.inside A C) =
      ({f : Choice G r | ∀ s ∈ C, Contains f s} : Finset _) := by
    ext f
    simp [Counting.Signs.inside, A]
  rw [inside]
  split_ifs with apart
  · rw [card_contains reg hC apart]
    push_cast
    rfl
  · have : ({f : Choice G r | ∀ s ∈ C, Contains f s} : Finset _) = ∅ :=
      filter_eq_empty_iff.mpr fun f _ h => apart (apart_of_contains f hC h)
    rw [this]
    simp

/-- With six vertices of degree `3`, at most two circles have no common points, because each has at
least two of the five points. -/
lemma count_six (reg : ∀ x, G.degree x = 3) (six : Fintype.card V = 6) (r : V) :
    (Nat.card (SpanningTree G) : ℤ) = 3 ^ 5 - ∑ s ∈ circles G r, 3 ^ (5 - #s.supportFinset) +
      ∑ C ∈ (circles G r).powersetCard 2 with Apart C,
        3 ^ (5 - ∑ s ∈ C, #s.supportFinset) := by
  rw [count reg r, six, sum_filter, sum_powerset]
  rw [Finset.sum_congr_of_eq_on_inter (s₂ := range 3) (g := fun j =>
    ∑ C ∈ (circles G r).powersetCard j, if Apart C then
      (-1) ^ #C * ((3 : ℕ) : ℤ) ^ (6 - 1 - ∑ s ∈ C, #s.supportFinset) else 0) ?_ ?_ fun _ _ _ => rfl]
  · rw [sum_range_succ, sum_range_succ, sum_range_one, powersetCard_zero, sum_singleton,
      powersetCard_one, sum_map, sum_filter]
    congr 1
    · rw [ite_eq_left (by simp [Apart])]
      have (s : Equiv.Perm {x : V // x ≠ r}) : Apart {s} := by simp [Apart]
      simp [this, sub_eq_add_neg]
    · refine sum_congr rfl fun C hC => ?_
      rw [(mem_powersetCard.mp hC).2]
      simp
  · intro j _ hj
    refine sum_eq_zero fun C hC => ite_eq_right fun apart => ?_
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hC
    have points : #(C.biUnion fun s => s.supportFinset) = ∑ s ∈ C, #s.supportFinset :=
      card_biUnion fun s hs t ht => apart s hs t ht
    have two : ∑ _s ∈ C, 2 ≤ ∑ s ∈ C, #s.supportFinset :=
      sum_le_sum fun s hs => ((mem_filter.mp (sub hs)).2).1.two_le_card_supportFinset
    have five := card_le_univ (C.biUnion fun s => s.supportFinset)
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, six] at five
    rw [sum_const, smul_eq_mul] at two
    rw [mem_range] at hj
    omega
  · intro j _ hj
    rw [powersetCard_eq_empty.mpr (by rw [mem_range] at hj; omega), sum_empty]

end Count
end

/-! ### The two graphs -/

section Networks

/-- The six points: three on the left (`aᵢ`) and three on the right (`bᵢ`). -/
abbrev Point := Fin 3 ⊕ Fin 3

/-- All points on different sides are joined. -/
def K33 : SimpleGraph Point := completeBipartiteGraph (Fin 3) (Fin 3)

instance : DecidableRel K33.Adj := fun x y =>
  inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))

/-- The triangles `a₁a₂a₃` and `b₁b₂b₃` and the edges `aᵢbᵢ`. -/
def prism : SimpleGraph Point where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
  symm := ⟨by rintro (i | i) (j | j) h <;> exact h.symm⟩
  loopless := ⟨by rintro (i | i) h <;> exact h rfl⟩

instance : DecidableRel prism.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))

/-- The point that is left out. -/
abbrev root : Point := .inl 0

abbrev Moves := Equiv.Perm {x : Point // x ≠ root}

instance (s : Moves) : Decidable s.IsCycle :=
  inferInstanceAs (Decidable (∃ x, s x ≠ x ∧ ∀ ⦃y⦄, s y ≠ y → s.SameCycle x y))

/-- The circles, as a set that can be written down. -/
def list (G : SimpleGraph Point) [DecidableRel G.Adj] : Finset Moves :=
  univ.filter fun s => s.IsCycle ∧ ∀ x, s x ≠ x → G.Adj x.1 (s x).1

/-- The pairs of circles without common points, as a set that can be written down. -/
def pairs (G : SimpleGraph Point) [DecidableRel G.Adj] : Finset (Finset Moves) :=
  ((list G).powersetCard 2).filter fun C =>
    ∀ s ∈ C, ∀ t ∈ C, s ≠ t → Disjoint s.supportFinset t.supportFinset

/-- The number of circles with `m` points. -/
noncomputable def circlesWith (G : SimpleGraph Point) (m : ℕ) : ℕ :=
  Nat.card {s : Moves // s ∈ circles G root ∧ #s.supportFinset = m}

/-- The number of pairs of circles without common points that have `m` points together. -/
noncomputable def pairsWith (G : SimpleGraph Point) (m : ℕ) : ℕ :=
  Nat.card {C : Finset Moves // C ⊆ circles G root ∧ #C = 2 ∧ Apart C ∧
    ∑ s ∈ C, #s.supportFinset = m}

variable (G : SimpleGraph Point) [DecidableRel G.Adj]

lemma list_eq : circles G root = list G := by
  ext s
  simp [circles, list]

open scoped Classical in
lemma pairs_eq : ((circles G root).powersetCard 2).filter Apart = pairs G := by
  ext C
  rw [list_eq, pairs, mem_filter, mem_filter]
  refine and_congr_right fun _ => ?_
  unfold Apart
  refine forall₂_congr fun s _ => forall₂_congr fun t _ => imp_congr_right fun _ => ?_
  convert Iff.rfl

lemma circlesWith_eq (m : ℕ) : circlesWith G m = #{s ∈ list G | #s.supportFinset = m} := by
  rw [circlesWith, Nat.subtype_card]
  intro s
  rw [mem_filter, list_eq]

open scoped Classical in
lemma pairsWith_eq (m : ℕ) :
    pairsWith G m = #{C ∈ pairs G | ∑ s ∈ C, #s.supportFinset = m} := by
  rw [pairsWith, Nat.subtype_card]
  intro C
  rw [mem_filter, ← pairs_eq, mem_filter, mem_powersetCard]
  tauto

/-- The sum over all sets of circles without common points, for six points of degree `3`. -/
lemma trees_eq (reg : ∀ x, G.degree x = 3) :
    (Nat.card (SpanningTree G) : ℤ) = 243 - ∑ s ∈ list G, 3 ^ (5 - #s.supportFinset) +
      ∑ C ∈ pairs G, 3 ^ (5 - ∑ s ∈ C, #s.supportFinset) := by
  classical
  have h := count_six (G := G) (fun x => Eq.trans (by congr!) (reg x)) (by simp [Point]) root
  rw [h, ← pairs_eq, ← list_eq]
  norm_num
  congr!

lemma edges_and_degrees (G : SimpleGraph Point) [DecidableRel G.Adj]
    (h : #G.edgeFinset = 9 ∧ ∀ x, G.degree x = 3) :
    Nat.card G.edgeSet = 9 ∧ (∀ x, Nat.card (G.neighborSet x) = 3) ∧
      Nat.card (Choice G root) = 243 := by
  refine ⟨by rw [Nat.card_eq_fintype_card, ← edgeFinset_card, h.1],
    fun x => by rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, h.2], ?_⟩
  rw [card_choices]
  calc _ = ∏ x ∈ univ.erase root, 3 := prod_congr (by congr!) fun x _ =>
        Eq.trans (by congr!) (h.2 x)
    _ = 243 := by simp [Point]

/-- `comb.degrees.eg-two-networks`. Both graphs have six points, nine edges and all degrees `3`,
and there are `3^5 = 243` choices for the five points other than `r`. In both, the number of
spanning trees is the sum of `(-1)^|C| 3^(5-m)` over all sets `C` of circles without common
points, where `m` is the number of points on the circles in `C`. The circles and the pairs of
circles are counted by their number of points. This gives `81` and `75`. -/
theorem twoNetworks :
    (∀ G ∈ ({K33, prism} : Set (SimpleGraph Point)),
      Nat.card G.edgeSet = 9 ∧ (∀ x, Nat.card (G.neighborSet x) = 3) ∧
      Nat.card (Choice G root) = 243 ∧
      (Nat.card (SpanningTree G) : ℤ) =
        ∑ᶠ C ∈ {C : Finset Moves | C ⊆ circles G root ∧ Apart C},
          (-1) ^ #C * 3 ^ (5 - ∑ s ∈ C, #s.supportFinset)) ∧
    ((∀ m, circlesWith K33 m = if m = 2 then 6 else if m = 4 then 2 * 3 else 0) ∧
      (∀ m, pairsWith K33 m = if m = 4 then 6 else 0) ∧
      (Nat.card (SpanningTree K33) : ℤ) = 243 - 6 * 27 + 6 * 3 - 2 * 3 * 3 ∧
      Nat.card (SpanningTree K33) = 81) ∧
    ((∀ m, circlesWith prism m =
        if m = 2 then 6 else if m = 3 then 2 else if m = 4 then 2 else if m = 5 then 2 else 0) ∧
      (∀ m, pairsWith prism m = if m = 4 then 6 else if m = 5 then 2 else 0) ∧
      (Nat.card (SpanningTree prism) : ℤ) =
        243 - 6 * 27 + 6 * 3 - 2 * 9 - 2 * 3 + 2 * 1 - 2 * 1 ∧
      Nat.card (SpanningTree prism) = 75) := by
  have regK : ∀ x, K33.degree x = 3 := by decide +kernel
  have regP : ∀ x, prism.degree x = 3 := by decide +kernel
  have treesK : (Nat.card (SpanningTree K33) : ℤ) = 243 - (6 * 27 + 2 * 3 * 3) + 6 * 3 := by
    rw [trees_eq K33 regK,
      show ∑ s ∈ list K33, (3 : ℤ) ^ (5 - #s.supportFinset) = 6 * 27 + 2 * 3 * 3 by decide +kernel,
      show ∑ C ∈ pairs K33, (3 : ℤ) ^ (5 - ∑ s ∈ C, #s.supportFinset) = 6 * 3 by decide +kernel]
  have treesP : (Nat.card (SpanningTree prism) : ℤ) =
      243 - (6 * 27 + 2 * 9 + 2 * 3 + 2 * 1) + (6 * 3 + 2 * 1) := by
    rw [trees_eq prism regP,
      show ∑ s ∈ list prism, (3 : ℤ) ^ (5 - #s.supportFinset) = 6 * 27 + 2 * 9 + 2 * 3 + 2 * 1 by
        decide +kernel,
      show ∑ C ∈ pairs prism, (3 : ℤ) ^ (5 - ∑ s ∈ C, #s.supportFinset) = 6 * 3 + 2 * 1 by
        decide +kernel]
  have boundC (G : SimpleGraph Point) [DecidableRel G.Adj]
      (h : ∀ s ∈ list G, #s.supportFinset < 6) (m : ℕ) (hm : 6 ≤ m) : circlesWith G m = 0 := by
    rw [circlesWith_eq, card_eq_zero, filter_eq_empty_iff]
    intro s hs e
    have := h s hs
    omega
  have boundP (G : SimpleGraph Point) [DecidableRel G.Adj]
      (h : ∀ C ∈ pairs G, ∑ s ∈ C, #s.supportFinset < 6) (m : ℕ) (hm : 6 ≤ m) :
      pairsWith G m = 0 := by
    rw [pairsWith_eq, card_eq_zero, filter_eq_empty_iff]
    intro s hs e
    have := h s hs
    omega
  refine ⟨?_, ⟨fun m => ?_, fun m => ?_, by linarith, by omega⟩,
    ⟨fun m => ?_, fun m => ?_, by linarith, by omega⟩⟩
  · have all (G : SimpleGraph Point) [DecidableRel G.Adj]
        (h : #G.edgeFinset = 9 ∧ ∀ x, G.degree x = 3) :
        Nat.card G.edgeSet = 9 ∧ (∀ x, Nat.card (G.neighborSet x) = 3) ∧
        Nat.card (Choice G root) = 243 ∧
        (Nat.card (SpanningTree G) : ℤ) =
          ∑ᶠ C ∈ {C : Finset Moves | C ⊆ circles G root ∧ Apart C},
            (-1) ^ #C * 3 ^ (5 - ∑ s ∈ C, #s.supportFinset) := by
      classical
      obtain ⟨a, b, c⟩ := edges_and_degrees G h
      refine ⟨a, b, c, ?_⟩
      rw [count (d := 3) (fun x => Eq.trans (by congr!) (h.2 x)) root, ← finsum_mem_coe_finset]
      refine finsum_mem_congr ?_ fun C _ => ?_
      · ext C
        simp
      · rw [show Fintype.card Point - 1 = 5 by simp [Point]]
        push_cast
        congr!
    rintro G (rfl | rfl)
    · exact all K33 ⟨by decide +kernel, regK⟩
    · exact all prism ⟨by decide +kernel, regP⟩
  · by_cases hm : m < 6
    · rw [circlesWith_eq]
      revert m
      decide +kernel
    · rw [boundC K33 (by decide +kernel) m (by omega)]
      split_ifs <;> omega
  · by_cases hm : m < 6
    · rw [pairsWith_eq]
      revert m
      decide +kernel
    · rw [boundP K33 (by decide +kernel) m (by omega)]
      split_ifs <;> omega
  · by_cases hm : m < 6
    · rw [circlesWith_eq]
      revert m
      decide +kernel
    · rw [boundC prism (by decide +kernel) m (by omega)]
      split_ifs <;> omega
  · by_cases hm : m < 6
    · rw [pairsWith_eq]
      revert m
      decide +kernel
    · rw [boundP prism (by decide +kernel) m (by omega)]
      split_ifs <;> omega

end Networks

end Arche.Lessons.Next.N7Degrees.Steps
