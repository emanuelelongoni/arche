import Arche.Lessons.First.W9Graphs.BadOrder
import Arche.Lessons.Graphs.Tree

/-!
# Colouring in a good order

The best order of the vertices of a finite graph, a graph where this order wastes colours, and a tree
in which the order by degrees leads the greedy method to many colours.
-/

namespace Arche.Lessons.Next.N7Colours.Order

open Finset SimpleGraph
open scoped Classical

/-! ### The number `c` -/

section best
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- `δ(U)`: the least number of neighbours in `U` that a vertex of `U` has. -/
noncomputable def delta (U : Finset V) : ℕ := sInf ((fun v => #{u ∈ U | G.Adj v u}) '' (U : Set V))

/-- `c`: the largest of the numbers `δ(U)`, where `U` runs through the nonempty sets of vertices. -/
noncomputable def best : ℕ := ({U | U.Nonempty} : Finset (Finset V)).sup (delta G)

omit [Fintype V] in
theorem delta_attained {U : Finset V} (h : U.Nonempty) :
    ∃ v ∈ U, #{u ∈ U | G.Adj v u} = delta G U := by
  obtain ⟨v, hv, e⟩ := Nat.sInf_mem (Set.Nonempty.image (fun v => #{u ∈ U | G.Adj v u}) h)
  exact ⟨v, hv, e⟩

omit [Fintype V] in
theorem delta_le {U : Finset V} {v : V} (h : v ∈ U) : delta G U ≤ #{u ∈ U | G.Adj v u} :=
  Nat.sInf_le ⟨v, h, rfl⟩

theorem delta_le_best {U : Finset V} (h : U.Nonempty) : delta G U ≤ best G :=
  le_sup (f := delta G) (by simpa using h)

theorem best_attained [Nonempty V] : ∃ U : Finset V, U.Nonempty ∧ delta G U = best G := by
  obtain ⟨U, hU, e⟩ := exists_mem_eq_sup ({U | U.Nonempty} : Finset (Finset V))
    ⟨univ, by simp⟩ (delta G)
  exact ⟨U, by simpa using hU, e.symm⟩

/-- Step 1. Put a vertex with `δ(U)` neighbours in `U` last, and go on with the others. The order is
written as a numbering of the vertices. -/
theorem numbering (U : Finset V) : ∃ f : V → ℕ, Set.InjOn f U ∧ (∀ v ∈ U, f v < #U) ∧
    ∀ v ∈ U, #{u ∈ U | G.Adj v u ∧ f u < f v} ≤ best G := by
  induction hn : #U generalizing U with
  | zero => exact ⟨fun _ => 0, by simp [card_eq_zero.mp hn]⟩
  | succ n ih =>
    have ne : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨z, hz, few⟩ := delta_attained G ne
    obtain ⟨f, inj, small, good⟩ := ih (U.erase z) (by rw [card_erase_of_mem hz]; omega)
    have old {v} (h : v ≠ z) : Function.update f z n v = f v := by simp [h]
    have lt {v} (hv : v ∈ U) (h : v ≠ z) : f v < n := small v (mem_erase.mpr ⟨h, hv⟩)
    refine ⟨Function.update f z n, ?_, ?_, ?_⟩
    · intro x hx y hy e
      by_cases h1 : x = z <;> by_cases h2 : y = z
      · rw [h1, h2]
      · subst h1; rw [old h2, Function.update_self] at e; have := lt hy h2; omega
      · subst h2; rw [old h1, Function.update_self] at e; have := lt hx h1; omega
      · rw [old h1, old h2] at e
        exact inj (mem_erase.mpr ⟨h1, hx⟩) (mem_erase.mpr ⟨h2, hy⟩) e
    · intro v hv
      by_cases h : v = z
      · subst h; simp
      · rw [old h]; have := lt hv h; omega
    · intro v hv
      by_cases h : v = z
      · subst h
        refine (card_le_card ?_).trans (few.le.trans (delta_le_best G ne))
        intro u; simp only [mem_filter]; tauto
      · refine (card_le_card ?_).trans (good v (mem_erase.mpr ⟨h, hv⟩))
        intro u
        simp only [mem_filter, mem_erase]
        rintro ⟨hu, a, l⟩
        have huz : u ≠ z := by
          rintro rfl
          rw [old h, Function.update_self] at l
          have := lt hv h; omega
        rw [old h, old huz] at l
        exact ⟨⟨huz, hu⟩, a, l⟩

/-- Step 3. Colour the vertices in the order of the numbering. At most `c` of the `c + 1` colours are
forbidden. -/
theorem colour {c : ℕ} (f : V → ℕ) (inj : Function.Injective f)
    (few : ∀ v, #{u | G.Adj v u ∧ f u < f v} ≤ c) (n : ℕ) :
    ∃ k : V → Fin (c + 1), ∀ x y, f x < n → f y < n → G.Adj x y → k x ≠ k y := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hz : ∃ z, f z = n
    · obtain ⟨z, rfl⟩ := hz
      let bad := ({u | G.Adj z u ∧ f u < f z} : Finset V).image k
      obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card
        (show #bad < #(univ : Finset (Fin (c + 1))) by
          simpa using Nat.lt_succ_of_le (card_image_le.trans (few z)))
      have free {x} (a : G.Adj z x) (l : f x < f z) : k x ≠ b := fun e =>
        hb (mem_image.mpr ⟨x, by simp [a, l], e⟩)
      have lt {x} (h : f x < f z + 1) (ne : x ≠ z) : f x < f z :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun e => ne (inj e)
      refine ⟨Function.update k z b, fun x y hx hy a => ?_⟩
      by_cases h1 : x = z <;> by_cases h2 : y = z
      · subst h1; subst h2; exact (G.irrefl a).elim
      · subst h1; simpa [h2] using (free a (lt hy h2)).symm
      · subst h2; simpa [h1] using free a.symm (lt hx h1)
      · simpa [h1, h2] using hk x y (lt hx h1) (lt hy h2) a
    · refine ⟨k, fun x y hx hy a => hk x y ?_ ?_ a⟩
      · exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hx) fun e => hz ⟨x, e⟩
      · exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hy) fun e => hz ⟨y, e⟩

/-- comb.colours.order.proof. The number `best G` is the largest `δ(U)`. (a) In some order each
vertex has at most `best G` neighbours before it, and in every order some vertex has at least
`best G` neighbours before it. (b) `best G + 1` colours are enough. -/
theorem order [Nonempty V] :
    ((∃ o : LinearOrder V, ∀ v, #{u | G.Adj v u ∧ o.lt u v} ≤ best G) ∧
      ∀ o : LinearOrder V, ∃ v, best G ≤ #{u | G.Adj v u ∧ o.lt u v}) ∧
    G.Colorable (best G + 1) := by
  obtain ⟨f, inj, -, few⟩ := numbering G univ
  have inj : Function.Injective f := fun x y e => inj (by simp) (by simp) e
  have few (v : V) : #{u | G.Adj v u ∧ f u < f v} ≤ best G := few v (mem_univ v)
  refine ⟨⟨⟨LinearOrder.lift' f inj, few⟩, fun o => ?_⟩, ?_⟩
  · -- Step 2. The last vertex of a set with `δ(U) = c`
    obtain ⟨U, ne, e⟩ := best_attained G
    obtain ⟨z, hz, last⟩ := (let _ := o; U.exists_maximal ne :
      ∃ z, @Maximal V o.toLE (· ∈ U) z)
    refine ⟨z, e ▸ (delta_le G hz).trans (card_le_card fun u => ?_)⟩
    simp only [mem_filter, mem_univ, true_and]
    rintro ⟨hu, a⟩
    refine ⟨a, ?_⟩
    rcases @lt_trichotomy V o u z with h | h | h
    · exact h
    · exact (G.irrefl (h ▸ a)).elim
    · exact (@not_le_of_gt V o.toPreorder _ _ h (last hu (@le_of_lt V o.toPreorder _ _ h))).elim
  · obtain ⟨k, hk⟩ := colour G f inj few (univ.sup f + 1)
    have lt (x) : f x < univ.sup f + 1 := Nat.lt_succ_of_le (le_sup (mem_univ x))
    exact ⟨Coloring.mk k fun {x y} a => hk x y (lt x) (lt y) a⟩

end best

/-! ### Everybody on the left knows everybody on the right -/

/-- `m` vertices on the left and `m` on the right. -/
abbrev sides (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) := completeBipartiteGraph (Fin m) (Fin m)

theorem sides_degree (m : ℕ) (v : Fin m ⊕ Fin m) : #{u | (sides m).Adj v u} = m := by
  rcases v with v | v
  · have : ({u | (sides m).Adj (Sum.inl v) u} : Finset (Fin m ⊕ Fin m)) =
        univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (u | u) <;> simp
    rw [this, card_map, card_fin]
  · have : ({u | (sides m).Adj (Sum.inr v) u} : Finset (Fin m ⊕ Fin m)) =
        univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext (u | u) <;> simp
    rw [this, card_map, card_fin]

theorem sides_best (m : ℕ) (hm : 2 ≤ m) : best (sides m) = m := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
  apply le_antisymm
  · obtain ⟨U, ⟨v, hv⟩, e⟩ := best_attained (sides m)
    rw [← e]
    refine (delta_le _ hv).trans ((card_le_card ?_).trans (sides_degree m v).le)
    exact filter_subset_filter _ (subset_univ U)
  · obtain ⟨v, -, e⟩ := delta_attained (sides m) univ_nonempty
    rw [sides_degree] at e
    exact e.le.trans (delta_le_best _ univ_nonempty)

theorem sides_two (m : ℕ) (hm : 2 ≤ m) : (sides m).chromaticNumber = 2 := by
  refine chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨?_, ?_⟩
  · have c : (sides m).Coloring Bool := Coloring.mk Sum.isRight fun {x y} h => by
      rcases x with x | x <;> rcases y with y | y <;> simp_all
    simpa using c.colorable
  · rintro ⟨c⟩
    have a : (sides m).Adj (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) := by simp
    exact c.valid a (Subsingleton.elim _ _)

/-- comb.colours.false-order-exact.witness. For `m ≥ 2` two colours are the least number, but
`c + 1 = m + 1 ≥ 3`; so the claim is false. The last part is the place where the argument breaks: in
some order some vertex has `c` neighbours before it which a colouring with two colours paints alike. -/
theorem falseOrderExact :
    (∀ m : ℕ, 2 ≤ m → (sides m).chromaticNumber = 2 ∧ best (sides m) = m ∧
      delta (sides m) univ = m ∧ 3 ≤ best (sides m) + 1 ∧
      ∃ (o : LinearOrder (Fin m ⊕ Fin m)) (v : Fin m ⊕ Fin m) (k : (sides m).Coloring Bool),
        #{u | (sides m).Adj v u ∧ o.lt u v} = best (sides m) ∧
        ∀ u w, (sides m).Adj v u → (sides m).Adj v w → k u = k w) ∧
    ¬ ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.chromaticNumber = (best G + 1 : ℕ) := by
  constructor
  · intro m hm
    have hb := sides_best m hm
    have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
    refine ⟨sides_two m hm, hb, ?_, by omega, ?_⟩
    · obtain ⟨v, -, e⟩ := delta_attained (sides m) univ_nonempty
      rw [← e, sides_degree]
    · let f : Fin m ⊕ Fin m → ℕ := Sum.elim (fun i => i.val) fun i => m + i.val
      have inj : Function.Injective f := by
        rintro (x | x) (y | y) e <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at e
        · rw [Fin.ext e]
        · omega
        · omega
        · rw [Fin.ext (by omega : x.val = y.val)]
      let k : (sides m).Coloring Bool := Coloring.mk Sum.isRight fun {x y} h => by
        rcases x with x | x <;> rcases y with y | y <;> simp_all
      refine ⟨LinearOrder.lift' f inj, .inr ⟨0, by omega⟩, k, ?_, ?_⟩
      · rw [hb]
        refine Eq.trans (congrArg card (filter_congr fun u _ => ?_))
          (sides_degree m (.inr ⟨0, by omega⟩))
        refine and_iff_left_of_imp fun a => ?_
        change f u < f (.inr ⟨0, by omega⟩)
        rcases u with u | u
        · simp [f]
        · simp at a
      · rintro (u | u) (w | w) h1 h2
        · rfl
        all_goals simp at h1 h2
  · intro all
    have : Nonempty (Fin 2 ⊕ Fin 2) := ⟨.inl 0⟩
    have h := all _ (sides 2)
    rw [sides_two 2 le_rfl, sides_best 2 le_rfl] at h
    exact absurd h (by decide)

/-! ### The easy ones first -/

/-- The vertices of the tree `T_{n+1}`: its root, and the vertices of one copy of each `T_{i+1}` with
`i < n`. -/
inductive T : ℕ → Type
  | root (n : ℕ) : T n
  | sub {n : ℕ} (i : Fin n) (x : T i.val) : T n

/-- `Child x y`: the vertex `y` is a child of `x`. The children of the root are the roots of the
copies, and inside a copy nothing changes. -/
inductive Child : {n : ℕ} → T n → T n → Prop
  | top {n : ℕ} (i : Fin n) : Child (.root n) (.sub i (.root i.val))
  | inside {n : ℕ} (i : Fin n) {x y : T i.val} : Child x y → Child (.sub i x) (.sub i y)

/-- The number `i` such that the vertex is the root of a copy of `T_{i+1}`. -/
def idx : {n : ℕ} → T n → ℕ
  | _, .root n => n
  | _, .sub _ x => idx x

/-- The distance from the root, see `dist_root`. -/
def depth : {n : ℕ} → T n → ℕ
  | _, .root _ => 0
  | _, .sub _ x => depth x + 1

theorem Child.depth_eq {n : ℕ} {x y : T n} (h : Child x y) : depth y = depth x + 1 := by
  induction h with
  | top i => rfl
  | inside i _ ih => simp [depth, ih]

theorem Child.idx_lt {n : ℕ} {x y : T n} (h : Child x y) : idx y < idx x := by
  induction h with
  | top i => exact i.isLt
  | inside i _ ih => exact ih

theorem Child.ne_root {n : ℕ} {x y : T n} (h : Child x y) : y ≠ .root n := by
  rintro rfl; cases h

/-- The root of a copy of `T_{i+1}` has a child of each smaller kind. -/
theorem exists_child {n : ℕ} (x : T n) (j : ℕ) (hj : j < idx x) : ∃ y, Child x y ∧ idx y = j := by
  induction x with
  | root n => exact ⟨.sub ⟨j, hj⟩ (.root j), .top _, rfl⟩
  | sub i x ih => obtain ⟨y, h, e⟩ := ih hj; exact ⟨.sub i y, .inside i h, e⟩

/-- The graph `T_{n+1}`. -/
def tree (n : ℕ) : SimpleGraph (T n) where
  Adj x y := Child x y ∨ Child y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> have := h.depth_eq <;> omega⟩

def split (n : ℕ) : T n ≃ Option (Σ i : Fin n, T i.val) where
  toFun | .root _ => none | .sub i x => some ⟨i, x⟩
  invFun | none => .root n | some ⟨i, x⟩ => .sub i x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨i, x⟩ <;> rfl

instance (n : ℕ) : Finite (T n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have (i : Fin n) : Finite (T i.val) := ih i i.isLt
    exact Finite.of_equiv _ (split n).symm

noncomputable instance (n : ℕ) : Fintype (T n) := Fintype.ofFinite _

theorem card_split (n : ℕ) : Fintype.card (T n) = 1 + ∑ i : Fin n, Fintype.card (T i.val) := by
  rw [Fintype.card_congr (split n), Fintype.card_option, Fintype.card_sigma, add_comm]

/-- Step 1, the number of vertices. -/
theorem card_T (n : ℕ) : Fintype.card (T n) = 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [card_split, sum_congr rfl fun (i : Fin n) _ => ih i i.isLt,
      Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]
    have := Nat.geomSum_eq (le_refl 2) n
    have := Nat.one_le_two_pow (n := n)
    simp_all

/-- The edges, written as pairs of a vertex and a child. -/
abbrev E (n : ℕ) := {p : T n × T n // Child p.1 p.2}

theorem card_edges (n : ℕ) : (tree n).edgeSet.ncard = Fintype.card (E n) := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p : E n => (⟨s(p.1.1, p.1.2), Or.inl p.2⟩ : (tree n).edgeSet)) ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ e
    rcases Sym2.eq_iff.mp (congrArg Subtype.val e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2; subst h1; subst h2; rfl
    · simp only at h1 h2 h h'; subst h1; subst h2
      have := h.depth_eq; have := h'.depth_eq; omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases he with h | h
      · exact ⟨⟨(x, y), h⟩, rfl⟩
      · exact ⟨⟨(y, x), h⟩, Subtype.ext Sym2.eq_swap⟩

/-- Each copy brings its own edges and one edge to the root. -/
theorem edges_split (n : ℕ) : Fintype.card (E n) = ∑ i : Fin n, (Fintype.card (E i.val) + 1) := by
  have b : Function.Bijective (fun q : Σ i : Fin n, Option (E i.val) => (match q with
      | ⟨i, none⟩ => ⟨(.root n, .sub i (.root i.val)), .top i⟩
      | ⟨i, some p⟩ => ⟨(.sub i p.1.1, .sub i p.1.2), .inside i p.2⟩ : E n)) := by
    constructor
    · rintro ⟨i, _ | ⟨⟨x, y⟩, h⟩⟩ ⟨j, _ | ⟨⟨x', y'⟩, h'⟩⟩ e <;>
        simp only [Subtype.mk.injEq, Prod.mk.injEq, T.sub.injEq, true_and, reduceCtorEq,
          false_and] at e
      · obtain ⟨rfl, -⟩ := e; rfl
      · obtain ⟨⟨rfl, h1⟩, -, h2⟩ := e
        cases h1; cases h2; rfl
    · rintro ⟨⟨x, y⟩, h⟩
      cases h with
      | top i => exact ⟨⟨i, none⟩, rfl⟩
      | @inside _ i x y h => exact ⟨⟨i, some ⟨(x, y), h⟩⟩, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective _ b), Fintype.card_sigma]
  simp

theorem edges_add_one (n : ℕ) : Fintype.card (E n) + 1 = Fintype.card (T n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [edges_split, card_split, sum_congr rfl fun (i : Fin n) _ => ih i i.isLt, add_comm]

/-- A walk from the root down to `x`, whose length is the depth. -/
theorem walk_down {n : ℕ} (x : T n) : ∃ w : (tree n).Walk (.root n) x, w.length = depth x := by
  induction x with
  | root n => exact ⟨.nil, rfl⟩
  | @sub n i x ih =>
    obtain ⟨w, hw⟩ := ih
    let φ : tree i.val →g tree n := ⟨T.sub i, fun h => h.imp (.inside i) (.inside i)⟩
    exact ⟨.cons (Or.inl (.top i)) (w.map φ), congrArg (· + 1) ((Walk.length_map φ w).trans hw)⟩

theorem tree_connected (n : ℕ) : (tree n).Connected where
  preconnected x y := by
    obtain ⟨v, -⟩ := walk_down x
    obtain ⟨w, -⟩ := walk_down y
    exact ⟨v.reverse.append w⟩
  nonempty := ⟨.root n⟩

theorem dist_root {n : ℕ} (x : T n) : (tree n).dist (.root n) x = depth x := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := walk_down x
    exact hw ▸ dist_le w
  · have far {x y : T n} (w : (tree n).Walk x y) : depth y ≤ depth x + w.length := by
      induction w with
      | nil => simp
      | cons h _ ih =>
        rw [Walk.length_cons]
        rcases h with h | h <;> have := h.depth_eq <;> omega
    obtain ⟨w, hw⟩ := (tree_connected n).exists_walk_length_eq_dist (.root n) x
    simpa [depth, hw] using far w

/-- Step 1. `T_{n+1}` is a tree. -/
theorem tree_isTree (n : ℕ) : (tree n).IsTree := by
  have : Nonempty (T n) := ⟨.root n⟩
  refine (Graphs.Tree.equivalent (tree n)).1.mpr ⟨tree_connected n, ?_⟩
  rw [card_edges, ← edges_add_one]; rfl

/-- The degree of the root of a copy of `T_{i+1}` is `i`, and one more if it has a parent. -/
theorem degree_eq {n : ℕ} (x : T n) :
    (tree n).degree x = idx x + if x = .root n then 0 else 1 := by
  rw [← card_neighborFinset_eq_degree]
  induction x with
  | root n =>
    have : (tree n).neighborFinset (.root n) = univ.image fun i : Fin n => T.sub i (.root i.val) := by
      ext y
      simp only [mem_neighborFinset, mem_image, mem_univ, true_and]
      constructor
      · rintro (h | h)
        · cases h with | top i => exact ⟨i, rfl⟩
        · exact (h.ne_root rfl).elim
      · rintro ⟨i, rfl⟩; exact Or.inl (.top i)
    rw [this, card_image_of_injective _ fun i j e => by cases e; rfl]
    simp [idx]
  | @sub n i x ih =>
    have inj : Function.Injective (T.sub i) := fun x y e => by cases e; rfl
    have nb : (tree n).neighborFinset (.sub i x) =
        (if x = .root i.val then {.root n} else ∅) ∪ ((tree i.val).neighborFinset x).image (T.sub i) := by
      ext y
      simp only [mem_neighborFinset, mem_union, mem_image]
      constructor
      · rintro (h | h)
        · cases h with | inside _ h => exact Or.inr ⟨_, Or.inl h, rfl⟩
        · cases h with
          | top => exact Or.inl (by simp)
          | inside _ h => exact Or.inr ⟨_, Or.inr h, rfl⟩
      · rintro (h | ⟨z, h | h, rfl⟩)
        · split_ifs at h with e
          · rw [mem_singleton.mp h, e]; exact Or.inr (.top i)
          · simp at h
        · exact Or.inl (.inside i h)
        · exact Or.inr (.inside i h)
    rw [nb, card_union_of_disjoint, card_image_of_injective _ inj, ih]
    · by_cases e : x = .root i.val <;> simp [e, idx, add_comm]
    · rw [Finset.disjoint_left]
      intro y h1 h2
      obtain ⟨z, -, rfl⟩ := mem_image.mp h2
      split_ifs at h1 <;> simp at h1

open First.W9Graphs.BadOrder (greedy IsOrder leastFree leastFree_le leastFree_spec
  greedy_of_notMem greedy_concat step_self step_of_ne)

/-- Later turns do not change a colour. -/
theorem greedy_append {V : Type*} (G : SimpleGraph V) (l r : List V) {x : V} (h : x ∉ r) :
    greedy G (l ++ r) x = greedy G l x := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r y ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at h
    rw [← List.append_assoc, greedy_concat, step_of_ne G _ h.2, ih h.1]

/-- `x` may stand before `y`: the degree is smaller, or it is the same and `x` is not nearer to the
root. -/
def Early {n : ℕ} (x y : T n) : Prop := (tree n).degree x < (tree n).degree y ∨
  (tree n).degree x = (tree n).degree y ∧ depth y ≤ depth x

/-- Step 2. A parent never stands before its child. -/
theorem Child.not_early {n : ℕ} {x y : T n} (h : Child x y) : ¬ Early x y := by
  have h1 := degree_eq x
  have h2 := degree_eq y
  rw [ite_eq_right h.ne_root] at h2
  have := h.idx_lt
  have := h.depth_eq
  unfold Early
  omega

theorem exists_order (n : ℕ) : ∃ l : List (T n), IsOrder l ∧ l.Pairwise Early := by
  have : Std.Total (Early (n := n)) := ⟨fun x y => by unfold Early; omega⟩
  have : IsTrans (T n) Early := ⟨fun x y z => by unfold Early; omega⟩
  refine ⟨(univ : Finset (T n)).toList.insertionSort Early, ⟨?_, fun x => ?_⟩,
    List.pairwise_insertionSort _ _⟩
  · exact (List.perm_insertionSort _ _).nodup_iff.mpr (nodup_toList _)
  · simp

/-- Step 3. In such an order the root of each copy of `T_{i+1}` gets the colour `i + 1`. -/
theorem greedy_eq {n : ℕ} {l : List (T n)} (hl : IsOrder l) (sorted : l.Pairwise Early) (x : T n) :
    greedy (tree n) l x = idx x + 1 := by
  induction hi : idx x using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    subst hi
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hl.2 x)
    obtain ⟨-, s2, s3⟩ := List.pairwise_append.mp sorted
    obtain ⟨-, d2, d3⟩ := List.nodup_append.mp hl.1
    have hx : x ∉ l₂ := (List.nodup_cons.mp d2).1
    have now : greedy (tree n) (l₁ ++ x :: l₂) x = leastFree (tree n) (greedy (tree n) l₁) x := by
      rw [← List.singleton_append, ← List.append_assoc, greedy_append _ _ _ hx, greedy_concat,
        step_self]
    -- the children have their colours
    have child {y} (h : Child x y) : greedy (tree n) l₁ y = idx y + 1 := by
      have hy : y ∉ x :: l₂ := by
        intro m
        rcases List.mem_cons.mp m with rfl | m
        · have := h.depth_eq; omega
        · exact h.not_early ((List.pairwise_cons.mp s2).1 y m)
      rw [← greedy_append _ l₁ _ hy]
      exact ih _ h.idx_lt y rfl
    -- the parent has no colour yet
    have parent {y} (h : Child y x) : greedy (tree n) l₁ y = 0 :=
      greedy_of_notMem _ _ fun m => h.not_early (s3 y m x (by simp))
    rw [now]
    apply le_antisymm
    · refine leastFree_le (by omega) ?_
      rintro y (h | h)
      · rw [child h]; have := h.idx_lt; omega
      · rw [parent h]; omega
    · by_contra small
      obtain ⟨pos, free⟩ := leastFree_spec (tree n) (greedy (tree n) l₁) x
      obtain ⟨y, h, e⟩ := exists_child x (leastFree (tree n) (greedy (tree n) l₁) x - 1) (by omega)
      exact free y (Or.inl h) (by rw [child h]; omega)

/-- Step 4. The parity of the distance to the root is a colouring with two colours. -/
theorem parity (n : ℕ) : (tree n).Colorable 2 := by
  have c : (tree n).Coloring Bool :=
    Coloring.mk (fun x => decide ((tree n).dist (.root n) x % 2 = 0)) fun {x y} h => by
      simp only [dist_root, ne_eq, decide_eq_decide]
      rcases h with h | h <;> have := h.depth_eq <;> omega
  simpa using c.colorable

/-- x.comb.colours.easy-first.solution, for `T_k` with `k = n + 1`. (a) It has `2 ^ (k - 1)` vertices
and is a tree. (b) In some order the degrees never decrease and the greedy method gives the root the
colour `k`; in this order children come before their parents, and the root of each copy of `T_i` gets
the colour `i`. (c) It needs two colours for `k ≥ 2` and one for `k = 1`. -/
theorem easyFirst (n : ℕ) :
    (Fintype.card (T n) = 2 ^ n ∧ (tree n).IsTree) ∧
    (∃ l : List (T n), IsOrder l ∧
      l.Pairwise (fun x y => (tree n).degree x ≤ (tree n).degree y) ∧
      l.Pairwise (fun x y => ¬ Child x y) ∧
      greedy (tree n) l (.root n) = n + 1 ∧ ∀ x, greedy (tree n) l x = idx x + 1) ∧
    (1 ≤ n → (tree n).chromaticNumber = 2) ∧ (n = 0 → (tree n).chromaticNumber = 1) := by
  refine ⟨⟨card_T n, tree_isTree n⟩, ?_, fun hn => ?_, ?_⟩
  · obtain ⟨l, hl, sorted⟩ := exists_order n
    refine ⟨l, hl, sorted.imp ?_, sorted.imp fun h c => c.not_early h, greedy_eq hl sorted _,
      greedy_eq hl sorted⟩
    intro x y h; unfold Early at h; omega
  · refine chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨parity n, ?_⟩
    rintro ⟨c⟩
    exact c.valid (Or.inl (.top ⟨0, hn⟩) : (tree n).Adj _ _) (Subsingleton.elim _ _)
  · rintro rfl
    refine chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨?_, ?_⟩
    · refine ⟨Coloring.mk (fun _ => 0) fun {x y} h => ?_⟩
      rcases h with h | h <;> cases h with
        | top i => exact i.elim0
        | inside i => exact i.elim0
    · rintro ⟨c⟩; exact (c (.root 0)).elim0

end Arche.Lessons.Next.N7Colours.Order
