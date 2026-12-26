import Arche.Lessons.Matchings.Dilworth
import Arche.Lessons.Graphs.Bipartite

namespace Arche.Lessons.Next.N7Chains.Dilworth
open Finset
open scoped Classical

/-! ### Removing a longest chain again and again -/

/-- Any two elements of `K` are comparable. -/
abbrev Line {α : Type} (r : α → α → Prop) (K : Finset α) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, r x y ∨ r y x

/-- No two different elements of `T` are comparable. -/
abbrev Free {α : Type} (r : α → α → Prop) (T : Finset α) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, r x y → x = y

/-- `Longest r P K`: the set `K` is a chain in `P` with the largest number of elements. -/
def Longest {α : Type} (r : α → α → Prop) (P K : Finset α) : Prop :=
  K ⊆ P ∧ Line r K ∧ ∀ L ⊆ P, Line r L → L.card ≤ K.card

/-- `Greedy r P n`: one can empty `P` in `n` steps, each of which removes a longest chain of what
is left. -/
inductive Greedy {α : Type} [DecidableEq α] (r : α → α → Prop) : Finset α → ℕ → Prop
  | done : Greedy r ∅ 0
  | step {P K : Finset α} {n : ℕ} : P.Nonempty → Longest r P K → Greedy r (P \ K) n →
      Greedy r P (n + 1)

/-- `C` is a covering of `P` by chains. -/
def Cover {α : Type} [DecidableEq α] (r : α → α → Prop) (P : Finset α) (C : Finset (Finset α)) : Prop :=
  C.biUnion id = P ∧ ∀ K ∈ C, Line r K

/-- The refuted claim: this method always gives the least number of chains. -/
def Claim : Prop :=
  ∀ (α : Type) [PartialOrder α] [DecidableEq α] (P : Finset α) (n : ℕ), Greedy (α := α) (· ≤ ·) P n →
    ∀ C, Cover (α := α) (· ≤ ·) P C → n ≤ C.card

/-- The natural numbers ordered by divisibility. -/
@[reducible] def divOrder : PartialOrder ℕ where
  le a b := a ∣ b
  lt a b := a ∣ b ∧ ¬ b ∣ a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := dvd_refl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ := Nat.dvd_antisymm

abbrev six : Finset ℕ := {2, 3, 4, 8, 12, 36}
abbrev long : Finset ℕ := {2, 4, 12, 36}

-- The only chain with four elements is 2, 4, 12, 36, and there is none with five.
lemma only : ∀ K ∈ six.powerset, (∀ x ∈ K, ∀ y ∈ K, x ∣ y ∨ y ∣ x) →
    K.card ≤ 4 ∧ (K.card = 4 → K = long) := by decide +kernel

lemma long_line : Line (· ∣ ·) long := by unfold Line; decide

lemma longest : Longest (· ∣ ·) six long :=
  ⟨by decide, long_line, fun L i h => (only L (mem_powerset.mpr i) h).1⟩

lemma rest : six \ long = {3, 8} := by decide

-- Neither of 3 and 8 divides the other: a chain in what is left has at most one element.
lemma small : ∀ K ∈ ({3, 8} : Finset ℕ).powerset, (∀ x ∈ K, ∀ y ∈ K, x ∣ y ∨ y ∣ x) →
    K = ∅ ∨ K = {3} ∨ K = {8} := by decide +kernel

lemma single (a : ℕ) {n : ℕ} (g : Greedy (· ∣ ·) {a} n) : n = 1 := by
  generalize e : ({a} : Finset ℕ) = P at g
  cases g with
  | done => simp at e
  | @step _ K m _ l g =>
    subst e
    have full := l.2.2 {a} Subset.rfl (by simp [Line])
    have eq := eq_of_subset_of_card_le l.1 full
    rw [eq, sdiff_self] at g
    generalize e : (⊥ : Finset ℕ) = Q at g
    cases g with
    | done => rfl
    | step ne => subst e; simp at ne

lemma two_more {n : ℕ} (g : Greedy (· ∣ ·) ({3, 8} : Finset ℕ) n) : n = 2 := by
  generalize e : ({3, 8} : Finset ℕ) = P at g
  cases g with
  | done => simp at e
  | @step _ K m _ l g =>
    subst e
    have pos := l.2.2 {3} (by decide) (by simp [Line])
    rcases small K (mem_powerset.mpr l.1) l.2.1 with rfl | rfl | rfl
    · simp at pos
    · rw [show ({3, 8} : Finset ℕ) \ {3} = {8} by decide] at g
      rw [single 8 g]
    · rw [show ({3, 8} : Finset ℕ) \ {8} = {3} by decide] at g
      rw [single 3 g]

-- However the method runs, it takes three chains.
lemma three {n : ℕ} (g : Greedy (· ∣ ·) six n) : n = 3 := by
  generalize e : six = P at g
  cases g with
  | done => exact absurd e (by decide)
  | @step _ K m _ l g =>
    subst e
    have big : 4 ≤ K.card := l.2.2 long (by decide) long_line
    have o := only K (mem_powerset.mpr l.1) l.2.1
    rw [o.2 (le_antisymm o.1 big), rest] at g
    rw [two_more g]

lemma run_single (a : ℕ) : Greedy (· ∣ ·) {a} 1 := by
  refine .step (K := {a}) (by simp) ⟨Subset.rfl, by simp [Line], fun L i _ => card_le_card i⟩ ?_
  rw [sdiff_self]
  exact .done

lemma run : Greedy (· ∣ ·) six 3 := by
  refine .step (by decide) longest ?_
  rw [rest]
  refine .step (K := {3}) (by decide) ⟨by decide, by simp [Line], fun L i h => ?_⟩ ?_
  · rcases small L (mem_powerset.mpr i) h with rfl | rfl | rfl <;> simp
  · rw [show ({3, 8} : Finset ℕ) \ {3} = {8} by decide]
    exact run_single 8

abbrev good : Finset (Finset ℕ) := {{2, 4, 8}, {3, 12, 36}}

lemma good_cover : Cover (· ∣ ·) six good := by
  refine ⟨by decide, ?_⟩
  unfold Line
  decide

-- A set without comparable elements has at most one element in each chain of a covering.
lemma weak {α : Type} [DecidableEq α] {r : α → α → Prop} {P T : Finset α} {C : Finset (Finset α)}
    (c : Cover r P C) (sub : T ⊆ P) (t : Free r T) : T.card ≤ C.card := by
  have pick : ∀ x ∈ T, ∃ K ∈ C, x ∈ K := fun x hx => by
    simpa using (c.1 ▸ sub hx : x ∈ C.biUnion id)
  choose! f fC fx using pick
  refine card_le_card_of_injOn f fC fun x hx y hy e => ?_
  have hy' := fx y hy
  rw [← e] at hy'
  exact (c.2 _ (fC x hx) x (fx x hx) y hy').elim (t x hx y hy) fun l => (t y hy x hx l).symm

/-- Why a chain has to meet every largest antichain: if a chain `K` of a covering misses a set `T`
without comparable elements, the covering has more chains than `T` has elements. -/
lemma missed {α : Type} [DecidableEq α] {r : α → α → Prop} {P T K : Finset α} {C : Finset (Finset α)}
    (c : Cover r P C) (sub : T ⊆ P) (t : Free r T) (k : K ∈ C) (dis : Disjoint K T) :
    T.card < C.card := by
  have c' : Cover r ((C.erase K).biUnion id) (C.erase K) :=
    ⟨rfl, fun L l => c.2 L (mem_of_mem_erase l)⟩
  have sub' : T ⊆ (C.erase K).biUnion id := by
    intro x hx
    obtain ⟨L, l, i⟩ := mem_biUnion.mp (c.1 ▸ sub hx : x ∈ C.biUnion id)
    refine mem_biUnion.mpr ⟨L, mem_erase.mpr ⟨?_, l⟩, i⟩
    rintro rfl
    exact disjoint_left.mp dis i hx
  exact (weak c' sub' t).trans_lt (card_erase_lt_of_mem k)

/-! ### Removing all maximal elements again and again -/

section Peel
variable {α : Type} [PartialOrder α] [Fintype α]

/-- What is left after all maximal elements have been removed `i` times. -/
noncomputable def left : ℕ → Finset α
  | 0 => univ
  | i + 1 => (left i).filter fun x => ¬ Maximal (· ∈ left i) x

/-- The maximal elements that are removed in the step after `i` steps. -/
noncomputable def tops (i : ℕ) : Finset α := (left i).filter fun x => Maximal (· ∈ left i) x

lemma tops_free (i : ℕ) : Free (α := α) (· ≤ ·) (tops i) := fun _ hx _ hy l =>
  (mem_filter.mp hx).2.eq_of_le (mem_filter.mp hy).1 l

-- An element that survives `i` steps is the least element of a chain with `i + 1` elements.
lemma climb (i : ℕ) : ∀ x ∈ left (α := α) i,
    ∃ K : Finset α, K.card = i + 1 ∧ Line (· ≤ ·) K ∧ x ∈ K ∧ ∀ y ∈ K, x ≤ y := by
  induction i with
  | zero => exact fun x _ => ⟨{x}, by simp, by simp [Line], by simp, by simp⟩
  | succ i ih =>
    intro x hx
    obtain ⟨hx, no⟩ := mem_filter.mp hx
    obtain ⟨y, hy, lt⟩ : ∃ y ∈ left i, x < y := by
      by_contra! h
      exact no ⟨hx, fun y hy l => (l.eq_or_lt.elim (fun e => e.ge) fun s => (h y hy s).elim)⟩
    obtain ⟨K, size, line, -, low⟩ := ih y hy
    have above : ∀ z ∈ K, x < z := fun z hz => lt.trans_le (low z hz)
    refine ⟨insert x K, ?_, ?_, mem_insert_self _ _, ?_⟩
    · rw [card_insert_of_notMem fun h => lt_irrefl _ (above x h), size]
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · exact Or.inl le_rfl
      · exact Or.inl (above v hv').le
      · exact Or.inr (above u hu').le
      · exact line u hu' v hv'
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact (above z hz).le

-- Each step takes at most one element from a chain.
lemma loses {K : Finset α} (line : Line (· ≤ ·) K) (i : ℕ) :
    K.card ≤ i + (K ∩ left i).card := by
  induction i with
  | zero => simp [left]
  | succ i ih =>
    have split : K ∩ left i ⊆ (K ∩ tops i) ∪ (K ∩ left (i + 1)) := by
      intro x hx
      obtain ⟨a, b⟩ := mem_inter.mp hx
      by_cases m : Maximal (· ∈ left i) x
      · exact mem_union_left _ (mem_inter.mpr ⟨a, mem_filter.mpr ⟨b, m⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨a, mem_filter.mpr ⟨b, m⟩⟩)
    have one : (K ∩ tops i).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      obtain ⟨a, b⟩ := mem_inter.mp hx
      obtain ⟨c, d⟩ := mem_inter.mp hy
      exact (line x a y c).elim (tops_free i x b y d) fun l => (tops_free i y d x b l).symm
    have := (card_le_card split).trans (card_union_le _ _)
    omega

/-- The set is empty after exactly `k` steps, where `k` is the number of elements of a longest
chain; each step removes an antichain; and fewer than `k` antichains never cover the set. -/
theorem peeling : ∃ k : ℕ,
    (∃ K : Finset α, Line (· ≤ ·) K ∧ K.card = k) ∧
    (∀ K : Finset α, Line (· ≤ ·) K → K.card ≤ k) ∧
    left (α := α) k = ∅ ∧ (∀ i < k, (left (α := α) i).Nonempty) ∧
    (∀ i, Free (α := α) (· ≤ ·) (tops i)) ∧ (range k).biUnion (tops (α := α)) = univ ∧
    ∀ C : Finset (Finset α), C.biUnion id = univ → (∀ T ∈ C, Free (· ≤ ·) T) → k ≤ C.card := by
  have ends : ∃ i, left (α := α) i = ∅ := by
    refine ⟨Fintype.card α, not_nonempty_iff_eq_empty.mp ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨K, size, -⟩ := climb _ x hx
    have := card_le_univ K
    omega
  let k := Nat.find ends
  have zero : left (α := α) k = ∅ := Nat.find_spec ends
  have before : ∀ i < k, (left (α := α) i).Nonempty := fun i h =>
    ne_empty_iff_nonempty.mp (Nat.find_min ends h)
  have chain : ∃ K : Finset α, Line (· ≤ ·) K ∧ K.card = k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact ⟨∅, by simp [Line], by simp [h]⟩
    · obtain ⟨x, hx⟩ := before (k - 1) (by omega)
      obtain ⟨K, size, line, -⟩ := climb _ x hx
      exact ⟨K, line, by omega⟩
  refine ⟨k, chain, fun K line => by simpa [zero] using loses line k, zero, before, tops_free, ?_, ?_⟩
  · have all : ∀ i, (range i).biUnion (tops (α := α)) ∪ left i = univ := by
      intro i
      induction i with
      | zero => simp [left]
      | succ i ih =>
        rw [range_add_one, biUnion_insert, union_comm (tops i), union_assoc,
          show tops i ∪ left (i + 1) = left (α := α) i from filter_union_filter_not_eq _ _, ih]
    simpa [zero] using all k
  · intro C cov free
    obtain ⟨K, line, size⟩ := chain
    have pick : ∀ x ∈ K, ∃ T ∈ C, x ∈ T := fun x _ => by
      simpa using (cov ▸ mem_univ x : x ∈ C.biUnion id)
    choose! f fC fx using pick
    rw [← size]
    refine card_le_card_of_injOn f fC fun x hx y hy e => ?_
    have hy' := fx y hy
    rw [← e] at hy'
    exact (line x hx y hy).elim (free _ (fC x hx) x (fx x hx) y hy')
      fun l => (free _ (fC x hx) y hy' x (fx x hx) l).symm

end Peel

/-- comb.chains.false-longest-first.witness -/
theorem falseLongestFirst :
    -- the claim is false
    ¬ Claim ∧
    -- the only longest chain, and what it leaves
    (∀ K ⊆ six, Line (· ∣ ·) K → K.card ≤ 4 ∧ (K.card = 4 → K = long)) ∧
    Line (· ∣ ·) long ∧ six \ long = {3, 8} ∧ ¬ 3 ∣ 8 ∧ ¬ 8 ∣ 3 ∧
    -- the method needs three chains, although two are enough and one is not
    (∀ n, Greedy (· ∣ ·) six n ↔ n = 3) ∧
    Cover (· ∣ ·) six good ∧ good.card = 2 ∧ (∀ C, Cover (· ∣ ·) six C → 2 ≤ C.card) ∧
    -- the longest chain meets both good chains, but not the largest antichain 3, 8
    (∀ K ∈ good, (long ∩ K).Nonempty) ∧
    (∀ T ⊆ six, Free (· ∣ ·) T → T.card ≤ 2) ∧ Free (· ∣ ·) ({3, 8} : Finset ℕ) ∧
    Disjoint long {3, 8} ∧
    -- in general every chain of a smallest covering meets every largest antichain
    (∀ (α : Type) [PartialOrder α] (P T : Finset α) (C : Finset (Finset α)),
      Cover (· ≤ ·) P C → (∀ D, Cover (· ≤ ·) P D → C.card ≤ D.card) →
      T ⊆ P → Free (· ≤ ·) T → (∀ U ⊆ P, Free (· ≤ ·) U → U.card ≤ T.card) →
      ∀ K ∈ C, (K ∩ T).Nonempty) ∧
    -- what is true: with antichains the method works
    (∀ (α : Type) [PartialOrder α] [Fintype α], ∃ k : ℕ,
      (∃ K : Finset α, Line (· ≤ ·) K ∧ K.card = k) ∧
      (∀ K : Finset α, Line (· ≤ ·) K → K.card ≤ k) ∧
      left (α := α) k = ∅ ∧ (∀ i < k, (left (α := α) i).Nonempty) ∧
      (∀ i, Free (α := α) (· ≤ ·) (tops i)) ∧ (range k).biUnion (tops (α := α)) = univ ∧
      ∀ C : Finset (Finset α), C.biUnion id = univ → (∀ T ∈ C, Free (· ≤ ·) T) → k ≤ C.card) := by
  have one : ∀ C, Cover (· ∣ ·) six C → 2 ≤ C.card := fun C c =>
    weak (T := {8, 12}) c (by decide) (by unfold Free; decide)
  refine ⟨fun claim => ?_, fun K h => only K (mem_powerset.mpr h), long_line, rest, by decide,
    by decide, fun n => ⟨three, fun h => h ▸ run⟩, good_cover, by decide, one, by decide, ?_,
    by unfold Free; decide, by decide, ?_, fun α _ _ => peeling⟩
  · have := @claim ℕ divOrder _ six 3 run good good_cover
    exact absurd this (by decide)
  · exact fun T h t => (weak good_cover h t).trans (by decide)
  · intro α _ P T C c least sub t largest K k
    by_contra h
    have lt := missed c sub t k
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
    obtain ⟨D, U, u, size, d, -, -⟩ := Matchings.Dilworth.byInduction P
    have := least D d
    have := largest U u.1 u.2
    omega

/-! ### The graph of incomparable elements -/

/-- Two elements are joined if they are not comparable. -/
def graph (α : Type) [PartialOrder α] : SimpleGraph α where
  Adj x y := ¬ x ≤ y ∧ ¬ y ≤ x
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.1 le_rfl⟩

section Graph
variable {α : Type} [PartialOrder α] [Fintype α]

-- The elements of one colour form a chain.
lemma chains_of_colours {c : ℕ} (h : (graph α).Colorable c) :
    ∃ C : Finset (Finset α), Cover (· ≤ ·) univ C ∧ C.card ≤ c := by
  obtain ⟨f⟩ := h
  refine ⟨univ.image fun i : Fin c => univ.filter fun x => f x = i, ⟨?_, ?_⟩, ?_⟩
  · ext x
    simp
  · intro K k x hx y hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp k
    by_contra! no
    exact f.valid (v := x) (w := y) no ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · exact card_image_le.trans (by simp)

-- Each element gets one chain that contains it as its colour.
lemma colours_of_chains {C : Finset (Finset α)} (h : Cover (· ≤ ·) (univ : Finset α) C) :
    (graph α).Colorable C.card := by
  have pick : ∀ x : α, ∃ K ∈ C, x ∈ K := fun x => by
    simpa using (h.1 ▸ mem_univ x : x ∈ C.biUnion id)
  choose f fC fx using pick
  let col : (graph α).Coloring C := SimpleGraph.Coloring.mk (fun x => ⟨f x, fC x⟩) (by
    intro x y adj e
    have e : f x = f y := congrArg Subtype.val e
    exact (h.2 _ (fC x) x (fx x) y (e ▸ fx y)).elim adj.1 adj.2)
  simpa using col.colorable

omit [Fintype α] in
-- The sets of vertices that are pairwise joined are the antichains.
lemma clique_iff (T : Finset α) : (graph α).IsClique ↑T ↔ Free (· ≤ ·) T := by
  constructor
  · intro h x hx y hy l
    by_contra ne
    exact (h hx hy ne).1 l
  · exact fun h x hx y hy ne => ⟨fun l => ne (h x hx y hy l), fun l => ne (h y hy x hx l).symm⟩

lemma perfect : ∃ k : ℕ, IsLeast {c | (graph α).Colorable c} k ∧
    IsGreatest {c | ∃ T : Finset α, (graph α).IsNClique c T} k := by
  obtain ⟨C, T, t, size, cov, most, least⟩ := Matchings.Dilworth.byInduction (univ : Finset α)
  refine ⟨C.card, ⟨colours_of_chains cov, fun c h => ?_⟩, ⟨T, (clique_iff T).mpr t.2, size.symm⟩, ?_⟩
  · obtain ⟨D, d, le⟩ := chains_of_colours h
    exact (least D d.1 d.2).trans le
  · rintro c ⟨U, u⟩
    rw [← u.card_eq, size]
    exact most U ⟨subset_univ _, (clique_iff U).mp u.isClique⟩

end Graph

-- In a cycle with at least four vertices no three vertices are pairwise joined.
lemma no_triangle {n : ℕ} (x y z : Fin (n + 4)) (a : (SimpleGraph.cycleGraph (n + 4)).Adj x y)
    (b : (SimpleGraph.cycleGraph (n + 4)).Adj y z)
    (c : (SimpleGraph.cycleGraph (n + 4)).Adj x z) : False := by
  rw [SimpleGraph.cycleGraph_adj'] at a b c
  simp only [Fin.sub_def] at a b c
  have := x.isLt
  have := y.isLt
  have := z.isLt
  have red : ∀ u v : ℕ, u < n + 4 → v < n + 4 → (n + 4 - v + u) % (n + 4) = 1 →
      u = v + 1 ∨ (u = 0 ∧ v = n + 3) := by
    intro u v hu hv h
    rcases lt_or_ge (n + 4 - v + u) (n + 4) with l | l
    · rw [Nat.mod_eq_of_lt l] at h
      omega
    · rw [Nat.mod_eq_sub_mod l, Nat.mod_eq_of_lt (by omega)] at h
      omega
  have a := a.imp (red _ _ x.isLt y.isLt) (red _ _ y.isLt x.isLt)
  have b := b.imp (red _ _ y.isLt z.isLt) (red _ _ z.isLt y.isLt)
  have c := c.imp (red _ _ x.isLt z.isLt) (red _ _ z.isLt x.isLt)
  omega

lemma no_odd_cycle {α : Type} [PartialOrder α] {m : ℕ} (hm : 2 ≤ m) :
    IsEmpty (SimpleGraph.cycleGraph (2 * m + 1) ≃g graph α) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  let _ : Fintype α := Fintype.ofEquiv _ e.toEquiv
  obtain ⟨k, least, ⟨T, t⟩, -⟩ := perfect (α := α)
  -- by (a) two colours would be enough
  have two : k ≤ 2 := by
    by_contra! h
    obtain ⟨S, sub, size⟩ := exists_subset_card_eq (h.trans_eq t.card_eq.symm : 3 ≤ T.card)
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp size
    have adj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        (SimpleGraph.cycleGraph (2 * (j + 2) + 1)).Adj (e.symm u) (e.symm v) :=
      fun u hu v hv ne => e.symm.map_adj_iff.mpr (t.isClique hu hv ne)
    have hx := sub (show x ∈ ({x, y, z} : Finset α) by simp)
    have hy := sub (show y ∈ ({x, y, z} : Finset α) by simp)
    have hz := sub (show z ∈ ({x, y, z} : Finset α) by simp)
    exact no_triangle (n := 2 * j + 1) _ _ _ (adj x hx y hy xy) (adj y hy z hz yz)
      (adj x hx z hz xz)
  obtain ⟨f⟩ := least.1.mono two
  -- but the cycle itself has odd length
  have even := Graphs.Bipartite.coloring.mp ⟨fun x => decide (f (e x) = 0), fun x y adj eq => by
    have ne := f.valid (e.map_adj_iff.mpr adj)
    have := decide_eq_decide.mp eq
    omega⟩ _ _ (SimpleGraph.cycleGraph.isCycle_cycle (n := 2 * j + 2))
  rw [SimpleGraph.cycleGraph.length_cycle] at even
  exact absurd even (by rw [Nat.not_even_iff_odd]; exact ⟨j + 2, by ring⟩)

/-- Four elements `a, b, c, d`, numbered `0, 1, 2, 3`, with `a < c` and `b < d` as the only
relations between different elements. -/
@[ext] structure Four where
  val : Fin 4

instance : PartialOrder Four where
  le x y := x.val = y.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 3)
  le_refl _ := Or.inl rfl
  le_trans x y z := by omega
  le_antisymm x y h k := Four.ext (by omega)

lemma four_cycle : Nonempty (SimpleGraph.cycleGraph 4 ≃g graph Four) := by
  refine ⟨⟨⟨Four.mk, Four.val, fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
  intro x y
  change (¬ (x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3)) ∧
    ¬ (y = x ∨ (y = 0 ∧ x = 2) ∨ (y = 1 ∧ x = 3))) ↔ _
  rw [SimpleGraph.cycleGraph_adj]
  revert x y
  decide

/-- comb.chains.incomparable.proof -/
theorem incomparable :
    -- (a)
    (∀ (α : Type) [PartialOrder α] [Fintype α], ∃ k : ℕ,
      IsLeast {c | (graph α).Colorable c} k ∧
      IsGreatest {c | ∃ T : Finset α, (graph α).IsNClique c T} k) ∧
    -- (b)
    (∀ (α : Type) [PartialOrder α] (m : ℕ), 5 ≤ 2 * m + 1 →
      IsEmpty (SimpleGraph.cycleGraph (2 * m + 1) ≃g graph α)) ∧
    -- the remark on the cycle with four vertices
    Nonempty (SimpleGraph.cycleGraph 4 ≃g graph Four) :=
  ⟨fun _ _ _ => perfect, fun _ _ _ h => no_odd_cycle (by omega), four_cycle⟩

end Arche.Lessons.Next.N7Chains.Dilworth
