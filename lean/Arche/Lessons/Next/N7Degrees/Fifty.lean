import Arche.Lessons.Graphs.Moore

/-!
# Fifty points with seven neighbours each

The graph of Hoffman and Singleton in Robertson's description: five pentagons and five stars.
-/

open SimpleGraph Finset
namespace Arche.Lessons.Next.N7Degrees.Fifty

open Arche.Lessons.Graphs.Moore (ShortFree)

/-- The numbers modulo `5`. -/
abbrev F := ZMod 5

/-- The vertices: `p h j` lies in the pentagon `h`, and `q i j` in the star `i`. -/
inductive Vertex
  | p (h j : F)
  | q (i j : F)
  deriving DecidableEq, Fintype

open Vertex

/-- The edges `p(h,j) p(h,j+1)`, `q(i,j) q(i,j+2)` and `p(h,j) q(i,hi+j)`. -/
inductive Edge : Vertex → Vertex → Prop
  | pentagon (h j : F) : Edge (p h j) (p h (j + 1))
  | star (i j : F) : Edge (q i j) (q i (j + 2))
  | across (h i j : F) : Edge (p h j) (q i (h * i + j))

/-- The graph with these edges. -/
def graph : SimpleGraph Vertex where
  Adj x y := Edge x y ∨ Edge y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by
    have one : ∀ j : F, j ≠ j + 1 := by decide
    have two : ∀ j : F, j ≠ j + 2 := by decide
    have key : ∀ x y, Edge x y → x ≠ y := by
      rintro _ _ (⟨h, j⟩ | ⟨i, j⟩ | ⟨h, i, j⟩) e
      · exact one j (Vertex.p.inj e).2
      · exact two j (Vertex.q.inj e).2
      · cases e
    exact fun x h => h.elim (fun h => key _ _ h rfl) fun h => key _ _ h rfl⟩

/-! ### The neighbours -/

lemma pp {h j h' j' : F} :
    graph.Adj (p h j) (p h' j') ↔ h = h' ∧ (j' = j + 1 ∨ j' = j - 1) := by
  constructor
  · rintro (e | e) <;> cases e <;> simp
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Or.inl (.pentagon h j)
    · have := Edge.pentagon h (j - 1)
      rw [sub_add_cancel] at this
      exact Or.inr this

lemma qq {i j i' j' : F} :
    graph.Adj (q i j) (q i' j') ↔ i = i' ∧ (j' = j + 2 ∨ j' = j - 2) := by
  constructor
  · rintro (e | e) <;> cases e <;> simp
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Or.inl (.star i j)
    · have := Edge.star i (j - 2)
      rw [sub_add_cancel] at this
      exact Or.inr this

lemma pq {h j i k : F} : graph.Adj (p h j) (q i k) ↔ k = h * i + j := by
  constructor
  · rintro (e | e) <;> cases e
    rfl
  · rintro rfl
    exact Or.inl (.across h i j)

lemma qp {h j i k : F} : graph.Adj (q i k) (p h j) ↔ j = k - h * i := by
  rw [adj_comm, pq]
  exact ⟨fun e => by rw [e]; ring, fun e => by rw [e]; ring⟩

/-- The neighbours, written down: two in the own pentagon or star, and one in each star or
pentagon of the other kind. -/
def around : Vertex → Finset Vertex
  | p h j => {p h (j + 1), p h (j - 1)} ∪ univ.image fun i => q i (h * i + j)
  | q i k => {q i (k + 2), q i (k - 2)} ∪ univ.image fun h => p h (k - h * i)

lemma mem_around (x y : Vertex) : y ∈ around x ↔ graph.Adj x y := by
  rcases x with ⟨h, j⟩ | ⟨i, k⟩ <;> rcases y with ⟨h', j'⟩ | ⟨i', k'⟩
  · simp [around, pp, eq_comm, and_or_left]
  · simp [around, pq, eq_comm]
  · simp [around, qp, eq_comm]
  · simp [around, qq, eq_comm, and_or_left]

/-- So all degrees are `2 + 5 = 7`. -/
lemma card_around (x : Vertex) : #(around x) = 7 := by
  have one : ∀ j : F, j + 1 ≠ j - 1 := by decide
  have two : ∀ j : F, j + 2 ≠ j - 2 := by decide
  rcases x with ⟨h, j⟩ | ⟨i, k⟩
  · rw [around, card_union_of_disjoint, card_pair (by simpa using one j),
      card_image_of_injective _ fun a b e => (Vertex.q.inj e).1]
    · rfl
    · simp [Finset.disjoint_left]
  · rw [around, card_union_of_disjoint, card_pair (by simpa using two k),
      card_image_of_injective _ fun a b e => (Vertex.p.inj e).1]
    · rfl
    · simp [Finset.disjoint_left]

/-! ### No short cycles -/

/-- `x` and `y` lie in the same pentagon or in the same star. -/
def Together : Vertex → Vertex → Prop
  | p h _, p h' _ => h = h'
  | q i _, q i' _ => i = i'
  | _, _ => False

/-- `x` and `y` are of the same kind. -/
def Alike : Vertex → Vertex → Prop
  | p _ _, p _ _ => True
  | q _ _, q _ _ => True
  | _, _ => False

/-- Neighbours of the same kind lie in the same pentagon or star. -/
lemma together_of_adj {x y : Vertex} (h : graph.Adj x y) (a : Alike x y) : Together x y := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩
  · exact (pp.mp h).1
  · exact a.elim
  · exact a.elim
  · exact (qq.mp h).1

lemma Together.trans {x y z : Vertex} (h : Together x y) (h' : Together y z) : Together x z := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases z with ⟨_, _⟩ | ⟨_, _⟩ <;>
    simp_all [Together]

/-- A vertex outside a pentagon or star has at most one neighbour in it. -/
lemma one_neighbour {x y z : Vertex} (hy : graph.Adj x y) (hz : graph.Adj x z)
    (out : ¬ Alike x y) (h : Together y z) : y = z := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases z with ⟨_, _⟩ | ⟨_, _⟩ <;>
    first
    | exact h.elim
    | exact (out trivial).elim
    | (obtain rfl := h
       first
       | rw [pq.mp hy, pq.mp hz]
       | rw [qp.mp hy, qp.mp hz])

/-- A cycle of length `3` or `4` does not lie in one pentagon: the steps are `1` or `-1`, and
their sum is not `0`. -/
lemma pentagon_free {h a b c d : F} (ab : graph.Adj (p h a) (p h b))
    (bc : graph.Adj (p h b) (p h c)) :
    ¬ graph.Adj (p h c) (p h a) ∧
      (graph.Adj (p h c) (p h d) → graph.Adj (p h d) (p h a) → a = c ∨ b = d) := by
  simp only [pp, true_and] at *
  revert a b c d
  decide

/-- Nor in one star: the steps are `2` or `-2`. -/
lemma star_free {i a b c d : F} (ab : graph.Adj (q i a) (q i b))
    (bc : graph.Adj (q i b) (q i c)) :
    ¬ graph.Adj (q i c) (q i a) ∧
      (graph.Adj (q i c) (q i d) → graph.Adj (q i d) (q i a) → a = c ∨ b = d) := by
  simp only [qq, true_and] at *
  revert a b c d
  decide

/-- Two of each kind, in turn: `(h - h')(i - i') = 0` is impossible modulo the prime `5`. -/
lemma in_turn {h j h' j' i k i' k' : F} (a : graph.Adj (p h j) (q i k))
    (b : graph.Adj (p h' j') (q i k)) (c : graph.Adj (p h j) (q i' k'))
    (d : graph.Adj (p h' j') (q i' k')) : p h j = p h' j' ∨ q i k = q i' k' := by
  have hp : ¬ p h j = p h' j' → h ≠ h' := by
    rintro ne rfl
    exact ne (one_neighbour a.symm b.symm id rfl)
  have hq : ¬ q i k = q i' k' → i ≠ i' := by
    rintro ne rfl
    exact ne (one_neighbour a c id rfl)
  by_contra! no
  rw [pq] at a b c d
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have zero : (h - h') * (i - i') = 0 := by linear_combination -a + b + c - d
  rcases mul_eq_zero.mp zero with e | e
  · exact hp no.1 (sub_eq_zero.mp e)
  · exact hq no.2 (sub_eq_zero.mp e)

/-- Two of each kind, side by side: `k' - k = ±1`, but neighbours in a star differ by `±2`. -/
lemma side_by_side {h j h' j' i k i' k' : F} (a : graph.Adj (p h j) (p h' j'))
    (b : graph.Adj (p h j) (q i k)) (c : graph.Adj (p h' j') (q i' k')) :
    ¬ graph.Adj (q i k) (q i' k') := by
  intro d
  obtain ⟨rfl, up⟩ := pp.mp a
  obtain ⟨rfl, far⟩ := qq.mp d
  rw [pq] at b c
  have one : k' - k = 1 ∨ k' - k = -1 := by
    rcases up with rfl | rfl
    · left; rw [b, c]; ring
    · right; rw [b, c]; ring
  have two : k' - k = 2 ∨ k' - k = -2 := by
    rcases far with rfl | rfl
    · left; ring
    · right; ring
  generalize k' - k = t at one two
  revert t
  decide

/-- There is no cycle of length `3`. -/
lemma no_triangle {x y z : Vertex} (xy : graph.Adj x y) (yz : graph.Adj y z) :
    ¬ graph.Adj z x := by
  intro zx
  -- One vertex of one kind: its two neighbours lie in the same pentagon or star.
  have lone {x y z : Vertex} (xy : graph.Adj x y) (yz : graph.Adj y z) (zx : graph.Adj z x)
      (out : ¬ Alike x y) (a : Alike y z) : False :=
    yz.ne (one_neighbour xy zx.symm out (together_of_adj yz a))
  rcases x with ⟨h, j⟩ | ⟨i, k⟩ <;> rcases y with ⟨h', j'⟩ | ⟨i', k'⟩ <;>
    rcases z with ⟨h'', j''⟩ | ⟨i'', k''⟩
  · obtain rfl := (pp.mp xy).1
    obtain rfl := (pp.mp yz).1
    exact (pentagon_free (d := 0) xy yz).1 zx
  · exact lone zx xy yz id trivial
  · exact lone yz zx xy id trivial
  · exact lone xy yz zx id trivial
  · exact lone xy yz zx id trivial
  · exact lone yz zx xy id trivial
  · exact lone zx xy yz id trivial
  · obtain rfl := (qq.mp xy).1
    obtain rfl := (qq.mp yz).1
    exact (star_free (d := 0) xy yz).1 zx

/-- There is no cycle of length `4`. -/
lemma no_square {x y z w : Vertex} (xy : graph.Adj x y) (yz : graph.Adj y z)
    (zw : graph.Adj z w) (wx : graph.Adj w x) : x = z ∨ y = w := by
  -- One vertex `x` of one kind.
  have lone {x y z w : Vertex} (xy : graph.Adj x y) (yz : graph.Adj y z)
      (zw : graph.Adj z w) (wx : graph.Adj w x) (out : ¬ Alike x y) (a : Alike y z)
      (b : Alike z w) : y = w :=
    one_neighbour xy wx.symm out ((together_of_adj yz a).trans (together_of_adj zw b))
  rcases x with ⟨h, j⟩ | ⟨i, k⟩ <;> rcases y with ⟨h', j'⟩ | ⟨i', k'⟩ <;>
    rcases z with ⟨h'', j''⟩ | ⟨i'', k''⟩ <;> rcases w with ⟨h₃, j₃⟩ | ⟨i₃, k₃⟩
  · obtain rfl := (pp.mp xy).1
    obtain rfl := (pp.mp yz).1
    obtain rfl := (pp.mp zw).1
    exact ((pentagon_free xy yz).2 zw wx).imp (congrArg _) (congrArg _)
  · exact Or.inl (lone wx xy yz zw id trivial trivial)
  · exact Or.inr (lone zw wx xy yz id trivial trivial).symm
  · exact (side_by_side xy wx.symm yz zw.symm).elim
  · exact Or.inl (lone yz zw wx xy id trivial trivial).symm
  · exact in_turn xy yz.symm wx.symm zw
  · exact (side_by_side wx.symm xy zw.symm yz).elim
  · exact Or.inr (lone xy yz zw wx id trivial trivial)
  · exact Or.inr (lone xy yz zw wx id trivial trivial)
  · exact (side_by_side yz xy.symm zw wx.symm).elim
  · exact (in_turn xy.symm wx yz zw.symm).symm
  · exact Or.inl (lone yz zw wx xy id trivial trivial).symm
  · exact (side_by_side zw yz.symm wx xy.symm).elim
  · exact Or.inr (lone zw wx xy yz id trivial trivial).symm
  · exact Or.inl (lone wx xy yz zw id trivial trivial)
  · obtain rfl := (qq.mp xy).1
    obtain rfl := (qq.mp yz).1
    obtain rfl := (qq.mp zw).1
    exact ((star_free xy yz).2 zw wx).imp (congrArg _) (congrArg _)

/-! ### The conclusion -/

/-- A graph without cycles of length `3` and `4`. -/
def NoShortCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4

lemma noShortCycle : NoShortCycle graph := by
  refine fun v c hc => ⟨fun len => ?_, fun len => ?_⟩
  · match c, hc, len with
    | .cons a (.cons b (.cons c .nil)), _, _ => exact no_triangle a b c
  · match c, hc, len with
    | .cons a (.cons b (.cons c (.cons d .nil))), hc, _ =>
      rcases no_square a b c d with rfl | rfl
      · simp [Walk.cons_isCycle_iff] at hc
      · simp [Walk.cons_isCycle_iff] at hc

/-- In a graph without cycles of length `3` and `4` neighbours have no common neighbour, and two
different vertices have at most one. -/
lemma shortFree {V : Type*} {G : SimpleGraph V} (h : NoShortCycle G) : ShortFree G := by
  constructor
  · intro x y u xy xu yu
    refine (h x (.cons xy (.cons yu (.cons xu.symm .nil))) ?_).1 rfl
    have := xy.ne
    have := yu.ne
    have := xu.ne
    simp [Walk.cons_isCycle_iff]
    grind
  · intro x y u v ne xu yu xv yv
    by_contra uv
    refine (h x (.cons xu (.cons yu.symm (.cons yv (.cons xv.symm .nil)))) ?_).2 rfl
    have := xu.ne
    have := yu.ne
    have := xv.ne
    have := yv.ne
    simp [Walk.cons_isCycle_iff]
    grind

instance : DecidableRel graph.Adj := fun x y => decidable_of_iff _ (mem_around x y)

/-- `comb.degrees.eg-fifty`. The graph has `50` vertices, all degrees are `7`, and there are no
cycles of length `3` and `4`. By `comb.graphs.moore` every finite graph with these degrees and
without such cycles has at least `50` vertices, if it has any. So this is a smallest one. -/
theorem fifty :
    Fintype.card Vertex = 50 ∧ (∀ x, graph.degree x = 7) ∧ NoShortCycle graph ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ x, G.degree x = 7) → NoShortCycle G → 50 ≤ Fintype.card V := by
  refine ⟨by decide +kernel, fun x => ?_, noShortCycle, fun V _ _ G _ reg free => ?_⟩
  · rw [← card_neighborFinset_eq_degree, ← card_around x]
    congr 1
    ext y
    rw [mem_neighborFinset, mem_around]
  · exact (Arche.Lessons.Graphs.Moore.moore G (d := 7) (by norm_num) reg (shortFree free)).1
      inferInstance

end Arche.Lessons.Next.N7Degrees.Fifty
