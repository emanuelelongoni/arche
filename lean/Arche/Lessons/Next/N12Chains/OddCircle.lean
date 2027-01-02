import Arche.Lessons.Next.N12Chains.Forgets
import Arche.Lessons.Positive.Knight

/-!
# Which cities make one forget?

The walk on a finite connected graph forgets its start exactly if the graph has a closed walk of odd
length. The king forgets, the knight does not. Without a closed walk of odd length the walk forgets
everything except the side on which it began.
-/

set_option autoImplicit false

open Matrix Finset Filter Topology SimpleGraph
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Positive.Balance (transition)
open Arche.Lessons.Positive.Knight (Axis Square board)
open Arche.Lessons.Next.N12Chains.Forgets
noncomputable section
namespace Arche.Lessons.Next.N12Chains.OddCircle

section graph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph has a closed walk of odd length. -/
def OddClosed (G : SimpleGraph V) : Prop := ∃ (z : V) (w : G.Walk z z), Odd w.length

variable {G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every vertex has a neighbour, since the graph is connected and has an edge. -/
lemma neighbour (conn : G.Connected) (edge : ∃ u v, G.Adj u v) (x : V) : ∃ y, G.Adj x y := by
  obtain ⟨u, v, e⟩ := edge
  obtain ⟨w⟩ := conn.preconnected x u
  cases w with
  | nil => exact ⟨v, e⟩
  | cons a _ => exact ⟨_, a⟩

omit [DecidableEq V] in
lemma edge_pos {x y : V} (a : G.Adj x y) : 0 < transition G x y := by
  have : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).2 ⟨y, a⟩
  simp only [transition, of_apply, a, ite_true]
  positivity

omit [DecidableEq V] in
lemma adj_of_pos {x y : V} (h : 0 < transition G x y) : G.Adj x y := by
  by_contra a
  simp [transition, a] at h

omit [DecidableEq V] in
lemma chain (nb : ∀ x : V, ∃ y, G.Adj x y) : Chain (transition G) := by
  constructor
  · intro x y
    simp only [transition, of_apply]
    split <;> positivity
  · intro x
    have : (G.degree x : ℝ) ≠ 0 := by
      exact_mod_cast ((G.degree_pos_iff_exists_adj x).2 (nb x)).ne'
    simp only [transition, of_apply, ← sum_filter, ← neighborFinset_eq_filter,
      sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp

/-- From `x` to `z` there is a walk of `t` steps exactly if `(P ^ t) x z > 0`. -/
lemma walk_iff (nb : ∀ x : V, ∃ y, G.Adj x y) (t : ℕ) (x z : V) :
    0 < (transition G ^ t) x z ↔ ∃ w : G.Walk x z, w.length = t := by
  have h := chain nb
  induction t generalizing x with
  | zero =>
    by_cases e : x = z
    · subst e
      exact ⟨fun _ => ⟨.nil, rfl⟩, fun _ => by simp⟩
    · simp only [pow_zero, Matrix.one_apply_ne e, lt_irrefl, false_iff]
      rintro ⟨w, hw⟩
      exact e (Walk.eq_of_length_eq_zero hw)
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    constructor
    · intro pos
      obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
        (g := fun y => transition G x y * (transition G ^ t) y z) (by simpa using pos)
      obtain ⟨w, hw⟩ := (ih y).1 (pos_of_mul_pos_right hy (h.1 x y))
      exact ⟨.cons (adj_of_pos (pos_of_mul_pos_left hy ((powers h t).1 y z))) w, by simp [hw]⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | @cons _ y _ a w =>
        exact sum_pos' (fun u _ => mul_nonneg (h.1 x u) ((powers h t).1 u z))
          ⟨y, mem_univ y, mul_pos (edge_pos a) ((ih y).2 ⟨w, by simpa using hw⟩)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A walk can be made longer by any even number, by going to and fro at its end. -/
lemma longer (nb : ∀ x : V, ∃ y, G.Adj x y) {x z : V} (w : G.Walk x z) (k : ℕ) :
    ∃ w' : G.Walk x z, w'.length = w.length + 2 * k := by
  obtain ⟨y, a⟩ := nb z
  induction k with
  | zero => exact ⟨w, rfl⟩
  | succ k ih =>
    obtain ⟨w', h⟩ := ih
    exact ⟨w'.append (.cons a (.cons a.symm .nil)), by
      simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, h]; ring⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Two walks to `z` with lengths of the same parity can be made equally long. -/
lemma same_length (nb : ∀ x : V, ∃ y, G.Adj x y) {x y z : V} (v : G.Walk x z) (w : G.Walk y z)
    (e : v.length % 2 = w.length % 2) :
    ∃ (v' : G.Walk x z) (w' : G.Walk y z), v'.length = w'.length := by
  rcases le_total v.length w.length with l | l
  · obtain ⟨v', h⟩ := longer nb v ((w.length - v.length) / 2)
    exact ⟨v', w, by omega⟩
  · obtain ⟨w', h⟩ := longer nb w ((v.length - w.length) / 2)
    exact ⟨v, w', by omega⟩

/-- Step 1: with an odd closed walk the walkers can meet. -/
lemma meets_of_odd (conn : G.Connected) (nb : ∀ x : V, ∃ y, G.Adj x y) (odd : OddClosed G) :
    Meets (transition G) := by
  intro x y
  obtain ⟨z, c, hc⟩ := odd
  obtain ⟨v⟩ := conn.preconnected x z
  obtain ⟨w⟩ := conn.preconnected y z
  obtain ⟨v', w', e⟩ : ∃ (v' : G.Walk x z) (w' : G.Walk y z), v'.length = w'.length := by
    by_cases e : v.length % 2 = w.length % 2
    · exact same_length nb v w e
    · refine same_length nb (v.append c) w ?_
      rw [Walk.length_append]
      have := Nat.odd_iff.1 hc
      omega
  exact ⟨w'.length, z, (walk_iff nb _ x z).2 ⟨v', e⟩, (walk_iff nb _ y z).2 ⟨w', rfl⟩⟩

/-- Step 2: if walkers from two neighbours can meet, there is an odd closed walk. -/
lemma odd_of_meets (nb : ∀ x : V, ∃ y, G.Adj x y) {x y : V} (a : G.Adj x y)
    (m : ∃ t z, 0 < (transition G ^ t) x z ∧ 0 < (transition G ^ t) y z) : OddClosed G := by
  obtain ⟨t, z, hx, hy⟩ := m
  obtain ⟨v, hv⟩ := (walk_iff nb t x z).1 hx
  obtain ⟨w, hw⟩ := (walk_iff nb t y z).1 hy
  refine ⟨x, (v.append w.reverse).append (.cons a.symm .nil), t, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil, hv, hw]
  ring

/-- Part (a). -/
lemma forgetful_iff (conn : G.Connected) (edge : ∃ u v, G.Adj u v) :
    Forgetful (transition G) ↔ OddClosed G := by
  have nb := neighbour conn edge
  have := conn.nonempty
  rw [(forgets (chain nb)).1]
  refine ⟨fun m => ?_, meets_of_odd conn nb⟩
  obtain ⟨x, y, a⟩ := edge
  exact odd_of_meets nb a (m x y)

/-! ### Step 4 -/

/-- The set `S'` of the vertices to which a walk of even length leads from `x`. -/
abbrev Side (G : SimpleGraph V) (x : V) : Type := {u : V // ∃ w : G.Walk x u, Even w.length}

open Classical in
instance (x : V) : Fintype (Side G x) := inferInstance

/-- `P ^ 2`, restricted to `S'`. -/
def double (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Matrix (Side G x) (Side G x) ℝ :=
  fun u v => (transition G ^ 2) u.1 v.1

/-- An even number of steps does not lead out of `S'`. -/
lemma stays (nb : ∀ x : V, ∃ y, G.Adj x y) (x : V) (m : ℕ) (u : Side G x) (z : V)
    (hz : ¬ ∃ w : G.Walk x z, Even w.length) : (transition G ^ (2 * m)) u.1 z = 0 := by
  refine le_antisymm (not_lt.1 fun pos => hz ?_) ((powers (chain nb) _).1 _ _)
  obtain ⟨w, hw⟩ := (walk_iff nb _ _ _).1 pos
  obtain ⟨v, hv⟩ := u.2
  exact ⟨v.append w, by rw [Walk.length_append, hw]; exact hv.add (even_two_mul m)⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A sum over the vertices is a sum over `S'` if the other terms are zero. -/
lemma sum_side (x : V) (f : V → ℝ) (hf : ∀ z, (¬ ∃ w : G.Walk x z, Even w.length) → f z = 0) :
    ∑ v : Side G x, f v.1 = ∑ z, f z := by
  classical
  have := sum_subtype_of_mem f (s := univ.filter fun z => ∃ w : G.Walk x z, Even w.length)
    (p := fun z => ∃ w : G.Walk x z, Even w.length) (by simp)
  rw [← sum_filter_of_ne (s := univ) (p := fun z => ∃ w : G.Walk x z, Even w.length)
    (fun z _ ne => by by_contra e; exact ne (hf z e)), ← this]
  refine sum_congr ?_ fun _ _ => rfl
  ext ⟨v, hv⟩
  simp only [mem_univ, mem_subtype, mem_filter, true_and, true_iff]
  exact hv

lemma double_chain (nb : ∀ x : V, ∃ y, G.Adj x y) (x : V) : Chain (double G x) :=
  ⟨fun u v => (powers (chain nb) 2).1 _ _, fun u =>
    (sum_side x _ fun z hz => by simpa using stays nb x 1 u z hz).trans
      ((powers (chain nb) 2).2 u.1)⟩

lemma double_pow (nb : ∀ x : V, ∃ y, G.Adj x y) (x : V) (m : ℕ) (u v : Side G x) :
    (double G x ^ m) u v = (transition G ^ (2 * m)) u.1 v.1 := by
  induction m generalizing v with
  | zero => simp [Matrix.one_apply, Subtype.ext_iff]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add,
      Matrix.mul_apply]
    simp only [ih]
    exact sum_side x (fun w => (transition G ^ (2 * m)) u.1 w * (transition G ^ 2) w v.1)
      fun z hz => by rw [stays nb x m u z hz, zero_mul]

/-- Two walkers from `S'` can meet after the same number of double steps. -/
lemma double_meets (nb : ∀ x : V, ∃ y, G.Adj x y) (x : V) : Meets (double G x) := by
  intro u v
  obtain ⟨p, hp⟩ := u.2
  obtain ⟨q, hq⟩ := v.2
  obtain ⟨m, hm⟩ := hp.add hq
  obtain ⟨c, hc⟩ := longer nb (Walk.nil : G.Walk v.1 v.1) m
  refine ⟨m, v, ?_, ?_⟩ <;> rw [double_pow nb, walk_iff nb]
  · exact ⟨p.reverse.append q, by rw [Walk.length_append, Walk.length_reverse, hm]; ring⟩
  · exact ⟨c, by simpa using hc⟩

/-- Step 4: starts on one side are forgotten. This needs no hypothesis on closed walks. -/
lemma one_side (nb : ∀ x : V, ∃ y, G.Adj x y) {x y : V} (w : G.Walk x y) (hw : Even w.length)
    (z : V) : Tendsto (fun t => (transition G ^ t) x z - (transition G ^ t) y z) atTop (𝓝 0) := by
  let u : Side G x := ⟨x, .nil, by simp⟩
  let v : Side G x := ⟨y, w, hw⟩
  have : Nonempty (Side G x) := ⟨u⟩
  have forget := (forgets (double_chain nb x)).1.2 (double_meets nb x)
  -- along the even times
  have even (z : V) : Tendsto (fun m => (transition G ^ (2 * m)) x z -
      (transition G ^ (2 * m)) y z) atTop (𝓝 0) := by
    by_cases hz : ∃ w : G.Walk x z, Even w.length
    · exact (forget u v ⟨z, hz⟩).congr fun m =>
        congrArg₂ (· - ·) (double_pow nb x m u ⟨z, hz⟩) (double_pow nb x m v ⟨z, hz⟩)
    · exact tendsto_const_nhds.congr fun m => by
        rw [stays nb x m u z hz, stays nb x m v z hz, sub_zero]
  -- along the odd times: one more step
  have odd : Tendsto (fun m => (transition G ^ (2 * m + 1)) x z -
      (transition G ^ (2 * m + 1)) y z) atTop (𝓝 0) := by
    have := tendsto_finsetSum univ fun s _ => (even s).mul_const (transition G s z)
    simp only [zero_mul, sum_const_zero] at this
    refine this.congr fun m => ?_
    simp only [pow_succ _ (2 * m), Matrix.mul_apply, sub_mul, sum_sub_distrib]
  have even := even z
  rw [Metric.tendsto_atTop] at even odd ⊢
  intro ε pos
  obtain ⟨a, ha⟩ := even ε pos
  obtain ⟨b, hb⟩ := odd ε pos
  refine ⟨2 * a + 2 * b, fun t ht => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := t.even_or_odd'
  · exact ha m (by omega)
  · exact hb m (by omega)

/-- The converse: if two starts are forgotten, then a walk of even length leads from one to the
other. So without an odd closed walk the side itself is not forgotten. -/
lemma other_side (nb : ∀ x : V, ∃ y, G.Adj x y) {x y : V}
    (h : ∀ z, Tendsto (fun t => (transition G ^ t) x z - (transition G ^ t) y z) atTop (𝓝 0)) :
    ∃ w : G.Walk x y, Even w.length := by
  obtain ⟨t, z, hx, hy⟩ := meet_of_tendsto (chain nb) x y h
  obtain ⟨v, hv⟩ := (walk_iff nb t x z).1 hx
  obtain ⟨w, hw⟩ := (walk_iff nb t y z).1 hy
  exact ⟨v.append w.reverse, t, by rw [Walk.length_append, Walk.length_reverse, hv, hw]⟩

end graph

/-! ### Step 3: the chessboard -/

/-- The moves of the king: to a different square whose row and column differ by at most `1`. -/
def king : SimpleGraph Square where
  Adj x y := x ≠ y ∧ (x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1) ∧
    (x.2.val ≤ y.2.val + 1 ∧ y.2.val ≤ x.2.val + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel king.Adj := fun x y => by unfold king; infer_instance

/-- The king gets from every square to the corner, one step nearer in each move. -/
lemma king_connected : king.Connected := by
  have path (n : ℕ) : ∀ x : Square, x.1.val + x.2.val ≤ n → king.Reachable x (0, 0) := by
    induction n with
    | zero =>
      rintro ⟨i, j⟩ h
      have hi : i = 0 := Fin.ext (by simp at h ⊢; omega)
      have hj : j = 0 := Fin.ext (by simp at h ⊢; omega)
      rw [hi, hj]
    | succ n ih =>
      rintro ⟨i, j⟩ h
      by_cases e : (i, j) = ((0, 0) : Square)
      · rw [e]
      have ne : i.val ≠ 0 ∨ j.val ≠ 0 := by
        by_contra! c
        exact e (Prod.ext (Fin.ext c.1) (Fin.ext c.2))
      let i' : Axis := ⟨i.val - 1, by omega⟩
      let j' : Axis := ⟨j.val - 1, by omega⟩
      have a : king.Adj (i, j) (i', j') := by
        refine ⟨fun c => ?_, ?_, ?_⟩
        · have c1 : i.val = i.val - 1 := congrArg (fun p : Square => p.1.val) c
          have c2 : j.val = j.val - 1 := congrArg (fun p : Square => p.2.val) c
          omega
        · change i.val ≤ i.val - 1 + 1 ∧ i.val - 1 ≤ i.val + 1; omega
        · change j.val ≤ j.val - 1 + 1 ∧ j.val - 1 ≤ j.val + 1; omega
      refine a.reachable.trans (ih _ ?_)
      change i.val - 1 + (j.val - 1) ≤ n
      change i.val + j.val ≤ n + 1 at h
      omega
  exact ⟨fun x y => (path _ x le_rfl).trans (path _ y le_rfl).symm⟩

/-- The king goes round three squares that touch each other. -/
lemma king_odd : OddClosed king := by
  have a : king.Adj (0, 0) (0, 1) := by decide
  have b : king.Adj (0, 1) (1, 0) := by decide
  have c : king.Adj (1, 0) (0, 0) := by decide
  exact ⟨(0, 0), .cons a (.cons b (.cons c .nil)), 1, rfl⟩

/-- The knight changes the colour of his square in each move. -/
lemma knight_colour {x y : Square} (w : board.Walk x y) :
    (x.1.val + x.2.val + w.length) % 2 = (y.1.val + y.2.val) % 2 := by
  induction w with
  | nil => simp
  | @cons u v _ a w ih =>
    have : (u.1.val + u.2.val + 1) % 2 = (v.1.val + v.2.val) % 2 := by
      simp only [board, Positive.Knight.jump] at a
      omega
    rw [Walk.length_cons]
    omega

/-- So he comes back only after an even number of moves. -/
lemma knight_even : ¬ OddClosed board := by
  rintro ⟨z, w, k, hk⟩
  have := knight_colour w
  omega

/-- x.prob.mixing.odd-circle.solution. All three parts. In (c) the converse is included: starts on
different sides are not forgotten. -/
theorem odd_circle :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∃ u v, G.Adj u v) → (Forgetful (transition G) ↔ OddClosed G)) ∧
    ((king.Connected ∧ Forgetful (transition king)) ∧
      board.Connected ∧ ¬ Forgetful (transition board)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∃ u v, G.Adj u v) → ¬ OddClosed G → ∀ x y : V,
        (∃ w : G.Walk x y, Even w.length) ↔
          ∀ z, Tendsto (fun t => (transition G ^ t) x z - (transition G ^ t) y z) atTop (𝓝 0)) := by
  refine ⟨fun V _ _ G _ conn edge => forgetful_iff conn edge, ⟨⟨king_connected, ?_⟩,
    Positive.Knight.connected, ?_⟩, fun V _ _ G _ conn edge _ x y => ?_⟩
  · exact (forgetful_iff king_connected ⟨(0, 0), (0, 1), by decide⟩).2 king_odd
  · exact fun h => knight_even
      ((forgetful_iff Positive.Knight.connected ⟨(0, 0), (1, 2), by decide⟩).1 h)
  · have nb := neighbour conn edge
    exact ⟨fun ⟨w, hw⟩ => one_side nb w hw, other_side nb⟩

end Arche.Lessons.Next.N12Chains.OddCircle
