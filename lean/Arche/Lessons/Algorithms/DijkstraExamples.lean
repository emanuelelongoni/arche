import Arche.Lessons.Algorithms.Dijkstra

namespace Arche.Lessons.Algorithms.DijkstraExamples

open Finset Dijkstra

/-! ### Five towns -/

inductive Town | s | a | b | c | e
  deriving DecidableEq, Fintype

open Town

/-- The six roads. -/
def road : Town → Town → Prop
  | s, a | s, b | b, a | a, c | b, c | c, e => True
  | _, _ => False

/-- Their lengths. -/
def roadLen : Town → Town → ℝ
  | s, a => 4 | s, b => 1 | b, a => 2 | a, c => 1 | b, c => 5 | c, e => 3
  | _, _ => 0

def towns : Net Town := ⟨road, by intro x; cases x <;> exact id, roadLen⟩

/-- A line of the table: the values at `s, a, b, c, e`. -/
def line (vs va vb vc ve : WithTop ℝ) : Town → WithTop ℝ
  | s => vs | a => va | b => vb | c => vc | e => ve

/-- The settled vertices and the values after `r` rounds: the beginning and then the five
lines of the table. -/
noncomputable def table : ℕ → State Town
  | 0 => ⟨∅, line 0 ⊤ ⊤ ⊤ ⊤⟩
  | 1 => ⟨{s}, line 0 (4 : ℝ) (1 : ℝ) ⊤ ⊤⟩
  | 2 => ⟨{b, s}, line 0 (3 : ℝ) (1 : ℝ) (6 : ℝ) ⊤⟩
  | 3 => ⟨{a, b, s}, line 0 (3 : ℝ) (1 : ℝ) (4 : ℝ) ⊤⟩
  | 4 => ⟨{c, a, b, s}, line 0 (3 : ℝ) (1 : ℝ) (4 : ℝ) (7 : ℝ)⟩
  | _ => ⟨{e, c, a, b, s}, line 0 (3 : ℝ) (1 : ℝ) (4 : ℝ) (7 : ℝ)⟩

/-- The number of additions after `r` rounds. -/
def additions : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6

/-- One round leads from one line of the table to the next, and the vertex that is chosen
is forced. -/
lemma next_line {r : ℕ} (hr : r ≤ 5) {l : List Town} {t' : State Town} {k k' : ℕ}
    (hl : Lists l (table r).S) (h : round towns l (table r) = (some t', k, k')) :
    r + 1 ≤ 5 ∧ t' = table (r + 1) ∧ additions r + k = additions (r + 1) := by
  classical
  obtain ⟨u, hu, hmin, hfin, hS, hD, hk, -⟩ := round_some hl h
  have hs := hmin s
  have ha := hmin a
  have hb := hmin b
  have hc := hmin c
  have he := hmin e
  have fact : ∀ {p : Town → Prop} [DecidablePred p] (T : Finset Town), (∀ v, p v ↔ v ∈ T) →
      (univ.filter p).card = T.card := fun T hT => by
    congr 1; ext v; simp [hT v]
  interval_cases r
  · obtain rfl : u = s := by
      cases u <;> first | rfl | (simp [table, line] at hfin)
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_, ?_⟩
    · funext v; rw [hD]; cases v <;> simp [table, line, towns, road, roadLen]
    · rw [hk, fact {a, b} (by intro v; cases v <;> simp [table, towns, road])]; rfl
  · obtain rfl : u = b := by
      cases u <;> first | rfl | (simp [table, line] at hu hfin hb)
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_, ?_⟩
    · funext v; rw [hD]; cases v <;> simp [table, line, towns, road, roadLen]
      all_goals norm_cast
    · rw [hk, fact {a, c} (by intro v; cases v <;> simp [table, towns, road])]; rfl
  · obtain rfl : u = a := by
      cases u
      · simp [table] at hu
      · rfl
      · simp [table] at hu
      · simp [table, line] at ha; revert ha; norm_cast
      · simp [table, line] at hfin
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_, ?_⟩
    · funext v; rw [hD]; cases v <;> simp [table, line, towns, road, roadLen]
      norm_cast
    · rw [hk, fact {c} (by intro v; cases v <;> simp [table, towns, road])]; rfl
  · obtain rfl : u = c := by
      cases u <;> first | rfl | (simp [table, line] at hu hfin)
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_, ?_⟩
    · funext v; rw [hD]; cases v <;> simp [table, line, towns, road, roadLen]
      norm_cast
    · rw [hk, fact {e} (by intro v; cases v <;> simp [table, towns, road])]; rfl
  · obtain rfl : u = e := by
      cases u <;> first | rfl | (simp [table] at hu)
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_, ?_⟩
    · funext v; rw [hD]; cases v <;> simp [table, line, towns, road]
    · rw [hk, fact ∅ (by intro v; cases v <;> simp [table, towns, road])]; rfl
  · cases u <;> simp [table] at hu

lemma start_line : start s = table 0 := by
  refine State.ext rfl (funext fun v => ?_)
  cases v <;> simp [start, table, line]

/-- Every run goes through the table. -/
lemma runs {t : State Town} {r k k' : ℕ} (h : Run towns s t r k k') :
    r ≤ 5 ∧ t = table r ∧ k = additions r := by
  induction h with
  | start => exact ⟨by omega, start_line, rfl⟩
  | next _ hl hr ih =>
    obtain ⟨h1, rfl, rfl⟩ := ih
    obtain ⟨p, q, w⟩ := next_line h1 hl hr
    exact ⟨p, q, w⟩

/-- It stops only after the last line. -/
lemma ends {t : State Town} {r k k' : ℕ} (h : Ends towns s t r k k') :
    r = 5 ∧ t = table 5 ∧ k = 6 := by
  obtain ⟨a₀, c₀, l, a', c', hrun, hl, hr, rfl, -⟩ := h
  obtain ⟨h1, rfl, rfl⟩ := runs hrun
  obtain ⟨hn, rfl, -⟩ := round_none hl hr
  have h5 : r = 5 := by
    by_contra hne
    interval_cases r
    · have := hn s (by simp [table]); simp [table, line] at this
    · have := hn b (by simp [table]); simp [table, line] at this
    · have := hn a (by simp [table]); simp [table, line] at this
    · have := hn c (by simp [table]); simp [table, line] at this
    · have := hn e (by simp [table]); simp [table, line] at this
    · exact hne rfl
  subst h5
  exact ⟨rfl, rfl, rfl⟩

lemma road_nonneg : ∀ x y, towns.arc x y → 0 ≤ towns.len x y := by
  intro x y _
  cases x <;> cases y <;> simp [towns, roadLen]

/-- comb.algorithms.eg-five-towns. Every run on the five towns has after `r` rounds the
values in line `r` of the table, stops after five rounds and makes `6` additions, where the
bound is `10`. The last line contains the distances. The direct road to `a` has length `4`
and the way over `b` has length `3`; the way `s, b, a, c, e` is a shortest one, of
length `7`. -/
theorem five_towns :
    ((∀ t r k k', Run towns s t r k k' → t = table r) ∧
      (∀ t r k k', Ends towns s t r k k' → r = 5 ∧ t = table 5 ∧ k = 6) ∧
      (∃ t r k k', Ends towns s t r k k')) ∧
    (dist towns s s = 0 ∧ dist towns s a = (3 : ℝ) ∧ dist towns s b = (1 : ℝ) ∧
      dist towns s c = (4 : ℝ) ∧ dist towns s e = (7 : ℝ)) ∧
    (IsWalk towns s [a] a ∧ wlen towns s [a] = 4 ∧
      IsWalk towns s [b, a] a ∧ wlen towns s [b, a] = 3) ∧
    (Shortest towns s [b, a, c, e] e ∧ wlen towns s [b, a, c, e] = 7) ∧
    Fintype.card Town * (Fintype.card Town - 1) / 2 = 10 := by
  obtain ⟨t, r, k, k', hE⟩ := exists_end towns s
  have hd : ∀ v, (table 5).D v = dist towns s v := by
    have := final road_nonneg hE
    rwa [(ends hE).2.1] at this
  have w7 : wlen towns s [b, a, c, e] = 7 := by simp [wlen, towns, roadLen]; norm_num
  have walk7 : IsWalk towns s [b, a, c, e] e := by simp [IsWalk, towns, road]
  refine ⟨⟨fun t r k k' h => (runs h).2.1, fun t r k k' h => ends h, t, r, k, k', hE⟩,
    ⟨(hd s).symm, (hd a).symm, (hd b).symm, (hd c).symm, (hd e).symm⟩,
    ⟨by simp [IsWalk, towns, road], by simp [wlen, towns, roadLen],
      by simp [IsWalk, towns, road], by simp [wlen, towns, roadLen]; norm_num⟩,
    ⟨⟨walk7, ?_⟩, w7⟩, rfl⟩
  intro L hL
  obtain ⟨M, hM⟩ := exists_shortest road_nonneg ⟨_, walk7⟩
  have h7 : ((7 : ℝ) : WithTop ℝ) = (wlen towns s M : ℝ) := (hd e).trans (dist_eq hM)
  rw [w7, WithTop.coe_injective h7]
  exact hM.2 L hL

/-! ### Three vertices and one negative arc -/

inductive Three | s | a | b
  deriving DecidableEq, Fintype

/-- The three arcs. -/
def arc3 : Three → Three → Prop
  | .s, .a | .s, .b | .b, .a => True
  | _, _ => False

def len3 : Three → Three → ℝ
  | .s, .a => 2 | .s, .b => 3 | .b, .a => -2
  | _, _ => 0

def small : Net Three := ⟨arc3, by intro x; cases x <;> exact id, len3⟩

def line3 (vs va vb : WithTop ℝ) : Three → WithTop ℝ
  | .s => vs | .a => va | .b => vb

/-- The states after `r` rounds: `s`, then `a`, then `b` is chosen. -/
noncomputable def table3 : ℕ → State Three
  | 0 => ⟨∅, line3 0 ⊤ ⊤⟩
  | 1 => ⟨{.s}, line3 0 (2 : ℝ) (3 : ℝ)⟩
  | 2 => ⟨{.a, .s}, line3 0 (2 : ℝ) (3 : ℝ)⟩
  | _ => ⟨{.b, .a, .s}, line3 0 (2 : ℝ) (3 : ℝ)⟩

lemma next_line3 {r : ℕ} (hr : r ≤ 3) {l : List Three} {t' : State Three} {k k' : ℕ}
    (hl : Lists l (table3 r).S) (h : round small l (table3 r) = (some t', k, k')) :
    r + 1 ≤ 3 ∧ t' = table3 (r + 1) := by
  classical
  obtain ⟨u, hu, hmin, hfin, hS, hD, -⟩ := round_some hl h
  have ha := hmin .a
  interval_cases r
  · obtain rfl : u = .s := by
      cases u <;> first | rfl | (simp [table3, line3] at hfin)
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_⟩
    funext v; rw [hD]; cases v <;> simp [table3, line3, small, arc3, len3]
  · obtain rfl : u = .a := by
      cases u
      · simp [table3] at hu
      · rfl
      · simp [table3, line3] at ha; revert ha; norm_cast
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_⟩
    funext v; rw [hD]; cases v <;> simp [table3, line3, small, arc3]
  · -- the arc `(b, a)` is not used, because `a` is already settled
    obtain rfl : u = .b := by
      cases u <;> first | rfl | (simp [table3] at hu)
    refine ⟨by omega, State.ext (by rw [hS]; rfl) ?_⟩
    funext v; rw [hD]; cases v <;> simp [table3, line3, small, arc3]
  · cases u <;> simp [table3] at hu

lemma runs3 {t : State Three} {r k k' : ℕ} (h : Run small .s t r k k') :
    r ≤ 3 ∧ t = table3 r := by
  induction h with
  | start =>
    refine ⟨by omega, State.ext rfl (funext fun v => ?_)⟩
    cases v <;> simp [start, table3, line3]
  | next _ hl hr ih =>
    obtain ⟨h1, rfl⟩ := ih
    exact next_line3 h1 hl hr

lemma ends3 {t : State Three} {r k k' : ℕ} (h : Ends small .s t r k k') :
    r = 3 ∧ t = table3 3 := by
  obtain ⟨a₀, c₀, l, a', c', hrun, hl, hr, -⟩ := h
  obtain ⟨h1, rfl⟩ := runs3 hrun
  obtain ⟨hn, -⟩ := round_none hl hr
  have h3 : r = 3 := by
    by_contra hne
    interval_cases r
    · have := hn .s (by simp [table3]); simp [table3, line3] at this
    · have := hn .a (by simp [table3]); simp [table3, line3] at this
    · have := hn .b (by simp [table3]); simp [table3, line3] at this
    · exact hne rfl
  subst h3
  exact ⟨rfl, rfl⟩

/-- No arc leaves `a`, so a walk from `a` has no arc. -/
lemma walk_a {L : List Three} {y : Three} (h : IsWalk small .a L y) : L = [] ∧ y = .a := by
  cases L with
  | nil => exact ⟨rfl, Eq.symm h⟩
  | cons z L => have := h.1; cases z <;> exact this.elim

lemma walk_b {L : List Three} {y : Three} (h : IsWalk small .b L y) :
    (L = [] ∧ y = .b) ∨ (L = [.a] ∧ y = .a) := by
  cases L with
  | nil => exact Or.inl ⟨rfl, Eq.symm h⟩
  | cons z L =>
    obtain ⟨h1, h2⟩ := h
    cases z
    · exact h1.elim
    · obtain ⟨rfl, rfl⟩ := walk_a h2; exact Or.inr ⟨rfl, rfl⟩
    · exact h1.elim

lemma walk_s {L : List Three} {y : Three} (h : IsWalk small .s L y) :
    (L = [] ∧ y = .s) ∨ (L = [.a] ∧ y = .a) ∨ (L = [.b] ∧ y = .b) ∨
      (L = [.b, .a] ∧ y = .a) := by
  cases L with
  | nil => exact Or.inl ⟨rfl, Eq.symm h⟩
  | cons z L =>
    obtain ⟨h1, h2⟩ := h
    cases z
    · exact h1.elim
    · obtain ⟨rfl, rfl⟩ := walk_a h2; simp
    · rcases walk_b h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- No walk with at least one arc returns to its first vertex. -/
lemma no_return {x : Three} {L : List Three} (h : IsWalk small x L x) : L = [] := by
  cases x
  · rcases walk_s h with h | h | h | h
    · exact h.1
    all_goals cases h.2
  · exact (walk_a h).1
  · rcases walk_b h with h | h
    · exact h.1
    · cases h.2

lemma shortest_a : Shortest small .s [.b, .a] .a ∧ wlen small .s [.b, .a] = 1 := by
  have h1 : wlen small .s [.b, .a] = 1 := by simp [wlen, small, len3]; norm_num
  refine ⟨⟨by simp [IsWalk, small, arc3], fun L hL => ?_⟩, h1⟩
  rw [h1]
  rcases walk_s hL with h | h | h | h
  · cases h.2
  · rw [h.1]; simp [wlen, small, len3]
  · cases h.2
  · rw [h.1, h1]

/-- comb.algorithms.false-negative-lengths.witness. With `ℓ(s,a) = 2`, `ℓ(s,b) = 3` and
`ℓ(b,a) = -2` no walk with an arc returns to its first vertex. After the first round the
values are `0, 2, 3`, then `a` and then `b` is chosen, and every run stops with `D a = 2`.
The walk `s, b, a` has length `1`, and this is the smallest length. So the claim is false. -/
theorem negative_lengths :
    (∀ x L, IsWalk small x L x → L = []) ∧
    (∀ t r k k', Run small .s t r k k' → t = table3 r) ∧
    ((∃ t r k k', Ends small .s t r k k') ∧
      ∀ t r k k', Ends small .s t r k k' → t = table3 3 ∧ t.D .a = (2 : ℝ)) ∧
    (Shortest small .s [.b, .a] .a ∧ wlen small .s [.b, .a] = 1) ∧
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Net V) (s : V),
      (∀ x L, IsWalk N x L x → 0 ≤ wlen N x L) →
      ∀ t r k k', Ends N s t r k k' → ∀ v, (∃ L, IsWalk N s L v) →
        ∃ L, Shortest N s L v ∧ t.D v = (wlen N s L : ℝ) := by
  have he : ∀ t r k k', Ends small .s t r k k' → t = table3 3 ∧ t.D .a = (2 : ℝ) := by
    intro t r k k' h
    obtain ⟨-, rfl⟩ := ends3 h
    exact ⟨rfl, rfl⟩
  refine ⟨fun x L h => no_return h, fun t r k k' h => (runs3 h).2,
    ⟨exists_end small .s, he⟩, shortest_a, fun claim => ?_⟩
  obtain ⟨t, r, k, k', hE⟩ := exists_end small .s
  obtain ⟨L, hL, hLe⟩ := claim Three small .s
    (fun x L h => by rw [no_return h]; exact le_rfl) t r k k' hE .a ⟨_, shortest_a.1.1⟩
  have h1 := hL.2 _ shortest_a.1.1
  rw [shortest_a.2] at h1
  rw [(he _ _ _ _ hE).2] at hLe
  have := WithTop.coe_injective hLe
  linarith

end Arche.Lessons.Algorithms.DijkstraExamples
