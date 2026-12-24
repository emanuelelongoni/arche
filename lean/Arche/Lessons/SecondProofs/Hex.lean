import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic
namespace Arche.Lessons.SecondProofs.Hex

/-- Points of the plane with integral coordinates. -/
abbrev Pt := ℤ × ℤ

inductive Colour | red | blue
  deriving DecidableEq
open Colour

/-- Two cells are neighbours if their difference is `±(1,0)`, `±(0,1)` or `±(1,1)`. -/
def Adj (p q : Pt) : Prop :=
  q - p = (1, 0) ∨ q - p = -(1, 0) ∨ q - p = (0, 1) ∨ q - p = -(0, 1) ∨
    q - p = (1, 1) ∨ q - p = -(1, 1)

lemma adj_iff (p q : Pt) : Adj p q ↔
    (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) ∨
    (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2 - 1) := by
  simp only [Adj, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  omega

/-- The board `{1,…,n}²`. -/
def Board (n : ℕ) : Set Pt := {p | (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n}

/-- A sequence `s 0, …, s m` of cells of the board with the colour `k`, in which consecutive
cells are neighbours, and in which the coordinate `side` is `1` at the beginning and `n` at the
end. It may consist of one cell (`m = 0`). -/
def Connects (n : ℕ) (c : Pt → Colour) (k : Colour) (side : Pt → ℤ) : Prop :=
  ∃ (m : ℕ) (s : ℕ → Pt), (∀ i ≤ m, s i ∈ Board n ∧ c (s i) = k) ∧
    (∀ i < m, Adj (s i) (s (i + 1))) ∧ side (s 0) = 1 ∧ side (s m) = n

/-- The colouring extended by the frame: red on the left and on the right, blue below and
above. (Outside the large square the values play no role.) -/
def frame (n : ℕ) (c : Pt → Colour) (p : Pt) : Colour :=
  if p.1 ≤ 0 ∨ (n : ℤ) + 1 ≤ p.1 then red else
  if p.2 ≤ 0 ∨ (n : ℤ) + 1 ≤ p.2 then blue else c p

/-- The large square `{0,…,n+1}²`. -/
def Large (n : ℕ) : Set Pt := {p | (0 ≤ p.1 ∧ p.1 ≤ n + 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ n + 1}

/-- A mixed edge, written with its red end first. -/
def Mixed (C : Pt → Colour) (e : Pt × Pt) : Prop := Adj e.1 e.2 ∧ C e.1 = red ∧ C e.2 = blue

/-- Step 1. Among the three edges of a triangle whose corners have the colours `a, b, d` there
are two mixed ones, or none if all colours are equal. -/
lemma step1 (a b d : Colour) :
    ((if a ≠ b then 1 else 0) + (if b ≠ d then 1 else 0) + (if d ≠ a then 1 else 0) : ℕ) =
      if a = b ∧ b = d then 0 else 2 := by
  cases a <;> cases b <;> cases d <;> rfl

/-- Step 2. The mixed edges on the four sides of the large square are `e₁, e₂, e₃, e₄`. -/
lemma step2 {n : ℕ} (hn : 1 ≤ n) (c : Pt → Colour) (e : Pt × Pt) :
    (Mixed (frame n c) e ∧ e.1 ∈ Large n ∧ e.2 ∈ Large n ∧
      ((e.1.1 = 0 ∧ e.2.1 = 0) ∨ (e.1.1 = n + 1 ∧ e.2.1 = n + 1) ∨
       (e.1.2 = 0 ∧ e.2.2 = 0) ∨ (e.1.2 = n + 1 ∧ e.2.2 = n + 1))) ↔
    e = ((0, 0), (1, 0)) ∨ e = (((n : ℤ) + 1, 0), ((n : ℤ), 0)) ∨
      e = ((0, (n : ℤ) + 1), (1, (n : ℤ) + 1)) ∨
      e = (((n : ℤ) + 1, (n : ℤ) + 1), ((n : ℤ), (n : ℤ) + 1)) := by
  obtain ⟨⟨a, b⟩, x, y⟩ := e
  simp only [Mixed, adj_iff, Large, Set.mem_ofPred_eq, Prod.mk.injEq]
  have h1 : ∀ y : ℤ, frame n c (0, y) = red := fun y => by simp [frame]
  have h2 : ∀ y : ℤ, frame n c ((n : ℤ) + 1, y) = red := fun y => by simp [frame]
  have h3 : ∀ x y : ℤ, 1 ≤ x → x ≤ n → (y = 0 ∨ y = n + 1) → frame n c (x, y) = blue := by
    intro x y a b h
    unfold frame
    rw [ite_eq_right (by simp only; omega), ite_eq_left (by simp only; omega)]
  constructor
  · rintro ⟨⟨A, r, l⟩, I, I', s | s | s | s⟩
    · rw [s.2, h1] at l; cases l
    · rw [s.2, h2] at l; cases l
    all_goals
      have ha : a = 0 ∨ a = n + 1 := by
        by_contra! h
        rw [h3 a b (by omega) (by omega) (by omega)] at r
        cases r
      omega
  · rintro (⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ |
      ⟨⟨rfl, rfl⟩, rfl, rfl⟩)
    · exact ⟨⟨by omega, h1 _, h3 _ _ (by omega) (by omega) (by omega)⟩, by omega⟩
    · exact ⟨⟨by omega, h2 _, h3 _ _ (by omega) (by omega) (by omega)⟩, by omega⟩
    · exact ⟨⟨by omega, h1 _, h3 _ _ (by omega) (by omega) (by omega)⟩, by omega⟩
    · exact ⟨⟨by omega, h2 _, h3 _ _ (by omega) (by omega) (by omega)⟩, by omega⟩

/-- The third corner of the triangle on one side of an edge, the side towards which we walk. -/
def ahead (e : Pt × Pt) : Pt :=
  (e.1.1 + (e.2.1 - e.1.1) - (e.2.2 - e.1.2), e.1.2 + (e.2.1 - e.1.1))
/-- The third corner of the triangle on the other side of an edge. -/
def behind (e : Pt × Pt) : Pt :=
  (e.1.1 + (e.2.2 - e.1.2), e.1.2 + (e.2.2 - e.1.2) - (e.2.1 - e.1.1))

/-- The other mixed edge of the triangle ahead. -/
def next (C : Pt → Colour) (e : Pt × Pt) : Pt × Pt :=
  if C (ahead e) = red then (ahead e, e.2) else (e.1, ahead e)
/-- The other mixed edge of the triangle behind. -/
def prev (C : Pt → Colour) (e : Pt × Pt) : Pt × Pt :=
  if C (behind e) = red then (behind e, e.2) else (e.1, behind e)

lemma not_red {k : Colour} (h : k ≠ red) : k = blue := by cases k <;> simp_all

/-- The three corners of the triangle ahead are neighbours of each other. -/
lemma ahead_adj {p q : Pt} (h : Adj p q) :
    Adj p (ahead (p, q)) ∧ Adj (ahead (p, q)) q ∧ Adj q (ahead (p, q)) := by
  simp only [adj_iff, ahead] at *
  omega

lemma next_mixed {C : Pt → Colour} {e : Pt × Pt} (h : Mixed C e) : Mixed C (next C e) := by
  obtain ⟨A, r, b⟩ := h
  have H := ahead_adj A
  unfold next
  split_ifs with t
  · exact ⟨H.2.1, t, b⟩
  · exact ⟨H.1, r, not_red t⟩

/-- Going back from the next edge one finds the edge from which one came. -/
lemma prev_next {C : Pt → Colour} {e : Pt × Pt} (h : Mixed C e) : prev C (next C e) = e := by
  obtain ⟨⟨a, b⟩, x, y⟩ := e
  obtain ⟨A, r, l⟩ := h
  unfold next
  split_ifs with t
  · have B : behind (ahead ((a, b), (x, y)), (x, y)) = (a, b) := by
      simp only [behind, ahead, Prod.mk.injEq]; omega
    simp only [prev, B]
    rw [ite_eq_left r]
  · have B : behind ((a, b), ahead ((a, b), (x, y))) = (x, y) := by
      simp only [behind, ahead, Prod.mk.injEq]; omega
    simp only [prev, B]
    rw [ite_eq_right (by rw [show C (x, y) = blue from l]; decide)]

/-- The walk that begins with `e₁`. -/
def walk (n : ℕ) (c : Pt → Colour) (k : ℕ) : Pt × Pt := (next (frame n c))^[k] ((0, 0), (1, 0))

lemma walk_succ (n : ℕ) (c : Pt → Colour) (k : ℕ) :
    walk n c (k + 1) = next (frame n c) (walk n c k) := Function.iterate_succ_apply' _ _ _

lemma walk_mixed {n : ℕ} (hn : 1 ≤ n) (c : Pt → Colour) (k : ℕ) :
    Mixed (frame n c) (walk n c k) := by
  induction k with
  | zero => exact ((step2 hn c _).mpr (Or.inl rfl)).1
  | succ k ih => rw [walk_succ]; exact next_mixed ih

/-- No edge is visited twice, so the walk leaves the finite large square. -/
lemma walk_leaves {n : ℕ} (hn : 1 ≤ n) (c : Pt → Colour) :
    ∃ k, ¬ ((walk n c k).1 ∈ Large n ∧ (walk n c k).2 ∈ Large n) := by
  by_contra! stay
  have fin : (Large n).Finite := by
    refine ((Set.finite_Icc (0 : ℤ) (n + 1)).prod (Set.finite_Icc (0 : ℤ) (n + 1))).subset ?_
    rintro p ⟨⟨a, b⟩, x, y⟩
    exact ⟨⟨a, b⟩, x, y⟩
  obtain ⟨i, -, j, -, hij, e⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo
    (f := walk n c) (t := Large n ×ˢ Large n) (fun k _ => stay k) (fin.prod fin)
  -- The first repeated edge would be `e₁`.
  have back : ∀ i d, walk n c i = walk n c (i + d) → walk n c 0 = walk n c d := by
    intro i d
    induction i with
    | zero => intro h; rw [h, zero_add]
    | succ i ih =>
      intro h
      apply ih
      rw [← prev_next (walk_mixed hn c i), ← prev_next (walk_mixed hn c (i + d)), ← walk_succ,
        ← walk_succ, h]
      congr 2; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h0 := back i (d + 1) e
  -- But the triangle behind `e₁` lies outside.
  have h1 : prev (frame n c) (walk n c 0) = walk n c d := by
    rw [h0, walk_succ, prev_next (walk_mixed hn c d)]
  have h2 : prev (frame n c) (walk n c 0) = ((0, -1), (1, 0)) := by
    simp [walk, prev, behind, frame]
  have := (stay d).1
  rw [← h1, h2] at this
  simp [Large] at this

/-- Step 3. The walk along mixed edges from `e₁` through the large square ends at `e₂` or `e₃`.
(The edge `e₄` does not occur, because red stays on the same side.) -/
lemma step3 {n : ℕ} (hn : 1 ≤ n) (c : Pt → Colour) :
    ∃ m, (∀ k ≤ m, (walk n c k).1 ∈ Large n ∧ (walk n c k).2 ∈ Large n) ∧
      (walk n c m = (((n : ℤ) + 1, 0), ((n : ℤ), 0)) ∨
        walk n c m = ((0, (n : ℤ) + 1), (1, (n : ℤ) + 1))) := by
  classical
  have ex := walk_leaves hn c
  have h0 : Nat.find ex ≠ 0 := by
    intro h
    apply (Nat.find_eq_zero ex).mp h
    simp [walk, Large]; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have inside : ∀ k ≤ m, (walk n c k).1 ∈ Large n ∧ (walk n c k).2 ∈ Large n := fun k hk =>
    not_not.mp (Nat.find_min ex (by omega))
  refine ⟨m, inside, ?_⟩
  have out := Nat.find_spec ex
  rw [hm, Nat.succ_eq_add_one, walk_succ] at out
  have M := walk_mixed hn c m
  obtain ⟨I, I'⟩ := inside m le_rfl
  generalize walk n c m = e at *
  have A : ahead e ∉ Large n := by
    intro h
    apply out
    unfold next
    split_ifs
    · exact ⟨h, I'⟩
    · exact ⟨I, h⟩
  have side : (e.1.1 = 0 ∧ e.2.1 = 0) ∨ (e.1.1 = n + 1 ∧ e.2.1 = n + 1) ∨
      (e.1.2 = 0 ∧ e.2.2 = 0) ∨ (e.1.2 = n + 1 ∧ e.2.2 = n + 1) := by
    have := M.1
    simp only [adj_iff, Large, ahead, Set.mem_ofPred_eq] at *
    omega
  rcases (step2 hn c e).mp ⟨M, I, I', side⟩ with rfl | h | h | rfl
  · exact absurd (by simp [Large, ahead]) A
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (by simp only [Large, ahead, Set.mem_ofPred_eq]; omega) A

/-- Removing repetitions from a sequence in which consecutive points are equal or neighbours. -/
lemma tidy (P : Pt → Prop) (u : ℕ → Pt) (a k : ℕ) (hP : ∀ i, a ≤ i → i ≤ a + k → P (u i))
    (hu : ∀ i, a ≤ i → i < a + k → u (i + 1) = u i ∨ Adj (u i) (u (i + 1))) :
    ∃ (m : ℕ) (s : ℕ → Pt), (∀ i ≤ m, P (s i)) ∧ (∀ i < m, Adj (s i) (s (i + 1))) ∧
      s 0 = u a ∧ s m = u (a + k) := by
  induction k with
  | zero => exact ⟨0, fun _ => u a, fun _ _ => hP a le_rfl le_rfl, by simp, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨m, s, h1, h2, h3, h4⟩ := ih (fun i a b => hP i a (by omega))
      (fun i a b => hu i a (by omega))
    rcases hu (a + k) (by omega) (by omega) with e | e
    · exact ⟨m, s, h1, h2, h3, h4.trans e.symm⟩
    · refine ⟨m + 1, fun i => if i ≤ m then s i else u (a + (k + 1)), ?_, ?_, ?_, ?_⟩
      · intro i _
        dsimp only
        split_ifs with h
        · exact h1 i h
        · exact hP _ (by omega) le_rfl
      · intro i hi
        dsimp only
        rw [ite_eq_left (by omega)]
        split_ifs with h
        · exact h2 i (by omega)
        · obtain rfl : i = m := by omega
          rw [h4]; exact e
      · simpa using h3
      · simp

/-- The part of a sequence between the last point with `f = 0` and the first point after it with
`f = n + 1`: there `f` begins with `1` and ends with `n`. -/
lemma middle {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℤ) (m : ℕ) (h0 : f 0 = 0) (h1 : f m = n + 1)
    (range : ∀ i ≤ m, 0 ≤ f i ∧ f i ≤ n + 1)
    (step : ∀ i < m, f (i + 1) ≤ f i + 1) :
    ∃ a k, a + k ≤ m ∧ (∀ i, a ≤ i → i ≤ a + k → 1 ≤ f i ∧ f i ≤ n) ∧
      f a = 1 ∧ f (a + k) = n := by
  classical
  let i := Nat.findGreatest (fun i => f i = 0) m
  have hi : f i = 0 := Nat.findGreatest_spec (P := fun i => f i = 0) (Nat.zero_le m) h0
  have him : i ≤ m := Nat.findGreatest_le m
  have last : ∀ j, i < j → j ≤ m → f j ≠ 0 := fun j a b => Nat.findGreatest_is_greatest a b
  have ex : ∃ j, i < j ∧ f j = n + 1 := ⟨m, lt_of_le_of_ne him (by rintro h; rw [h] at hi; omega), h1⟩
  obtain ⟨hj, ej⟩ := Nat.find_spec ex
  have first := fun j => Nat.find_min (H := ex) (m := j)
  have hjm : Nat.find ex ≤ m := Nat.find_min' ex
    ⟨lt_of_le_of_ne him (by rintro h; rw [h] at hi; omega), h1⟩
  generalize Nat.find ex = j at *
  have s1 := step i (by omega)
  have ne1 : j ≠ i + 1 := by rintro rfl; omega
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k + 1 := ⟨j - i - 2, by omega⟩
  have mid : ∀ l, i + 1 ≤ l → l ≤ i + 1 + k → 1 ≤ f l ∧ f l ≤ n := by
    intro l a b
    have r := range l (by omega)
    have z := last l (by omega) (by omega)
    have t : f l ≠ n + 1 := fun h => first l (by omega) ⟨by omega, h⟩
    omega
  refine ⟨i + 1, k, by omega, mid, ?_, ?_⟩
  · have := mid (i + 1) le_rfl (by omega); omega
  · have := mid (i + 1 + k) (by omega) le_rfl
    have := step (i + 1 + k) (by omega)
    omega

/-- Consecutive edges of the walk have one end in common, and the other two ends are
neighbours. -/
lemma banks {n : ℕ} (hn : 1 ≤ n) (c : Pt → Colour) (k : ℕ) :
    ((walk n c (k + 1)).1 = (walk n c k).1 ∨ Adj (walk n c k).1 (walk n c (k + 1)).1) ∧
    ((walk n c (k + 1)).2 = (walk n c k).2 ∨ Adj (walk n c k).2 (walk n c (k + 1)).2) := by
  have H := ahead_adj (walk_mixed hn c k).1
  rw [walk_succ]
  unfold next
  split_ifs
  · exact ⟨Or.inr H.1, Or.inl rfl⟩
  · exact ⟨Or.inl rfl, Or.inr H.2.2⟩

/-- top.second-proofs.hex.proof. On a board whose cells are red and blue there is a red
connection from the column `x = 1` to the column `x = n` or a blue one from the row `y = 1` to
the row `y = n`. -/
theorem hex (n : ℕ) (hn : 1 ≤ n) (c : Pt → Colour) :
    Connects n c red Prod.fst ∨ Connects n c blue Prod.snd := by
  -- Step 4. The two banks of the walk.
  obtain ⟨m, inside, last⟩ := step3 hn c
  have M := walk_mixed hn c
  have B := banks hn c
  rcases last with last | last
  · left
    obtain ⟨a, k, hak, mid, ha, hk⟩ := middle hn (fun i => (walk n c i).1.1) m rfl
      (by simp only [last]) (fun i hi => (inside i hi).1.1) (by
        intro i _
        have := (B i).1
        simp only [adj_iff, Prod.ext_iff] at this ⊢
        omega)
    obtain ⟨m', s, h1, h2, h3, h4⟩ := tidy (fun p => p ∈ Board n ∧ c p = red)
      (fun i => (walk n c i).1) a k (by
        intro i h h'
        have X := mid i h h'
        have Y := (inside i (by omega)).1.2
        have r := (M i).2.1
        unfold frame at r
        rw [ite_eq_right (by omega)] at r
        split_ifs at r with t
        exact ⟨⟨X, by omega⟩, r⟩) (fun i _ _ => (B i).1)
    exact ⟨m', s, h1, h2, by rw [h3]; exact ha, by rw [h4]; exact hk⟩
  · right
    obtain ⟨a, k, hak, mid, ha, hk⟩ := middle hn (fun i => (walk n c i).2.2) m rfl
      (by simp only [last]) (fun i hi => (inside i hi).2.2) (by
        intro i _
        have := (B i).2
        simp only [adj_iff, Prod.ext_iff] at this ⊢
        omega)
    obtain ⟨m', s, h1, h2, h3, h4⟩ := tidy (fun p => p ∈ Board n ∧ c p = blue)
      (fun i => (walk n c i).2) a k (by
        intro i h h'
        have Y := mid i h h'
        have r := (M i).2.2
        unfold frame at r
        split_ifs at r with t t'
        · omega
        · exact ⟨⟨by omega, Y⟩, r⟩) (fun i _ _ => (B i).2)
    exact ⟨m', s, h1, h2, by rw [h3]; exact ha, by rw [h4]; exact hk⟩

end Arche.Lessons.SecondProofs.Hex
