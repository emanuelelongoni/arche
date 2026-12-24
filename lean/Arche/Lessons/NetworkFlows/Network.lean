import Arche.Lessons.Matchings.Flow

/-!
# Networks with real capacities (comb.flows.network)

Balances, cuts and admissible functions are those of `Arche.Lessons.Matchings.Flow`. This file adds
the room of a step, open steps, augmenting paths, and what happens when an amount is sent along a
path. A path with `k` steps is given by its points `x 0, …, x k`.
-/

namespace Arche.Lessons.NetworkFlows.Network
open Finset
open Arche.Lessons.Matchings.Flow (net cap Cut Bounds Feasible)

variable {V : Type*}

/-- A capacity: nonnegative, and zero on the diagonal. -/
def Capacity (c : V → V → ℝ) := (∀ x y, 0 ≤ c x y) ∧ ∀ x, c x x = 0

/-- The room of the step from `x` to `y`. -/
def room (c f : V → V → ℝ) (x y : V) := c x y - f x y + f y x

/-- An open step. -/
def Open (c f : V → V → ℝ) (x y : V) := x ≠ y ∧ 0 < room c f x y

/-- A sequence of `n` steps in the relation `E` from `s` to `y`; points may be repeated. -/
def Walk (E : V → V → Prop) (s y : V) (n : ℕ) (x : ℕ → V) :=
  x 0 = s ∧ x n = y ∧ ∀ i < n, E (x i) (x (i + 1))

/-- An augmenting path with `k` steps: all points are different and all steps are open. -/
def Augmenting (c f : V → V → ℝ) (s t : V) (k : ℕ) (x : ℕ → V) :=
  Walk (Open c f) s t k x ∧ Set.InjOn x (Set.Iic k)

lemma room_nonneg {c f : V → V → ℝ} (b : Bounds c f) (x y : V) : 0 ≤ room c f x y := by
  have := b x y
  have := b y x
  unfold room
  linarith

lemma room_add (c f : V → V → ℝ) (x y : V) :
    room c f x y + room c f y x = c x y + c y x := by
  unfold room
  ring

/-- A walk can be continued by one step. -/
lemma Walk.snoc {E : V → V → Prop} {s y z : V} {n : ℕ} {x : ℕ → V} (h : Walk E s y n x)
    (e : E y z) : Walk E s z (n + 1) fun i => if i ≤ n then x i else z := by
  refine ⟨by simp [h.1], by simp, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a | rfl
  · simpa [a.le, Nat.succ_le_of_lt a] using h.2.2 i a
  · simpa [h.2.1] using e

/-- Leaving out the part between two visits of a point, one gets a walk with different points. -/
lemma simple {E : V → V → Prop} {s y : V} {n : ℕ} {x : ℕ → V} (h : Walk E s y n x) :
    ∃ m ≤ n, ∃ z, Walk E s y m z ∧ Set.InjOn z (Set.Iic m) := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases inj : Set.InjOn x (Set.Iic n)
    · exact ⟨n, le_rfl, x, h, inj⟩
    have : ∃ i j, i < j ∧ j ≤ n ∧ x i = x j := by
      simp only [Set.InjOn, not_forall] at inj
      obtain ⟨i, hi, j, hj, e, ne⟩ := inj
      rcases lt_or_gt_of_ne ne with l | l
      · exact ⟨i, j, l, hj, e⟩
      · exact ⟨j, i, l, hi, e.symm⟩
    obtain ⟨i, j, hij, hj, e⟩ := this
    have w : Walk E s y (n - (j - i)) (fun m => if m ≤ i then x m else x (m + (j - i))) := by
      refine ⟨by simp [h.1], ?_, ?_⟩
      · dsimp only
        split_ifs with a
        · have : n = j := by omega
          rw [← h.2.1, show n - (j - i) = i by omega, e, this]
        · rw [show n - (j - i) + (j - i) = n by omega, h.2.1]
      · intro m hm
        dsimp only
        rcases lt_trichotomy m i with a | rfl | a
        · rw [ite_eq_left a.le, ite_eq_left (by omega)]
          exact h.2.2 m (by omega)
        · rw [ite_eq_left le_rfl, ite_eq_right (by omega), e, show m + 1 + (j - m) = j + 1 by omega]
          exact h.2.2 j (by omega)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            show m + 1 + (j - i) = m + (j - i) + 1 by omega]
          exact h.2.2 _ (by omega)
    obtain ⟨m, hm, z, hz⟩ := ih _ (by omega) w
    exact ⟨m, by omega, z, hz⟩

variable [DecidableEq V]

/-- Change one step: first lower `f y x` by `min d (f y x)`, then raise `f x y` by the rest. -/
def sendStep (f : V → V → ℝ) (x y : V) (d : ℝ) (i j : V) : ℝ :=
  if i = y ∧ j = x then f y x - min d (f y x)
  else if i = x ∧ j = y then f x y + (d - min d (f y x)) else f i j

/-- Send `d` along the first `k` steps of the path `x`. -/
def send (f : V → V → ℝ) (x : ℕ → V) (d : ℝ) : ℕ → V → V → ℝ
  | 0 => f
  | k + 1 => sendStep (send f x d k) (x k) (x (k + 1)) d

lemma sendStep_bounds {c f : V → V → ℝ} (b : Bounds c f) {x y : V} {d : ℝ}
    (h0 : 0 ≤ d) (h : d ≤ room c f x y) : Bounds c (sendStep f x y d) := by
  intro i j
  have b1 := b x y
  have b2 := b y x
  unfold room at h
  unfold sendStep
  split_ifs with p q
  · obtain ⟨rfl, rfl⟩ := p
    rcases min_cases d (f i j) with m | m <;> constructor <;> linarith
  · obtain ⟨rfl, rfl⟩ := q
    rcases min_cases d (f j i) with m | m <;> constructor <;> linarith
  · exact b i j

lemma sendStep_room (c f : V → V → ℝ) {x y : V} (ne : x ≠ y) (d : ℝ) (i j : V) :
    room c (sendStep f x y d) i j = room c f i j - (if i = x ∧ j = y then d else 0)
      + (if j = x ∧ i = y then d else 0) := by
  unfold room sendStep
  by_cases p : i = x ∧ j = y
  · obtain ⟨rfl, rfl⟩ := p
    simp [ne, ne.symm]
    ring
  by_cases q : j = x ∧ i = y
  · obtain ⟨rfl, rfl⟩ := q
    simp [ne, ne.symm]
    ring
  have p' : ¬ (j = y ∧ i = x) := fun h => p h.symm
  have q' : ¬ (i = y ∧ j = x) := fun h => q h.symm
  simp [p, q, p', q']

omit [DecidableEq V] in
private lemma twoSums {A B P Q : Prop} {_ : Decidable A} {_ : Decidable B} {_ : Decidable P}
    {_ : Decidable Q} {_ : Decidable (A ∨ P)} {_ : Decidable (B ∨ Q)} {r d : ℝ}
    (h : P → ¬ A) (h' : Q → ¬ B) :
    r - (if A then d else 0) + (if B then d else 0) - (if P then d else 0) + (if Q then d else 0)
      = r - (if A ∨ P then d else 0) + (if B ∨ Q then d else 0) := by
  by_cases P <;> by_cases Q <;> by_cases A <;> by_cases B <;> simp_all

/-- Different steps of the path change different pairs, so the room changes by `d` in each step. -/
lemma send_room (c f : V → V → ℝ) {x : ℕ → V} (d : ℝ) {k : ℕ} (inj : Set.InjOn x (Set.Iic k))
    (i j : V) : room c (send f x d k) i j = room c f i j
      - (if ∃ m < k, i = x m ∧ j = x (m + 1) then d else 0)
      + (if ∃ m < k, j = x m ∧ i = x (m + 1) then d else 0) := by
  induction k with
  | zero => simp [send]
  | succ k ih =>
    have fresh : ∀ m ≤ k, x m ≠ x (k + 1) := fun m hm e => by
      have := inj (show m ∈ Set.Iic (k + 1) by simp; omega) (by simp) e
      omega
    have new : ∀ i j, (∃ m < k + 1, i = x m ∧ j = x (m + 1)) ↔
        (∃ m < k, i = x m ∧ j = x (m + 1)) ∨ (i = x k ∧ j = x (k + 1)) := by
      intro i j
      constructor
      · rintro ⟨m, hm, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with a | rfl
        · exact .inl ⟨m, a, h⟩
        · exact .inr h
      · rintro (⟨m, hm, h⟩ | h)
        · exact ⟨m, by omega, h⟩
        · exact ⟨k, by omega, h⟩
    have apart : ∀ i j, (i = x k ∧ j = x (k + 1)) → ¬ ∃ m < k, i = x m ∧ j = x (m + 1) := by
      rintro i j ⟨_, h⟩ ⟨m, hm, _, h'⟩
      exact fresh (m + 1) (by omega) (h'.symm.trans h)
    rw [send, sendStep_room c _ (fresh k le_rfl),
      ih (inj.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k)))]
    simp only [new]
    exact twoSums (apart i j) (apart j i)

/-- The result of sending is admissible. -/
lemma send_bounds {c f : V → V → ℝ} (b : Bounds c f) {x : ℕ → V} {d : ℝ} (h0 : 0 ≤ d) {k : ℕ}
    (inj : Set.InjOn x (Set.Iic k)) (h : ∀ i < k, d ≤ room c f (x i) (x (i + 1))) :
    Bounds c (send f x d k) := by
  induction k with
  | zero => exact b
  | succ k ih =>
    have inj' := inj.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k))
    refine sendStep_bounds (ih inj' fun i hi => h i (by omega)) h0 ?_
    rw [send_room c f d inj', ite_eq_right, ite_eq_right, sub_zero, add_zero]
    · exact h k (by omega)
    · rintro ⟨m, hm, e, -⟩
      have := inj (show k + 1 ∈ Set.Iic (k + 1) by simp) (show m ∈ Set.Iic (k + 1) by simp; omega) e
      omega
    · rintro ⟨m, hm, -, e⟩
      have := inj (show k + 1 ∈ Set.Iic (k + 1) by simp)
        (show m + 1 ∈ Set.Iic (k + 1) by simp; omega) e
      omega

variable [Fintype V]

omit [DecidableEq V] in
lemma net_room (c f : V → V → ℝ) (x : V) : net f x = ∑ y, (c x y - room c f x y) := by
  unfold net room
  exact sum_congr rfl fun y _ => by ring

/-- The balance grows by `d` at the first point and falls by `d` at the last one. -/
lemma send_net (f : V → V → ℝ) {x : ℕ → V} (d : ℝ) {k : ℕ} (inj : Set.InjOn x (Set.Iic k))
    (i : V) : net (send f x d k) i =
      net f i + (if i = x 0 then d else 0) - (if i = x k then d else 0) := by
  induction k with
  | zero => simp [send]
  | succ k ih =>
    have ne : x k ≠ x (k + 1) := fun e => by
      have := inj (show k ∈ Set.Iic (k + 1) by simp) (by simp) e
      omega
    have one : ∀ g : V → V → ℝ, net (sendStep g (x k) (x (k + 1)) d) i =
        net g i + (if i = x k then d else 0) - (if i = x (k + 1) then d else 0) := by
      intro g
      rw [net_room 0, net_room 0]
      simp_rw [sendStep_room 0 g ne]
      simp only [sum_sub_distrib, sum_add_distrib, ite_and]
      simp [sum_ite_irrel]
      ring
    rw [send, one, ih (inj.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k)))]
    ring

/-- `d` is the largest amount that can be sent along the path. -/
def Largest (c f : V → V → ℝ) (k : ℕ) (x : ℕ → V) (d : ℝ) :=
  IsGreatest {e | 0 ≤ e ∧ ∀ i < k, e ≤ room c f (x i) (x (i + 1))} d

/-- One round: send the largest possible amount along an augmenting path. -/
def Round (c : V → V → ℝ) (s t : V) (f g : V → V → ℝ) :=
  ∃ k x d, Augmenting c f s t k x ∧ Largest c f k x d ∧ g = send f x d k

variable {s t : V} {c f : V → V → ℝ} {k : ℕ} {x : ℕ → V} {d : ℝ}

omit [DecidableEq V] [Fintype V] in
lemma Augmenting.pos (ne : s ≠ t) (h : Augmenting c f s t k x) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | p
  · exact absurd (h.1.1.symm.trans h.1.2.1) ne
  · exact p

omit [DecidableEq V] [Fintype V] in
/-- The largest amount exists and is the smallest room of a step of the path. -/
lemma exists_largest (ne : s ≠ t) (h : Augmenting c f s t k x) :
    ∃ d, Largest c f k x d ∧ 0 < d := by
  obtain ⟨i, hi, m⟩ := exists_min_image (range k) (fun i => room c f (x i) (x (i + 1)))
    ⟨0, mem_range.mpr (h.pos ne)⟩
  have p := (h.1.2.2 i (mem_range.mp hi)).2
  exact ⟨_, ⟨⟨p.le, fun j hj => m j (mem_range.mpr hj)⟩, fun e he => he.2 i (mem_range.mp hi)⟩, p⟩

omit [DecidableEq V] [Fintype V] in
lemma Largest.attained (ne : s ≠ t) (h : Augmenting c f s t k x) (l : Largest c f k x d) :
    ∃ i < k, d = room c f (x i) (x (i + 1)) := by
  obtain ⟨i, hi, m⟩ := exists_min_image (range k) (fun i => room c f (x i) (x (i + 1)))
    ⟨0, mem_range.mpr (h.pos ne)⟩
  have hi := mem_range.mp hi
  exact ⟨i, hi, le_antisymm (l.1.2 i hi)
    (l.2 ⟨(h.1.2.2 i hi).2.le, fun j hj => m j (mem_range.mpr hj)⟩)⟩

omit [DecidableEq V] [Fintype V] in
lemma Largest.pos (ne : s ≠ t) (h : Augmenting c f s t k x) (l : Largest c f k x d) : 0 < d := by
  obtain ⟨i, hi, e⟩ := l.attained ne h
  exact e ▸ (h.1.2.2 i hi).2

/-- Sending along an augmenting path gives a flow whose value is larger by the amount. -/
lemma send_flow (ne : s ≠ t) (hf : Feasible s t c f) (h : Augmenting c f s t k x) (h0 : 0 ≤ d)
    (hd : ∀ i < k, d ≤ room c f (x i) (x (i + 1))) :
    Feasible s t c (send f x d k) ∧ net (send f x d k) s = net f s + d := by
  refine ⟨⟨send_bounds hf.1 h0 h.2 hd, fun i a b => ?_⟩, ?_⟩
  · rw [send_net f d h.2, h.1.1, h.1.2.1, ite_eq_right a, ite_eq_right b, hf.2 i a b]
    ring
  · rw [send_net f d h.2, h.1.1, h.1.2.1, ite_eq_left rfl, ite_eq_right ne]
    ring

end Arche.Lessons.NetworkFlows.Network
