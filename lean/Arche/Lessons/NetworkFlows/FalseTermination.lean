import Arche.Lessons.NetworkFlows.EdmondsKarp

/-!
# Amounts that shrink like the golden ratio (comb.flows.false-termination.witness)

The points are `s = 0`, `v₁ = 1`, `v₂ = 2`, `v₃ = 3`, `v₄ = 4`, `t = 5`.
-/

namespace Arche.Lessons.NetworkFlows.FalseTermination
open Finset
open Arche.Lessons.Matchings.Flow (net cap Cut Bounds Feasible weak)
open Arche.Lessons.NetworkFlows.Network

/-- The number `r` with `r + r² = 1`. -/
noncomputable def r : ℝ := (√5 - 1) / 2

lemma r_sq : r + r ^ 2 = 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold r
  nlinarith

lemma r_bounds : 0.6 < r ∧ r < 0.65 := by
  have a : 2.2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b : √5 < 2.3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold r
  constructor <;> linarith

lemma r_pow (k : ℕ) : r ^ k - r ^ (k + 1) = r ^ (k + 2) := by
  have := r_sq
  linear_combination -(r ^ k) * this

/-- The capacities. -/
noncomputable def c : Fin 6 → Fin 6 → ℝ :=
  ![![0, 5, 5, 0, 5, 0], ![0, 0, 0, 0, 0, 5], ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 5],
    ![0, 0, 0, r, 0, 5], ![0, 0, 0, 0, 0, 0]]

lemma c_capacity : Capacity c := by
  have := r_bounds
  constructor
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [c]
    linarith
  · intro x
    fin_cases x <;> simp [c]

/-- The path through the points of a list. -/
def along (l : List (Fin 6)) (i : ℕ) : Fin 6 := l.getD i 5

def P0 := along [0, 2, 3, 5]
def P1 := along [0, 4, 3, 2, 1, 5]
def P2 := along [0, 2, 3, 4, 5]
def P3 := along [0, 1, 2, 3, 5]

section Sending
variable {f : Fin 6 → Fin 6 → ℝ} {k : ℕ} {x : ℕ → Fin 6} {d : ℝ}

/-- An amount that fits, and fits exactly somewhere, is the largest one. -/
lemma round_of (h0 : x 0 = 0) (hk : x k = 5) (inj : ∀ i ≤ k, ∀ j ≤ k, x i = x j → i = j)
    (hd : 0 < d) (fits : ∀ i < k, d ≤ room c f (x i) (x (i + 1)))
    (tight : ∃ i < k, room c f (x i) (x (i + 1)) = d) :
    Augmenting c f 0 5 k x ∧ Largest c f k x d := by
  refine ⟨⟨⟨h0, hk, fun i hi => ⟨fun e => ?_, hd.trans_le (fits i hi)⟩⟩,
    fun i hi j hj e => inj i hi j hj e⟩, ⟨hd.le, fits⟩, ?_⟩
  · have := inj i hi.le (i + 1) hi e
    omega
  · obtain ⟨i, hi, e⟩ := tight
    exact fun e' he' => e ▸ he'.2 i hi

lemma fwd (inj : Set.InjOn x (Set.Iic k)) (i j : Fin 6) (h : ∃ m < k, i = x m ∧ j = x (m + 1))
    (h' : ¬ ∃ m < k, j = x m ∧ i = x (m + 1)) :
    room c (send f x d k) i j = room c f i j - d := by
  rw [send_room c f d inj, ite_eq_left h, ite_eq_right h', add_zero]

lemma bwd (inj : Set.InjOn x (Set.Iic k)) (i j : Fin 6) (h : ∃ m < k, j = x m ∧ i = x (m + 1))
    (h' : ¬ ∃ m < k, i = x m ∧ j = x (m + 1)) :
    room c (send f x d k) i j = room c f i j + d := by
  rw [send_room c f d inj, ite_eq_left h, ite_eq_right h', sub_zero]

lemma same (inj : Set.InjOn x (Set.Iic k)) (i j : Fin 6) (h : ¬ ∃ m < k, i = x m ∧ j = x (m + 1))
    (h' : ¬ ∃ m < k, j = x m ∧ i = x (m + 1)) :
    room c (send f x d k) i j = room c f i j := by
  rw [send_room c f d inj, ite_eq_right h, ite_eq_right h', sub_zero, add_zero]

end Sending

/-- The rooms `e1`, `e2`, `e3` of the three small steps, and the value `v`. The large steps have
lost at most what was sent altogether. -/
structure State (f : Fin 6 → Fin 6 → ℝ) (e1 e2 e3 v : ℝ) : Prop where
  flow : Feasible 0 5 c f
  h1 : room c f 2 1 = e1
  h2 : room c f 4 3 = e2
  h3 : room c f 2 3 = e3
  val : net f 0 = v
  large : ∀ p ∈ [((0 : Fin 6), (1 : Fin 6)), (0, 2), (0, 4), (1, 5), (3, 5), (4, 5)],
    5 - v ≤ room c f p.1 p.2

section Rounds
variable {f : Fin 6 → Fin 6 → ℝ} {e1 e2 e3 v d : ℝ}

/-- For a small step used backwards the room is its capacity minus its room forwards. -/
lemma State.back (st : State f e1 e2 e3 v) :
    room c f 1 2 = 1 - e1 ∧ room c f 3 4 = r - e2 ∧ room c f 3 2 = 1 - e3 := by
  have a := room_add c f 2 1
  have b := room_add c f 4 3
  have d := room_add c f 2 3
  rw [st.h1, show c 2 1 + c 1 2 = 1 by simp [c]] at a
  rw [st.h2, show c 4 3 + c 3 4 = r by simp [c]] at b
  rw [st.h3, show c 2 3 + c 3 2 = 1 by simp [c]] at d
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma State.next (st : State f e1 e2 e3 v) {k : ℕ} {x : ℕ → Fin 6} {e1' e2' e3' : ℝ}
    (h : Augmenting c f 0 5 k x ∧ Largest c f k x d)
    (a : room c (send f x d k) 2 1 = e1') (b : room c (send f x d k) 4 3 = e2')
    (g : room c (send f x d k) 2 3 = e3') : State (send f x d k) e1' e2' e3' (v + d) := by
  obtain ⟨fl, e⟩ := send_flow (by decide) st.flow h.1 h.2.1.1 h.2.1.2
  refine ⟨fl, a, b, g, by rw [e, st.val], fun p hp => ?_⟩
  have l := st.large p hp
  have d0 := h.2.1.1
  rw [send_room c f d h.1.2]
  split_ifs <;> linarith

lemma round0 (st : State f e1 e2 e3 v) (hd : 0 < d) (l : d ≤ 5 - v) (e : e3 = d) :
    (Augmenting c f 0 5 3 P0 ∧ Largest c f 3 P0 d) ∧
      State (send f P0 d 3) e1 e2 (e3 - d) (v + d) := by
  have h : Augmenting c f 0 5 3 P0 ∧ Largest c f 3 P0 d := by
    refine round_of rfl rfl (by decide) hd ?_ ⟨1, by decide, st.h3.trans e⟩
    intro i hi
    interval_cases i
    · exact l.trans (st.large (0, 2) (by simp))
    · exact (st.h3.trans e).ge
    · exact l.trans (st.large (3, 5) (by simp))
  refine ⟨h, st.next h ?_ ?_ ?_⟩
  · rw [same h.1.2 2 1 (by decide) (by decide), st.h1]
  · rw [same h.1.2 4 3 (by decide) (by decide), st.h2]
  · rw [fwd h.1.2 2 3 (by decide) (by decide), st.h3]

/-- `P1` uses `e2` and `e1` forwards and `e3` backwards. -/
lemma round1 (st : State f e1 e2 e3 v) (hd : 0 < d) (l : d ≤ 5 - v) (a : d ≤ e1) (b : d ≤ e2)
    (g : d ≤ 1 - e3) (e : e1 = d ∨ e2 = d) :
    (Augmenting c f 0 5 5 P1 ∧ Largest c f 5 P1 d) ∧
      State (send f P1 d 5) (e1 - d) (e2 - d) (e3 + d) (v + d) := by
  have h : Augmenting c f 0 5 5 P1 ∧ Largest c f 5 P1 d := by
    refine round_of rfl rfl (by decide) hd ?_ ?_
    · intro i hi
      interval_cases i
      · exact l.trans (st.large (0, 4) (by simp))
      · exact b.trans st.h2.ge
      · exact g.trans st.back.2.2.ge
      · exact a.trans st.h1.ge
      · exact l.trans (st.large (1, 5) (by simp))
    · rcases e with e | e
      · exact ⟨3, by decide, st.h1.trans e⟩
      · exact ⟨1, by decide, st.h2.trans e⟩
  refine ⟨h, st.next h ?_ ?_ ?_⟩
  · rw [fwd h.1.2 2 1 (by decide) (by decide), st.h1]
  · rw [fwd h.1.2 4 3 (by decide) (by decide), st.h2]
  · rw [bwd h.1.2 2 3 (by decide) (by decide), st.h3]

/-- `P2` uses `e3` forwards and `e2` backwards. -/
lemma round2 (st : State f e1 e2 e3 v) (hd : 0 < d) (l : d ≤ 5 - v) (b : d ≤ r - e2)
    (e : e3 = d) :
    (Augmenting c f 0 5 4 P2 ∧ Largest c f 4 P2 d) ∧
      State (send f P2 d 4) e1 (e2 + d) (e3 - d) (v + d) := by
  have h : Augmenting c f 0 5 4 P2 ∧ Largest c f 4 P2 d := by
    refine round_of rfl rfl (by decide) hd ?_ ⟨1, by decide, st.h3.trans e⟩
    intro i hi
    interval_cases i
    · exact l.trans (st.large (0, 2) (by simp))
    · exact (st.h3.trans e).ge
    · exact b.trans st.back.2.1.ge
    · exact l.trans (st.large (4, 5) (by simp))
  refine ⟨h, st.next h ?_ ?_ ?_⟩
  · rw [same h.1.2 2 1 (by decide) (by decide), st.h1]
  · rw [bwd h.1.2 4 3 (by decide) (by decide), st.h2]
  · rw [fwd h.1.2 2 3 (by decide) (by decide), st.h3]

/-- `P3` uses `e3` forwards and `e1` backwards. -/
lemma round3 (st : State f e1 e2 e3 v) (hd : 0 < d) (l : d ≤ 5 - v) (a : d ≤ 1 - e1)
    (e : e3 = d) :
    (Augmenting c f 0 5 4 P3 ∧ Largest c f 4 P3 d) ∧
      State (send f P3 d 4) (e1 + d) e2 (e3 - d) (v + d) := by
  have h : Augmenting c f 0 5 4 P3 ∧ Largest c f 4 P3 d := by
    refine round_of rfl rfl (by decide) hd ?_ ⟨2, by decide, st.h3.trans e⟩
    intro i hi
    interval_cases i
    · exact l.trans (st.large (0, 1) (by simp))
    · exact a.trans st.back.1.ge
    · exact (st.h3.trans e).ge
    · exact l.trans (st.large (3, 5) (by simp))
  refine ⟨h, st.next h ?_ ?_ ?_⟩
  · rw [bwd h.1.2 2 1 (by decide) (by decide), st.h1]
  · rw [same h.1.2 4 3 (by decide) (by decide), st.h2]
  · rw [fwd h.1.2 2 3 (by decide) (by decide), st.h3]

end Rounds

/-- The path of each round: first `P0`, then `P1, P2, P1, P3` again and again. -/
def path : ℕ → ℕ × (ℕ → Fin 6)
  | 0 => (3, P0)
  | i + 1 => if i % 4 = 0 then (5, P1) else if i % 4 = 1 then (4, P2)
      else if i % 4 = 2 then (5, P1) else (4, P3)

/-- The amount of each round: 1, r, r, r², r², r³, r³, …. -/
noncomputable def amount : ℕ → ℝ
  | 0 => 1
  | i + 1 => r ^ (i / 2 + 1)

/-- The sequence of flows. -/
noncomputable def F : ℕ → Fin 6 → Fin 6 → ℝ
  | 0 => 0
  | i + 1 => send (F i) (path i).2 (amount i) (path i).1

/-- What was sent before the state `(r ^ n, r ^ (n + 1), 0)`. -/
noncomputable def total (n : ℕ) : ℝ := 1 + 2 * ∑ i ∈ range n, r ^ (i + 1)

lemma total_eq (n : ℕ) : total n = 1 + 2 * (1 + r) * (1 - r ^ n) := by
  have h := r_sq
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have : total (n + 1) = total n + 2 * r ^ (n + 1) := by
      simp only [total, sum_range_succ]
      ring
    rw [this, ih]
    linear_combination 2 * r ^ n * h

lemma total_lt (n : ℕ) : total n < 2 + √5 := by
  have := r_bounds
  have e : 2 + √5 = 1 + 2 * (1 + r) := by unfold r; ring
  have : 0 < r ^ n := pow_pos (by linarith) n
  rw [total_eq, e]
  nlinarith

lemma bound_lt : 2 + √5 < 4.3 := by
  have := r_bounds
  have a : √5 < 2.3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- The table: from the state `(r ^ k, r ^ (k + 1), 0)` with `k = 2 q` the four rounds with the
amounts `r ^ (k + 1), r ^ (k + 1), r ^ (k + 2), r ^ (k + 2)` lead to the state for `k + 2`. -/
lemma four (q : ℕ) (st : State (F (4 * q + 1)) (r ^ (2 * q)) (r ^ (2 * q + 1)) 0 (total (2 * q))) :
    (∀ i, 4 * q + 1 ≤ i → i < 4 * q + 5 →
      (Augmenting c (F i) 0 5 (path i).1 (path i).2 ∧
        Largest c (F i) (path i).1 (path i).2 (amount i)) ∧ net (F i) 0 < 2 + √5) ∧
    State (F (4 * q + 2)) (r ^ (2 * q + 2)) 0 (r ^ (2 * q + 1)) (total (2 * q) + r ^ (2 * q + 1)) ∧
    State (F (4 * q + 3)) (r ^ (2 * q + 2)) (r ^ (2 * q + 1)) 0 (total (2 * q + 1)) ∧
    State (F (4 * q + 4)) 0 (r ^ (2 * q + 3)) (r ^ (2 * q + 2))
      (total (2 * q + 1) + r ^ (2 * q + 2)) ∧
    State (F (4 * q + 5)) (r ^ (2 * q + 2)) (r ^ (2 * q + 3)) 0 (total (2 * q + 2)) := by
  obtain ⟨lo, hi⟩ := r_bounds
  have p1 := r_pow (2 * q)
  have p2 := r_pow (2 * q + 1)
  have u1 : r ^ (2 * q + 1) ≤ r := by
    simpa using pow_le_pow_of_le_one (by linarith) (by linarith : r ≤ 1)
      (show 1 ≤ 2 * q + 1 by omega)
  have pos : ∀ n, 0 < r ^ n := fun n => pow_pos (by linarith) n
  have q0 := pos (2 * q)
  have q1 := pos (2 * q + 1)
  have q2 := pos (2 * q + 2)
  have q3 := pos (2 * q + 3)
  have t1 : total (2 * q + 1) = total (2 * q) + 2 * r ^ (2 * q + 1) := by
    simp only [total, sum_range_succ]
    ring
  have t2 : total (2 * q + 2) = total (2 * q + 1) + 2 * r ^ (2 * q + 2) := by
    simp only [total, sum_range_succ]
    ring
  have l0 := total_lt (2 * q)
  have l1 := total_lt (2 * q + 1)
  have l2 := total_lt (2 * q + 2)
  have small := bound_lt
  have F1 : F (4 * q + 2) = send (F (4 * q + 1)) P1 (r ^ (2 * q + 1)) 5 := by
    rw [F, amount, path, ite_eq_left (by omega), show 4 * q / 2 + 1 = 2 * q + 1 by omega]
  have F2 : F (4 * q + 3) = send (F (4 * q + 2)) P2 (r ^ (2 * q + 1)) 4 := by
    rw [F, amount, path, ite_eq_right (by omega), ite_eq_left (by omega),
      show (4 * q + 1) / 2 + 1 = 2 * q + 1 by omega]
  have F3 : F (4 * q + 4) = send (F (4 * q + 3)) P1 (r ^ (2 * q + 2)) 5 := by
    rw [F, amount, path, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (4 * q + 2) / 2 + 1 = 2 * q + 2 by omega]
  have F4 : F (4 * q + 5) = send (F (4 * q + 4)) P3 (r ^ (2 * q + 2)) 4 := by
    rw [F, amount, path, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (4 * q + 3) / 2 + 1 = 2 * q + 2 by omega]
  obtain ⟨h1, s1⟩ := round1 st q1 (by linarith) (by linarith) le_rfl (by linarith) (.inr rfl)
  rw [← F1, p1, sub_self, zero_add] at s1
  obtain ⟨h2, s2⟩ := round2 s1 q1 (by linarith) (by linarith) rfl
  rw [← F2, sub_self, zero_add, show total (2 * q) + r ^ (2 * q + 1) + r ^ (2 * q + 1)
    = total (2 * q + 1) by rw [t1]; ring] at s2
  obtain ⟨h3, s3⟩ := round1 s2 q2 (by linarith) le_rfl (by linarith) (by linarith) (.inl rfl)
  rw [← F3, p2, sub_self, zero_add] at s3
  obtain ⟨h4, s4⟩ := round3 s3 q2 (by linarith) (by linarith) rfl
  rw [← F4, sub_self, zero_add, show total (2 * q + 1) + r ^ (2 * q + 2) + r ^ (2 * q + 2)
    = total (2 * q + 2) by rw [t2]; ring] at s4
  refine ⟨fun i a b => ?_, s1, s2, s3, s4⟩
  obtain rfl | rfl | rfl | rfl : i = 4 * q + 1 ∨ i = 4 * q + 2 ∨ i = 4 * q + 3 ∨ i = 4 * q + 4 := by
    omega
  · rw [st.val, amount, path, ite_eq_left (by omega), show 4 * q / 2 + 1 = 2 * q + 1 by omega]
    exact ⟨h1, l0⟩
  · rw [s1.val, amount, path, ite_eq_right (by omega), ite_eq_left (by omega),
      show (4 * q + 1) / 2 + 1 = 2 * q + 1 by omega]
    exact ⟨h2, by linarith⟩
  · rw [s2.val, amount, path, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show (4 * q + 2) / 2 + 1 = 2 * q + 2 by omega]
    exact ⟨h3, l1⟩
  · rw [s3.val, amount, path, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show (4 * q + 3) / 2 + 1 = 2 * q + 2 by omega]
    exact ⟨h4, by linarith⟩

/-- The first round, and the state for `k = 0`. -/
lemma first : (Augmenting c (F 0) 0 5 3 P0 ∧ Largest c (F 0) 3 P0 1) ∧
    State (F 1) (r ^ 0) (r ^ 1) 0 (total 0) := by
  have st : State (F 0) 1 r 1 0 := by
    refine ⟨⟨fun i j => ⟨le_rfl, c_capacity.1 i j⟩, by simp [net, F]⟩, by simp [room, F, c],
      by simp [room, F, c], by simp [room, F, c], by simp [net, F], ?_⟩
    simp [room, F, c]
  obtain ⟨h, s⟩ := round0 st one_pos (by norm_num) rfl
  refine ⟨h, ?_⟩
  have s : State (F 1) 1 r (1 - 1) (0 + 1) := s
  simpa [total] using s

lemma states (q : ℕ) :
    State (F (4 * q + 1)) (r ^ (2 * q)) (r ^ (2 * q + 1)) 0 (total (2 * q)) := by
  induction q with
  | zero => exact first.2
  | succ q ih => exact (four q ih).2.2.2.2

lemma all_rounds (i : ℕ) : (Augmenting c (F i) 0 5 (path i).1 (path i).2 ∧
    Largest c (F i) (path i).1 (path i).2 (amount i)) ∧ net (F i) 0 < 2 + √5 := by
  rcases i with _ | i
  · refine ⟨first.1, ?_⟩
    simp [net, F]
    positivity
  · exact (four (i / 4) (states _)).1 (i + 1) (by omega) (by omega)

/-- The largest value is 11. -/
lemma largest : ∃ g, Feasible 0 5 c g ∧ net g 0 = 11 ∧
    ∀ h, Feasible 0 5 c h → net h 0 ≤ 11 := by
  have := r_bounds
  refine ⟨![![0, 5, 1, 0, 5, 0], ![0, 0, 0, 0, 0, 5], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 5], ![0, 0, 0, 0, 0, 0]], ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [c]
    linarith
  · intro x a b
    fin_cases x <;> simp [net, Fin.sum_univ_succ] at a b ⊢
  · simp [net, Fin.sum_univ_succ]
    norm_num
  · intro h hh
    refine (weak hh (S := {0, 1, 2}) ⟨by decide, by decide⟩).trans (le_of_eq ?_)
    rw [cap, show ({0, 1, 2} : Finset (Fin 6))ᶜ = {3, 4, 5} by decide]
    simp [c]
    norm_num

/-- The refuted claim: from the flow 0 the process ends, whatever paths are chosen. -/
def Claim := ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V → V → ℝ) (s t : V), Capacity c →
  s ≠ t → ¬ ∃ F : ℕ → V → V → ℝ, F 0 = 0 ∧ ∀ i, Round c s t (F i) (F (i + 1))

/-- What is true, first part: for integer capacities the process ends for every choice of paths. -/
theorem integers {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ} {s t : V}
    (hc : Capacity c) (ne : s ≠ t) (int : ∀ x y, ∃ n : ℤ, c x y = n) :
    ¬ ∃ F : ℕ → V → V → ℝ, F 0 = 0 ∧ ∀ i, Round c s t (F i) (F (i + 1)) := by
  rintro ⟨F, h0, h⟩
  have inv : ∀ i : ℕ, Feasible s t c (F i) ∧ (∀ x y, ∃ n : ℤ, room c (F i) x y = n) ∧
      (i : ℝ) ≤ net (F i) s := by
    intro i
    induction i with
    | zero =>
      rw [h0]
      exact ⟨⟨fun i j => ⟨le_rfl, hc.1 i j⟩, by simp [net]⟩, by simpa [room] using int,
        by simp [net]⟩
    | succ i ih =>
      obtain ⟨fl, ints, v⟩ := ih
      obtain ⟨k, x, d, p, l, e⟩ := h i
      obtain ⟨j, hj, dj⟩ := l.attained ne p
      obtain ⟨n, hn⟩ := ints (x j) (x (j + 1))
      have dn : d = n := dj.trans hn
      have one : (1 : ℝ) ≤ d := by
        have := l.pos ne p
        rw [dn] at this ⊢
        exact_mod_cast this
      obtain ⟨fl', v'⟩ := send_flow ne fl p l.1.1 l.1.2
      rw [e]
      refine ⟨fl', fun a b => ?_, by rw [v']; push_cast; linarith⟩
      obtain ⟨m, hm⟩ := ints a b
      rw [send_room c (F i) d p.2, hm, dn]
      split_ifs
      · exact ⟨m - n + n, by push_cast; ring⟩
      · exact ⟨m - n, by push_cast; ring⟩
      · exact ⟨m + n, by push_cast; ring⟩
      · exact ⟨m, by ring⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (cap c {s})
  have := (inv n).2.2
  have := weak (inv n).1 (S := {s}) ⟨by simp, by simpa using ne.symm⟩
  linarith

/-- What is true, second part: with shortest paths the process ends, by comb.flows.edmonds-karp. -/
theorem shortest {V : Type*} [Fintype V] [DecidableEq V] {c : V → V → ℝ} {s t : V}
    (hc : Capacity c) (ne : s ≠ t) :
    ¬ ∃ F : ℕ → V → V → ℝ, F 0 = 0 ∧
      ∀ i, ∃ k x d, EdmondsKarp.Step c s t (F i) (F (i + 1)) k x d := by
  rintro ⟨F, h0, h⟩
  have zero : Feasible s t c 0 := ⟨fun i j => ⟨le_rfl, hc.1 i j⟩, by simp [net]⟩
  exact absurd ((EdmondsKarp.certificate ne zero).1 _ F ⟨h0, fun i _ => h i⟩)
    (Nat.not_succ_le_self _)

/-- comb.flows.false-termination.witness. The sequence `F` begins with the flow 0, and each flow
comes from the one before by sending the largest possible amount along an augmenting path; the small
steps have the rooms `(r ^ k, r ^ (k + 1), 0)` after each group of four rounds. All values stay
below `2 + √5 < 4.3`, while the largest value of a flow is 11. So the claim is false.
The last two parts are what is true: the process ends for integer capacities, and it ends if shortest
paths are chosen. -/
theorem certificate :
    F 0 = 0 ∧ (∀ i, Round c 0 5 (F i) (F (i + 1))) ∧
    (∀ q, room c (F (4 * q + 1)) 2 1 = r ^ (2 * q) ∧ room c (F (4 * q + 1)) 4 3 = r ^ (2 * q + 1) ∧
      room c (F (4 * q + 1)) 2 3 = 0) ∧
    (∀ i, net (F i) 0 < 2 + √5) ∧ 2 + √5 < 4.3 ∧
    (∃ g, Feasible 0 5 c g ∧ net g 0 = 11 ∧ ∀ h, Feasible 0 5 c h → net h 0 ≤ 11) ∧
    ¬ Claim ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (c : V → V → ℝ) (s t : V), Capacity c → s ≠ t →
      ((∀ x y, ∃ n : ℤ, c x y = n) →
        ¬ ∃ F : ℕ → V → V → ℝ, F 0 = 0 ∧ ∀ i, Round c s t (F i) (F (i + 1))) ∧
      ¬ ∃ F : ℕ → V → V → ℝ, F 0 = 0 ∧
        ∀ i, ∃ k x d, EdmondsKarp.Step c s t (F i) (F (i + 1)) k x d := by
  have rounds : ∀ i, Round c 0 5 (F i) (F (i + 1)) := fun i =>
    ⟨_, _, _, (all_rounds i).1.1, (all_rounds i).1.2, rfl⟩
  exact ⟨rfl, rounds, fun q => ⟨(states q).h1, (states q).h2, (states q).h3⟩,
    fun i => (all_rounds i).2, bound_lt, largest,
    fun claim => claim (Fin 6) c 0 5 c_capacity (by decide) ⟨F, rfl, rounds⟩,
    fun V _ _ c s t hc ne => ⟨integers hc ne, shortest hc ne⟩⟩

end Arche.Lessons.NetworkFlows.FalseTermination
