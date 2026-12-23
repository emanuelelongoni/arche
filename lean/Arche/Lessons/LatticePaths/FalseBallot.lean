import Arche.Lessons.LatticePaths.Barriers

namespace Arche.Lessons.LatticePaths.FalseBallot
open Finset Barriers
open scoped Classical
noncomputable section

/-- The orders of counting `n` votes, `a` for `A` (written `+1`) and `b` for `B` (written `-1`). -/
def orders (n a b : ℕ) : Finset (Steps n) :=
  {l | l.toList.count 1 = a ∧ l.toList.count (-1) = b}

/-- `A` is never behind during the counting. -/
def NeverBehind (l : List ℤˣ) : Prop :=
  ∀ k ≤ l.length, (l.take k).count (-1) ≤ (l.take k).count 1

/-- `A` is strictly ahead after every vote. -/
def AlwaysAhead (l : List ℤˣ) : Prop :=
  ∀ k ≤ l.length, 0 < k → (l.take k).count (-1) < (l.take k).count 1

/-- The probability of the event `E` if all orders of counting are equally likely. -/
def prob (a b : ℕ) (E : List ℤˣ → Prop) : ℚ :=
  #{l ∈ orders (a+b) a b | E l.toList} / #(orders (a+b) a b)

lemma lead (l : List ℤˣ) :
    (l.map ((↑) : ℤˣ → ℤ)).sum = (l.count 1 : ℤ) - l.count (-1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases Int.units_eq_one_or x with rfl | rfl
    · simp [ih]; ring
    · simp [ih]; ring

lemma counts (l : List ℤˣ) : l.count 1 + l.count (-1) = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases Int.units_eq_one_or x with rfl | rfl <;> simp <;> omega

lemma mem_orders {a b : ℕ} (l : Steps (a+b)) :
    l ∈ orders (a+b) a b ↔ finish 1 l.toList = (a:ℤ)-b+1 := by
  have h := counts l.toList
  rw [l.toList_length] at h
  simp only [orders, mem_filter, mem_univ, true_and, finish, place, List.take_length, lead]
  omega

/-- A path from a positive place that does not touch zero stays positive. -/
lemma positive {c : ℤ} (hc : 0 < c) (l : List ℤˣ) :
    (∀ k ≤ l.length, place c l k ≠ 0) ↔ ∀ k ≤ l.length, 0 < place c l k := by
  refine ⟨fun h k hk => ?_, fun h k hk => (h k hk).ne'⟩
  by_contra w
  have e : finish c (l.take k) = place c l k := by
    rw [finish, place, List.take_length, place]
  obtain ⟨j, hj, z⟩ := crosses (l := l.take k) hc (by have := h k hk; omega)
  rw [List.length_take] at hj
  refine h j (by omega) ?_
  simpa [place, List.take_take, show min j k = j by omega] using z

/-- Never behind: the path from `0` does not reach `-1`. Shifted by one, the path from `1`
does not touch `0`. -/
lemma never_iff (l : List ℤˣ) : NeverBehind l ↔ ∀ k ≤ l.length, place 1 l k ≠ 0 := by
  rw [positive one_pos]
  refine forall₂_congr fun k _ => ?_
  rw [place, lead]
  omega

lemma orders_card (a b : ℕ) : #(orders (a+b) a b) = (a+b).choose a := by
  have : orders (a+b) a b = ({l | finish 1 l.toList = (a:ℤ)-b+1} : Finset (Steps (a+b))) := by
    ext l; rw [mem_orders]; simp
  rw [this, card_free, closedForm, ite_eq_left]
  · congr 1; push_cast; omega
  · rw [Int.even_iff, abs_le]; push_cast; omega

/-- The number of the orders in which `A` is never behind. -/
theorem never_card {a b : ℕ} (h : b ≤ a) :
    (#{l ∈ orders (a+b) a b | NeverBehind l.toList} : ℤ) =
      (a+b).choose a - (a+b).choose (a+1) := by
  have e : ({l ∈ orders (a+b) a b | NeverBehind l.toList} : Finset _) =
      ({l | finish 1 l.toList = (a:ℤ)-b+1 ∧ ∀ k ≤ a+b, place 1 l.toList k ≠ 0} :
        Finset (Steps (a+b))) := by
    ext l
    rw [mem_filter, mem_orders, never_iff, l.toList_length]
    simp
  rw [e, oneWall (a+b) one_pos (by omega), closedForm, closedForm, ite_eq_left]
  swap
  · rw [Int.even_iff, abs_le]; push_cast; omega
  congr 2
  · congr 1; push_cast; omega
  · split_ifs with c
    · congr 1; push_cast; omega
    · rw [Int.even_iff, abs_le] at c
      push_cast at c
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- What is true: the probability that `A` is never behind. -/
theorem never_prob {a b : ℕ} (h : b ≤ a) : prob a b NeverBehind = ((a:ℚ)-b+1)/(a+1) := by
  have pos : (0:ℚ) < (a+b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have ratio : (((a+b).choose (a+1) : ℕ) : ℚ)*(a+1) = (a+b).choose a * b := by
    have := Nat.choose_succ_right_eq (a+b) a
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have c : (#{l ∈ orders (a+b) a b | NeverBehind l.toList} : ℚ) =
      (a+b).choose a - (a+b).choose (a+1) := by exact_mod_cast never_card h
  rw [prob, orders_card, c, div_eq_div_iff pos.ne' (by positivity)]
  linear_combination -ratio

/-- `A` is always strictly ahead if and only if the first vote is for `A` and `A` is never behind
in the counting of the others. -/
lemma ahead_cons (x : ℤˣ) (l : List ℤˣ) :
    AlwaysAhead (x :: l) ↔ x = 1 ∧ NeverBehind l := by
  constructor
  · intro h
    have hx : x = 1 := by
      rcases Int.units_eq_one_or x with rfl | rfl
      · rfl
      · have := h 1 (by simp) one_pos
        simp at this
    subst hx
    refine ⟨rfl, fun k hk => ?_⟩
    have := h (k+1) (by simpa using hk) k.succ_pos
    simpa [List.count_cons, Nat.lt_succ_iff] using this
  · rintro ⟨rfl, h⟩ (_|k) hk pos
    · omega
    have := h k (by simpa using hk)
    simpa [List.count_cons, Nat.lt_succ_iff] using this

lemma ahead_card (n a b : ℕ) :
    #{l ∈ orders (n+1) (a+1) b | AlwaysAhead l.toList} =
      #{l ∈ orders n a b | NeverBehind l.toList} := by
  symm
  refine card_bij (fun l _ => 1 ::ᵥ l) ?_ ?_ ?_
  · intro l hl
    simp only [orders, mem_filter, mem_univ, true_and, List.Vector.toList_cons, ahead_cons] at hl ⊢
    simpa [List.count_cons] using hl
  · intro l _ l' _ e
    simpa using congrArg List.Vector.tail e
  · intro l hl
    obtain ⟨x, l, rfl⟩ := l.exists_eq_cons
    simp only [orders, mem_filter, mem_univ, true_and, List.Vector.toList_cons, ahead_cons] at hl
    obtain ⟨hl, rfl, h⟩ := hl
    refine ⟨l, ?_, rfl⟩
    simp only [orders, mem_filter, mem_univ, true_and]
    exact ⟨by simpa [List.count_cons] using hl, h⟩

/-- The strict probability, from the first vote and the probability of never being behind. -/
theorem ahead_prob {a b : ℕ} (h : b ≤ a) (pos : 0 < a+b) :
    prob a b AlwaysAhead = ((a:ℚ)-b)/(a+b) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
  -- The number of the good orders of the other votes.
  have c : (#{l ∈ orders (a+b) a b | NeverBehind l.toList} : ℚ) =
      (a+b).choose a * (((a:ℚ)-b+1)/(a+1)) := by
    by_cases t : b ≤ a
    · have p : (0:ℚ) < (a+b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
      rw [← never_prob t, prob, orders_card]
      field_simp
    · -- For `b = a+1` the candidate `A` is behind at the end, and the formula gives zero.
      obtain rfl : b = a+1 := by omega
      rw [show (a:ℚ)-((a+1:ℕ):ℚ)+1 = 0 by push_cast; ring, zero_div, mul_zero, Nat.cast_eq_zero,
        card_eq_zero, filter_eq_empty_iff]
      intro l hl w
      have := w _ le_rfl
      rw [List.take_length] at this
      simp only [orders, mem_filter, mem_univ, true_and] at hl
      omega
  have first : ((a+b+1).choose (a+1) : ℚ)*(a+1) = (a+b+1)*(a+b).choose a := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (a+b) a).symm
  have p : (0:ℚ) < (a+b+1).choose (a+1) := by exact_mod_cast Nat.choose_pos (by omega)
  have p' : (0:ℚ) < (a:ℚ)+b+1 := by positivity
  rw [prob, orders_card, show a+1+b = a+b+1 by omega, ahead_card, c]
  push_cast
  rw [show (a:ℚ)+1+b = a+b+1 by ring]
  field_simp
  linear_combination -((a:ℚ)-b+1) * first

/-- The two orders for one vote each. `A` is never behind exactly in the first one. -/
lemma oneEach (l : Steps 2) : l ∈ orders 2 1 1 ↔ l.toList = [1, -1] ∨ l.toList = [-1, 1] := by
  revert l
  unfold orders
  simp only [mem_filter, mem_univ, true_and]
  decide

/-- comb.paths.false-ballot.witness. For `a = b = 1` the two orders are `AB` and `BA`, `A` is never
behind exactly in the first one, and the probability is `1/2`, while the formula of the claim
gives `0`. So the claim is false. The probability that `A` is never behind is `(a-b+1)/(a+1)`,
and the probability that `A` is always strictly ahead is `(a-b)/(a+b)`. -/
theorem witness :
    (∀ l : Steps 2, l ∈ orders 2 1 1 ↔ l.toList = [1, -1] ∨ l.toList = [-1, 1]) ∧
    NeverBehind [1, -1] ∧ ¬ NeverBehind [-1, 1] ∧
    prob 1 1 NeverBehind = 1/2 ∧ (((1:ℕ):ℚ)-(1:ℕ))/((1:ℕ)+(1:ℕ)) = 0 ∧
    (¬ ∀ a b : ℕ, b ≤ a → 0 < a+b → prob a b NeverBehind = ((a:ℚ)-b)/(a+b)) ∧
    (∀ a b : ℕ, b ≤ a →
      (#{l ∈ orders (a+b) a b | NeverBehind l.toList} : ℤ) =
        (a+b).choose a - (a+b).choose (a+1) ∧
      prob a b NeverBehind = ((a:ℚ)-b+1)/(a+1)) ∧
    (∀ a b : ℕ, b ≤ a → 0 < a+b → prob a b AlwaysAhead = ((a:ℚ)-b)/(a+b)) := by
  have good : NeverBehind [1, -1] := by unfold NeverBehind; decide
  have bad : ¬ NeverBehind [-1, 1] := by unfold NeverBehind; decide
  have half : prob 1 1 NeverBehind = 1/2 := by
    have o : orders 2 1 1 = {1 ::ᵥ (-1) ::ᵥ .nil, (-1) ::ᵥ 1 ::ᵥ .nil} := by
      ext l
      rw [oneEach, mem_insert, mem_singleton]
      exact or_congr ⟨fun h => List.Vector.toList_injective h, fun h => h ▸ rfl⟩
        ⟨fun h => List.Vector.toList_injective h, fun h => h ▸ rfl⟩
    have f : ({l ∈ orders 2 1 1 | NeverBehind l.toList} : Finset _) = {1 ::ᵥ (-1) ::ᵥ .nil} := by
      rw [o, filter_insert, ite_eq_left (by exact good), filter_singleton,
        ite_eq_right (by exact bad)]
      rfl
    unfold prob
    rw [show 1+1 = 2 from rfl, f, o, card_singleton, card_pair (by decide)]
    norm_num
  refine ⟨oneEach, good, bad, half, by norm_num, fun h => ?_,
    fun a b h => ⟨never_card h, never_prob h⟩, fun a b h p => ahead_prob h p⟩
  have := h 1 1 le_rfl (by omega)
  rw [half] at this
  norm_num at this

end
end Arche.Lessons.LatticePaths.FalseBallot
