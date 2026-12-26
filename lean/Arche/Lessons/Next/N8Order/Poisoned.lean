import Arche.Lessons.Next.N8Order.NoMultiples
import Mathlib.Tactic

/-!
# Whoever says 1 has lost

The game of `NoMultiples`, with the additional rule that whoever says `1` has lost. The player `0`
makes the moves number `0, 2, 4, …`, the player `1` the moves number `1, 3, 5, …`.
-/

namespace Arche.Lessons.Next.N8Order.Poisoned

open NoMultiples

/-! ### The game -/

/-- The numbers named before the move number `n`, in their order. -/
def hist (x : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map x

/-- The first `n` moves of `x` keep the rule, nobody has said `1` in them, and the player `p` has
played by the strategy `s`: a rule that names a number after each history. -/
def Running (A : Set ℕ) (p : ℕ) (s : List ℕ → ℕ) (x : ℕ → ℕ) (n : ℕ) : Prop :=
  Legal A x n ∧ (∀ k < n, x k ≠ 1) ∧ ∀ k < n, k % 2 = p → x k = s (hist x k)

/-- `s` is a winning strategy of the player `p` for the game with the numbers in `A`. First, when
it is the turn of `p`, the number named by `s` is allowed. Secondly, let `x` be a play in which, as
long as `1` has not been said, both players keep the rule and `p` plays by `s`. Then `1` is said
after finitely many moves, and the first one to say it is the other player. -/
structure Winning (A : Set ℕ) (p : ℕ) (s : List ℕ → ℕ) : Prop where
  answers : ∀ x n, n % 2 = p → Running A p s x n →
    s (hist x n) ∈ A ∧ Allowed (named x n) (s (hist x n))
  wins : ∀ x : ℕ → ℕ,
    (∀ n, (∀ k < n, x k ≠ 1) →
      (x n ∈ A ∧ Allowed (named x n) (x n)) ∧ (n % 2 = p → x n = s (hist x n))) →
    ∃ N, N % 2 ≠ p ∧ x N = 1 ∧ ∀ k < N, x k ≠ 1

theorem hist_succ (x : ℕ → ℕ) (n : ℕ) : hist x (n + 1) = hist x n ++ [x n] := by
  simp [hist, List.range_succ]

/-- The two players do not both have a winning strategy. -/
theorem not_both {A : Set ℕ} {s t : List ℕ → ℕ} (hs : Winning A 0 s) (ht : Winning A 1 t) :
    False := by
  -- the play in which both use their strategies
  let u : List ℕ → ℕ := fun l => if l.length % 2 = 0 then s l else t l
  let h : ℕ → List ℕ := fun n => Nat.rec [] (fun _ l => l ++ [u l]) n
  let x : ℕ → ℕ := fun n => u (h n)
  have hh : ∀ n, hist x n = h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hist_succ, ih]
  have hlen : ∀ n, (h n).length = n := fun n => by rw [← hh]; simp [hist]
  have hx0 : ∀ n, n % 2 = 0 → x n = s (hist x n) := fun n hn => by
    rw [hh]; exact ite_eq_left (by rw [hlen]; exact hn)
  have hx1 : ∀ n, n % 2 = 1 → x n = t (hist x n) := fun n hn => by
    rw [hh]; exact ite_eq_right (by rw [hlen]; omega)
  have legal : ∀ n, (∀ k < n, x k ≠ 1) → x n ∈ A ∧ Allowed (named x n) (x n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hl : Legal A x n := fun k hk => ih k hk fun j hj => hn j (hj.trans hk)
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [hx0 n h]; exact hs.answers x n h ⟨hl, hn, fun k _ => hx0 k⟩
      · rw [hx1 n h]; exact ht.answers x n h ⟨hl, hn, fun k _ => hx1 k⟩
  obtain ⟨N, hN, h1, hlt⟩ := hs.wins x fun n hn => ⟨legal n hn, hx0 n⟩
  obtain ⟨M, hM, h1', hlt'⟩ := ht.wins x fun n hn => ⟨legal n hn, hx1 n⟩
  rcases lt_trichotomy N M with h | h | h
  · exact hlt' N h h1
  · omega
  · exact hlt M h h1'

/-- The strategy that begins with `c` and answers the last number `m` with `ρ m`. -/
def reply (c : ℕ) (ρ : ℕ → ℕ) (l : List ℕ) : ℕ := (l.getLast?.map ρ).getD c

/-- Let `Good` be a property of the sets of named numbers. The player `p` brings about a good
position with the first move, or finds one at the beginning; and each move from a good position
other than `1` has an allowed answer other than `1` after which the position is good again. If no
game with the numbers in `A` goes on for ever, then `p` wins. -/
theorem winning_of_good {A : Set ℕ} (hend : ∀ x : ℕ → ℕ, ¬ ∀ L, Legal A x L) {p c : ℕ}
    {ρ : ℕ → ℕ} (Good : Set ℕ → Prop) (hp : p < 2) (h1 : p = 1 → Good ∅)
    (h0 : p = 0 → c ∈ A ∧ 0 < c ∧ c ≠ 1 ∧ Good {c})
    (step : ∀ H m, Good H → m ∈ A → Allowed H m → m ≠ 1 →
      ρ m ∈ A ∧ Allowed (insert m H) (ρ m) ∧ ρ m ≠ 1 ∧ Good (insert (ρ m) (insert m H))) :
    Winning A p (reply c ρ) := by
  have hlast : ∀ (x : ℕ → ℕ) n, reply c ρ (hist x (n + 1)) = ρ (x n) := fun x n => by
    simp [reply, hist_succ]
  -- each position in which the other player has to move is good
  have good : ∀ x n, n % 2 ≠ p → Running A p (reply c ρ) x n → Good (named x n) := by
    intro x n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro hn ⟨hl, hne, hs⟩
      match n, ih, hn, hl, hne, hs with
      | 0, _, hn, _, _, _ =>
        rw [show named x 0 = ∅ by simp [named]]
        exact h1 (by omega)
      | 1, _, hn, _, _, hs =>
        have hp0 : p = 0 := by omega
        have hx : x 0 = c := hs 0 one_pos hp0.symm
        rw [named_succ, hx, show named x 0 = ∅ by simp [named], insert_empty_eq]
        exact (h0 hp0).2.2.2
      | n + 2, ih, hn, hl, hne, hs =>
        have hg := ih n (by omega) (by omega) ⟨fun k hk => hl k (by omega),
          fun k hk => hne k (by omega), fun k hk => hs k (by omega)⟩
        have hm := hl n (by omega)
        rw [named_succ, named_succ, hs (n + 1) (by omega) (by omega), hlast]
        exact (step _ _ hg hm.1 hm.2 (hne n (by omega))).2.2.2
  -- so the strategy always names an allowed number other than `1`
  have main : ∀ x n, n % 2 = p → Running A p (reply c ρ) x n →
      reply c ρ (hist x n) ∈ A ∧ Allowed (named x n) (reply c ρ (hist x n)) ∧
        reply c ρ (hist x n) ≠ 1 := by
    rintro x (_ | n) hn hr
    · obtain ⟨hA, hpos, hne, -⟩ := h0 hn.symm
      exact ⟨hA, ⟨hpos, by simp [named]⟩, hne⟩
    · have hg := good x n (by omega) ⟨fun k hk => hr.1 k (by omega),
        fun k hk => hr.2.1 k (by omega), fun k hk => hr.2.2 k (by omega)⟩
      have hm := hr.1 n (by omega)
      have := step _ _ hg hm.1 hm.2 (hr.2.1 n (by omega))
      rw [hlast, named_succ]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine ⟨fun x n hn hr => ⟨(main x n hn hr).1, (main x n hn hr).2.1⟩, fun x hx => ?_⟩
  -- the game ends, so at some time `1` is said
  have hone : ∃ N, x N = 1 := by
    by_contra hno
    push Not at hno
    exact hend x fun L n _ => (hx n fun k _ => hno k).1
  classical
  have hmin : ∀ k < Nat.find hone, x k ≠ 1 := fun k hk => Nat.find_min hone hk
  refine ⟨Nat.find hone, fun hpN => ?_, Nat.find_spec hone, hmin⟩
  refine (main x _ hpN ⟨fun k hk => (hx k fun j hj => hmin j (hj.trans hk)).1, hmin,
    fun k hk => (hx k fun j hj => hmin j (hj.trans hk)).2⟩).2.2 ?_
  rw [← (hx _ hmin).2 hpN]
  exact Nat.find_spec hone

/-! ### Part (a): the mirror -/

theorem two_dvd_two {a c : ℕ} : 2 ^ a ∣ 2 ^ c ↔ a ≤ c := by
  simpa using dvd_iff (a := a) (b := 0) (c := c) (d := 0)

theorem three_dvd_three {a c : ℕ} : 3 ^ a ∣ 3 ^ c ↔ a ≤ c := by
  simpa using dvd_iff (a := 0) (b := a) (c := 0) (d := c)

theorem two_dvd_three {a c : ℕ} : 2 ^ a ∣ 3 ^ c ↔ a = 0 := by
  simpa using dvd_iff (a := a) (b := 0) (c := 0) (d := c)

theorem three_dvd_two {a c : ℕ} : 3 ^ a ∣ 2 ^ c ↔ a = 0 := by
  simpa using dvd_iff (a := 0) (b := a) (c := c) (d := 0)

/-- The answer `3^a` to `2^a`, and `2^a` to `3^a`. -/
def mirror (m : ℕ) : ℕ := if 2 ∣ m then 3 ^ Nat.log 2 m else 2 ^ Nat.log 3 m

theorem mirror_two {a : ℕ} (ha : a ≠ 0) : mirror (2 ^ a) = 3 ^ a := by
  rw [mirror, ite_eq_left (dvd_pow_self 2 ha), Nat.log_pow (by norm_num)]

theorem mirror_three (a : ℕ) : mirror (3 ^ a) = 2 ^ a := by
  have h : ¬ 2 ∣ 3 ^ a := by
    have := two_dvd_three (a := 1) (c := a)
    simp only [pow_one] at this
    omega
  rw [mirror, ite_eq_right h, Nat.log_pow (by norm_num)]

/-- After a move of the first player `6` has been named, and `2^a` and `3^a` are both allowed or
both not, for every `a ≥ 1`. -/
def Symmetric (H : Set ℕ) : Prop :=
  6 ∈ H ∧ ∀ a, 1 ≤ a → (Allowed H (2 ^ a) ↔ Allowed H (3 ^ a))

theorem pow_ne_one {b a : ℕ} (hb : 1 < b) (ha : a ≠ 0) : b ^ a ≠ 1 :=
  (Nat.one_lt_pow ha hb).ne'

/-- Step 1: the first player can always say the other one of `2^a` and `3^a`. -/
theorem mirror_step (H : Set ℕ) (m : ℕ) (hH : Symmetric H) (hA : m ∈ TwoThree) (hm : Allowed H m)
    (h1 : m ≠ 1) : mirror m ∈ TwoThree ∧ Allowed (insert m H) (mirror m) ∧ mirror m ≠ 1 ∧
      Symmetric (insert (mirror m) (insert m H)) := by
  -- only powers of `2` and of `3` remain
  have h6 := (after_six m).mp ⟨hA, hm.1, by rintro _ rfl; exact hm.2 6 hH.1⟩
  rcases h6 with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : a ≠ 0 := by rintro rfl; exact h1 rfl
    rw [mirror_two ha]
    refine ⟨⟨0, a, by simp⟩, allowed_insert.mpr ⟨(hH.2 a (by omega)).mp hm, ?_⟩,
      pow_ne_one (by norm_num) ha, Or.inr (Or.inr hH.1), fun c hc => ?_⟩
    · rwa [two_dvd_three]
    · simp only [allowed_insert, two_dvd_two, two_dvd_three, three_dvd_two, three_dvd_three,
        hH.2 c hc]
      tauto
  · have ha : a ≠ 0 := by rintro rfl; exact h1 rfl
    rw [mirror_three]
    refine ⟨⟨a, 0, by simp⟩, allowed_insert.mpr ⟨(hH.2 a (by omega)).mpr hm, ?_⟩,
      pow_ne_one (by norm_num) ha, Or.inr (Or.inr hH.1), fun c hc => ?_⟩
    · rwa [three_dvd_two]
    · simp only [allowed_insert, two_dvd_two, two_dvd_three, three_dvd_two, three_dvd_three,
        hH.2 c hc]
      tauto

/-- Part (a): the first player wins with `6` and the mirror. -/
theorem part_a : Winning TwoThree 0 (reply 6 mirror) := by
  refine winning_of_good (fun x => must_end x) Symmetric two_pos (by omega) (fun _ =>
    ⟨⟨1, 1, by norm_num⟩, by norm_num, by norm_num, rfl, fun a _ => ?_⟩) mirror_step
  exact iff_of_true ((after_six _).mpr (Or.inl ⟨a, rfl⟩)).2 ((after_six _).mpr (Or.inr ⟨a, rfl⟩)).2

/-! ### Part (b): a distance of one -/

/-- The numbers `2^a` and `3 · 2^a`. -/
def Two : Set ℕ := {n | (∃ a, n = 2 ^ a) ∨ ∃ a, n = 3 * 2 ^ a}

theorem two_dvd_tw {a c : ℕ} : 2 ^ a ∣ 3 * 2 ^ c ↔ a ≤ c := by
  simpa [mul_comm] using dvd_iff (a := a) (b := 0) (c := c) (d := 1)

theorem tw_dvd_two {a c : ℕ} : ¬ 3 * 2 ^ a ∣ 2 ^ c := by
  simpa [mul_comm] using dvd_iff (a := a) (b := 1) (c := c) (d := 0)

theorem tw_dvd_tw {a c : ℕ} : 3 * 2 ^ a ∣ 3 * 2 ^ c ↔ a ≤ c := by
  simpa [mul_comm] using dvd_iff (a := a) (b := 1) (c := c) (d := 1)

/-- The answer `2^(j+1)` to `3 · 2^j`, and `3 · 2^(j-1)` to `2^j`. -/
def distance (m : ℕ) : ℕ :=
  if 3 ∣ m then 2 ^ (Nat.log 2 (m / 3) + 1) else 3 * 2 ^ (Nat.log 2 m - 1)

theorem distance_tw (j : ℕ) : distance (3 * 2 ^ j) = 2 ^ (j + 1) := by
  rw [distance, ite_eq_left (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (by norm_num),
    Nat.log_pow (by norm_num)]

theorem distance_two (j : ℕ) : distance (2 ^ j) = 3 * 2 ^ (j - 1) := by
  have h : ¬ 3 ∣ 2 ^ j := by simpa using tw_dvd_two (a := 0) (c := j)
  rw [distance, ite_eq_right h, Nat.log_pow (by norm_num)]

/-- A good position: for some `n` just the numbers `2^a` with `a ≤ n` and `3 · 2^a` with `a < n`
are still allowed. -/
def GoodPosition (H : Set ℕ) : Prop :=
  ∃ n, (∀ a, Allowed H (2 ^ a) ↔ a ≤ n) ∧ ∀ a, Allowed H (3 * 2 ^ a) ↔ a < n

/-- The answer to `3 · 2^j`: if `2^a` with `a ≤ j + 1` and `3 · 2^a` with `a ≤ j` are allowed
before, a good position arises, with `n = j`. -/
theorem answer_tw {H : Set ℕ} {j : ℕ} (h2 : ∀ a ≤ j + 1, Allowed H (2 ^ a))
    (h3 : ∀ a ≤ j, Allowed H (3 * 2 ^ a)) :
    Allowed (insert (3 * 2 ^ j) H) (2 ^ (j + 1)) ∧
      GoodPosition (insert (2 ^ (j + 1)) (insert (3 * 2 ^ j) H)) := by
  refine ⟨allowed_insert.mpr ⟨h2 _ le_rfl, tw_dvd_two⟩, j, fun a => ?_, fun a => ?_⟩
  · rw [allowed_insert, allowed_insert, two_dvd_two]
    exact ⟨fun h => by omega, fun h => ⟨⟨h2 a (by omega), tw_dvd_two⟩, by omega⟩⟩
  · rw [allowed_insert, allowed_insert, two_dvd_tw, tw_dvd_tw]
    exact ⟨fun h => by omega, fun h => ⟨⟨h3 a h.le, by omega⟩, by omega⟩⟩

/-- The answer to `2^j` with `j ≥ 1`, here `j = i + 1`: if `2^a` with `a ≤ j` and `3 · 2^a` with
`a < j` are allowed before, a good position arises, with `n = j - 1 = i`. -/
theorem answer_two {H : Set ℕ} {i : ℕ} (h2 : ∀ a ≤ i + 1, Allowed H (2 ^ a))
    (h3 : ∀ a < i + 1, Allowed H (3 * 2 ^ a)) :
    Allowed (insert (2 ^ (i + 1)) H) (3 * 2 ^ i) ∧
      GoodPosition (insert (3 * 2 ^ i) (insert (2 ^ (i + 1)) H)) := by
  refine ⟨allowed_insert.mpr ⟨h3 _ i.lt_succ_self, by rw [two_dvd_tw]; omega⟩, i,
    fun a => ?_, fun a => ?_⟩
  · rw [allowed_insert, allowed_insert, two_dvd_two]
    exact ⟨fun h => by omega, fun h => ⟨⟨h2 a (by omega), by omega⟩, tw_dvd_two⟩⟩
  · rw [allowed_insert, allowed_insert, two_dvd_tw, tw_dvd_tw]
    exact ⟨fun h => by omega, fun h => ⟨⟨h3 a (by omega), by omega⟩, by omega⟩⟩

/-- Steps 2 and 3: every move other than `1` from a good position, and every first move other than
`1`, can be answered so that a good position arises. -/
theorem distance_step (H : Set ℕ) (m : ℕ) (hH : H = ∅ ∨ GoodPosition H) (hA : m ∈ Two)
    (hm : Allowed H m) (h1 : m ≠ 1) :
    distance m ∈ Two ∧ Allowed (insert m H) (distance m) ∧ distance m ≠ 1 ∧
      GoodPosition (insert (distance m) (insert m H)) := by
  have hempty : ∀ n, 0 < n → Allowed ∅ n := fun n hn => ⟨hn, fun _ h => h.elim⟩
  rcases hA with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact h1 rfl)
    rw [distance_two, Nat.add_sub_cancel]
    have key : Allowed (insert (2 ^ (i + 1)) H) (3 * 2 ^ i) ∧
        GoodPosition (insert (3 * 2 ^ i) (insert (2 ^ (i + 1)) H)) := by
      rcases hH with rfl | ⟨n, h2, h3⟩
      · exact answer_two (fun a _ => hempty _ (by positivity)) fun a _ => hempty _ (by positivity)
      · have := (h2 _).mp hm
        exact answer_two (fun a ha => (h2 a).mpr (by omega)) fun a ha => (h3 a).mpr (by omega)
    exact ⟨Or.inr ⟨i, rfl⟩, key.1, by omega, key.2⟩
  · rw [distance_tw]
    have key : Allowed (insert (3 * 2 ^ j) H) (2 ^ (j + 1)) ∧
        GoodPosition (insert (2 ^ (j + 1)) (insert (3 * 2 ^ j) H)) := by
      rcases hH with rfl | ⟨n, h2, h3⟩
      · exact answer_tw (fun a _ => hempty _ (by positivity)) fun a _ => hempty _ (by positivity)
      · have := (h3 _).mp hm
        exact answer_tw (fun a ha => (h2 a).mpr (by omega)) fun a ha => (h3 a).mpr (by omega)
    exact ⟨Or.inl ⟨j + 1, rfl⟩, key.1, pow_ne_one (by norm_num) (by omega), key.2⟩

/-- The numbers of (b) are among those of (a), so this game ends as well. -/
theorem two_subset : Two ⊆ TwoThree := by
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · exact ⟨a, 0, by simp⟩
  · exact ⟨a, 1, by ring⟩

/-- Part (b): the second player wins by keeping a distance of one. -/
theorem part_b (c : ℕ) : Winning Two 1 (reply c distance) :=
  winning_of_good (fun x h => must_end x fun L n hn => ⟨two_subset (h L n hn).1, (h L n hn).2⟩)
    (fun H => H = ∅ ∨ GoodPosition H) one_lt_two (fun _ => Or.inl rfl) (by omega)
    fun H m hH hA hm h1 => by
      obtain ⟨h, h', h'', hg⟩ := distance_step H m hH hA hm h1
      exact ⟨h, h', h'', Or.inr hg⟩

/-- **x.set.order.poisoned.solution**. (a) With the numbers `2^a 3^b` the first player wins by
saying `6` and then answering `2^a` with `3^a` and `3^a` with `2^a`. (b) With the numbers `2^a` and
`3 · 2^a` the second player wins, by answering `3 · 2^j` with `2^(j+1)` and `2^j` with
`3 · 2^(j-1)`; so the first player has no winning strategy. In both games `1` can be said as long
as nobody has said it, so a player whose turn it is always has a move. -/
theorem poisoned :
    (∃ s : List ℕ → ℕ, Winning TwoThree 0 s ∧ s [] = 6 ∧
      ∀ l a, 1 ≤ a → s (l ++ [2 ^ a]) = 3 ^ a ∧ s (l ++ [3 ^ a]) = 2 ^ a) ∧
    (∃ s : List ℕ → ℕ, Winning Two 1 s ∧ (∀ l j, s (l ++ [3 * 2 ^ j]) = 2 ^ (j + 1)) ∧
      ∀ l j, 1 ≤ j → s (l ++ [2 ^ j]) = 3 * 2 ^ (j - 1)) ∧
    (¬ ∃ s, Winning Two 0 s) ∧
    (1 ∈ TwoThree ∧ 1 ∈ Two ∧ ∀ H : Set ℕ, 1 ∉ H → Allowed H 1) := by
  refine ⟨⟨_, part_a, rfl, fun l a ha => ⟨?_, ?_⟩⟩, ⟨_, part_b 0, fun l j => ?_, fun l j _ => ?_⟩,
    fun ⟨s, hs⟩ => not_both hs (part_b 0), ⟨0, 0, rfl⟩, Or.inl ⟨0, rfl⟩, fun _ => one_allowed⟩
  · simpa [reply] using mirror_two (by omega)
  · simpa [reply] using mirror_three a
  · simpa [reply] using distance_tw j
  · simpa [reply] using distance_two j

end Arche.Lessons.Next.N8Order.Poisoned
