import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RecurrenceKnows.Claim2

/-!
Certificate for the claim `m2` of `dev.comb.genfun.solutions.recurrence-knows`, stated in the section
"A push at every step".

The discs of the tower are the elements of `Fin n`, and a disc with a smaller number is smaller. No disc
ever lies on a smaller one, so on each peg the discs are ordered by size, the smallest on top. Hence a
position is known as soon as one knows on which peg each disc is.
-/

/-- A position of `n` discs on three pegs: the peg of each disc. -/
abbrev Position (n : ℕ) := Fin n → Fin 3

/-- One move: a disc `d` that is the smallest on its peg goes to another peg `p`, on which all discs are
larger than `d`. All other discs stay. -/
def Move {n : ℕ} (c c' : Position n) : Prop :=
  ∃ (d : Fin n) (p : Fin 3), p ≠ c d ∧ (∀ e, c e = c d → d ≤ e) ∧ (∀ e, c e = p → d < e) ∧
    c' = Function.update c d p

/-- `Moves k c c'`: one can go from `c` to `c'` with exactly `k` moves. -/
inductive Moves {n : ℕ} : ℕ → Position n → Position n → Prop
  | nil (c : Position n) : Moves 0 c c
  | cons {k : ℕ} {c c' c'' : Position n} : Move c c' → Moves k c' c'' → Moves (k + 1) c c''

/-- The position with the whole tower on the peg `p`. -/
def tower (n : ℕ) (p : Fin 3) : Position n := fun _ => p

theorem Moves.trans {n k l : ℕ} {a b c : Position n} (h : Moves k a b) (h' : Moves l b c) :
    Moves (k + l) a c := by
  induction h with
  | nil => simpa using h'
  | cons m _ ih => rw [Nat.add_right_comm]; exact .cons m (ih h')

/-! ### Enough moves -/

/-- With a larger disc lying still below, the same move is possible. -/
theorem Move.snoc {n : ℕ} {c c' : Position n} (h : Move c c') (p : Fin 3) :
    Move (Fin.snoc c p : Position (n + 1)) (Fin.snoc c' p) := by
  obtain ⟨d, q, h1, h2, h3, rfl⟩ := h
  refine ⟨d.castSucc, q, by simpa using h1, fun e => ?_, fun e => ?_, ?_⟩
  · refine Fin.lastCases (fun _ => Fin.le_last _) (fun e he => ?_) e
    exact Fin.castSucc_le_castSucc_iff.2 (h2 e (by simpa using he))
  · refine Fin.lastCases (fun _ => Fin.castSucc_lt_last _) (fun e he => ?_) e
    exact Fin.castSucc_lt_castSucc_iff.2 (h3 e (by simpa using he))
  · exact Fin.snoc_update ..

theorem Moves.snoc {n k : ℕ} {c c' : Position n} (h : Moves k c c') (p : Fin 3) :
    Moves k (Fin.snoc c p : Position (n + 1)) (Fin.snoc c' p) := by
  induction h with
  | nil => exact .nil _
  | cons m _ ih => exact .cons (m.snoc p) ih

theorem snoc_tower (n : ℕ) (p : Fin 3) :
    (Fin.snoc (tower n p) p : Position (n + 1)) = tower (n + 1) p := by
  funext e
  refine Fin.lastCases ?_ (fun e => ?_) e <;> simp [tower]

/-- The largest disc can move when the others are on the third peg. -/
theorem move_last (n : ℕ) {p q r : Fin 3} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    Move (Fin.snoc (tower n r) p : Position (n + 1)) (Fin.snoc (tower n r) q) := by
  refine ⟨Fin.last n, q, by simpa using hpq.symm, fun e => ?_, fun e => ?_, ?_⟩
  · refine Fin.lastCases (fun _ => le_rfl) (fun e he => ?_) e
    exact absurd (by simpa [tower] using he) hrp
  · refine Fin.lastCases (fun he => ?_) (fun e he => ?_) e
    · exact absurd (by simpa using he) hpq
    · exact absurd (by simpa [tower] using he) hrq
  · simp [Fin.update_snoc_last]

theorem third : ∀ p q : Fin 3, p ≠ q → ∃ r, r ≠ p ∧ r ≠ q := by decide

theorem enough (n : ℕ) : ∀ {p q : Fin 3}, p ≠ q → Moves (2 ^ n - 1) (tower n p) (tower n q) := by
  induction n with
  | zero =>
    intro p q _
    rw [show tower 0 p = tower 0 q from funext fun e => e.elim0]
    exact .nil _
  | succ n ih =>
    intro p q hpq
    obtain ⟨r, hrp, hrq⟩ := third p q hpq
    have h := ((ih hrp.symm).snoc p).trans (.cons (move_last n hpq hrp hrq) ((ih hrq).snoc q))
    rw [snoc_tower, snoc_tower] at h
    have : 2 ^ (n + 1) - 1 = 2 ^ n - 1 + (2 ^ n - 1 + 1) := by
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]; omega
    rwa [this]

/-! ### Fewer moves are not enough -/

/-- The position of all discs but the largest. -/
def small {n : ℕ} (c : Position (n + 1)) : Position n := fun e => c e.castSucc

/-- A move either moves one of the smaller discs, and then it is a move of the smaller tower, or it moves
the largest disc, and then all the smaller discs are together on the third peg. -/
theorem Move.cases {n : ℕ} {c c' : Position (n + 1)} (h : Move c c') :
    (Move (small c) (small c') ∧ c' (Fin.last n) = c (Fin.last n)) ∨
    (small c' = small c ∧ c' (Fin.last n) ≠ c (Fin.last n) ∧
      ∃ r, small c = tower n r ∧ r ≠ c (Fin.last n) ∧ r ≠ c' (Fin.last n)) := by
  obtain ⟨d, p, h1, h2, h3, rfl⟩ := h
  induction d using Fin.lastCases with
  | cast d =>
    left
    refine ⟨⟨d, p, h1, fun e he => Fin.castSucc_le_castSucc_iff.1 (h2 _ he),
      fun e he => Fin.castSucc_lt_castSucc_iff.1 (h3 _ he), ?_⟩, ?_⟩
    · funext e
      simp [small, Function.update_apply]
    · exact Function.update_of_ne (Fin.castSucc_lt_last d).ne' _ _
  | last =>
    right
    have hs : small (Function.update c (Fin.last n) p) = small c :=
      funext fun e => Function.update_of_ne (Fin.castSucc_lt_last e).ne _ _
    obtain ⟨r, hr1, hr2⟩ := third _ _ h1
    have key : ∀ a b x y : Fin 3, a ≠ b → y ≠ a → y ≠ b → x ≠ a → x ≠ b → x = y := by decide
    refine ⟨hs, by simpa using h1, r, funext fun e => ?_, hr2, by simpa using hr1⟩
    exact key _ _ _ _ h1 hr1 hr2
      (fun he => absurd (h3 _ he) (Fin.castSucc_lt_last e).not_gt)
      (fun he => absurd (h2 _ he) (Fin.castSucc_lt_last e).not_ge)

/-- Leaving out the moves of the largest disc gives moves of the smaller tower. -/
theorem Moves.small {n k : ℕ} {c c' : Position (n + 1)} (h : Moves k c c') :
    ∃ j ≤ k, Moves j (small c) (small c') := by
  induction h with
  | nil => exact ⟨0, le_rfl, .nil _⟩
  | cons m _ ih =>
    obtain ⟨j, hj, hm⟩ := ih
    rcases m.cases with ⟨m', -⟩ | ⟨e, -⟩
    · exact ⟨j + 1, by omega, .cons m' hm⟩
    · exact ⟨j, by omega, e ▸ hm⟩

/-- The bound for `n` discs, as it is used in the induction. -/
def Bound (n : ℕ) : Prop :=
  ∀ (k : ℕ) (p q : Fin 3), p ≠ q → Moves k (tower n p) (tower n q) → 2 ^ n ≤ k + 1

/-- When the largest disc has just moved, the smaller tower still has the whole way to go if the largest
disc is at its goal. -/
theorem rest {n k : ℕ} (hn : Bound n) {c c' : Position (n + 1)} {r q : Fin 3} (hr : small c = tower n r)
    (hrq : r ≠ q) (h : Moves k c c') (hc' : c' = tower (n + 1) q) : 2 ^ n ≤ k + 1 := by
  subst hc'
  obtain ⟨j, hj, hm⟩ := h.small
  rw [hr] at hm
  have := hn j r q hrq hm
  omega

/-- If the largest disc is not at its goal, at least `2^n` moves are still needed. -/
theorem after {n k : ℕ} (hn : Bound n) {q : Fin 3} {c c' : Position (n + 1)} (h : Moves k c c')
    (hc' : c' = tower (n + 1) q) (hc : c (Fin.last n) ≠ q) : 2 ^ n ≤ k := by
  induction h with
  | nil => exact absurd (congrFun hc' _) hc
  | @cons k c c1 c2 m h ih =>
    by_cases h1 : c1 (Fin.last n) = q
    · rcases m.cases with ⟨-, e⟩ | ⟨e, -, r, hr, -, hr2⟩
      · exact absurd (e.symm.trans h1) hc
      · exact rest hn (e.trans hr) (h1 ▸ hr2) h hc'
    · have := ih hc' h1
      omega

/-- Before the largest disc moves for the first time, the smaller tower has gone to another peg. -/
theorem before {n k : ℕ} (hn : Bound n) {p q : Fin 3} (hpq : p ≠ q) {c c' : Position (n + 1)}
    (h : Moves k c c') (hc' : c' = tower (n + 1) q) (hc : c (Fin.last n) = p) :
    ∃ i r, r ≠ p ∧ Moves i (small c) (tower n r) ∧ i + 2 ^ n ≤ k := by
  induction h with
  | nil => exact absurd (hc.symm.trans (congrFun hc' _)) hpq
  | @cons k c c1 c2 m h ih =>
    rcases m.cases with ⟨m', e⟩ | ⟨e, -, r, hr, hr1, hr2⟩
    · obtain ⟨i, r, hr, hi, hk⟩ := ih hc' (e.trans hc)
      exact ⟨i + 1, r, hr, .cons m' hi, by omega⟩
    · refine ⟨0, r, hc ▸ hr1, hr ▸ .nil _, ?_⟩
      by_cases h1 : c1 (Fin.last n) = q
      · have := rest hn (e.trans hr) (h1 ▸ hr2) h hc'
        omega
      · have := after hn h hc' h1
        omega

theorem bound (n : ℕ) : Bound n := by
  induction n with
  | zero => intro k p q _ _; simp
  | succ n hn =>
    intro k p q hpq h
    obtain ⟨i, r, hr, hi, hk⟩ := before hn hpq h rfl rfl
    have := hn i p r hr.symm hi
    rw [pow_succ]
    omega

/-- The least number of moves is `2^n - 1`. -/
theorem least (n : ℕ) {p q : Fin 3} (hpq : p ≠ q) :
    IsLeast {k | Moves k (tower n p) (tower n q)} (2 ^ n - 1) :=
  ⟨enough n hpq, fun k hk => by have := bound n k p q hpq hk; omega⟩

/-! ### The two recurrences -/

section Ring

variable {R : Type*} [CommRing R]

theorem doubling (a : ℕ → R) :
    (∀ n, 1 ≤ n → a n = 2 * a (n - 1) + 1) ↔ ∃ u : R, ∀ n, a n = -1 + u * 2 ^ n := by
  constructor
  · refine fun h => ⟨a 0 + 1, fun n => ?_⟩
    induction n with
    | zero => ring
    | succ n ih => rw [h (n + 1) (by omega), Nat.add_sub_cancel, ih]; ring
  · rintro ⟨u, hu⟩ n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, hu, hu]; ring

theorem adding (a : ℕ → R) :
    (∀ n, 1 ≤ n → a n = a (n - 1) + 1) ↔ ∀ n, a n = a 0 + n := by
  constructor
  · intro h n
    induction n with
    | zero => simp
    | succ n ih => rw [h (n + 1) (by omega), Nat.add_sub_cancel, ih]; push_cast; ring
  · intro h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, h (k + 1), h k]; push_cast; ring

end Ring

/-- The claim `m2`. The recurrences are over any commutative ring in which `1` is not `0`. -/
theorem certificate {R : Type*} [CommRing R] [Nontrivial R] :
    -- the sequences with `a_n = 2 a_(n-1) + 1`
    (∀ a : ℕ → R, (∀ n, 1 ≤ n → a n = 2 * a (n - 1) + 1) ↔ ∃ u : R, ∀ n, a n = -1 + u * 2 ^ n) ∧
    (∀ a : ℕ → R, (∀ n, 1 ≤ n → a n = 2 * a (n - 1) + 1) → a 0 = 0 → ∀ n, a n = 2 ^ n - 1) ∧
    -- the sequences with `a_n = a_(n-1) + 1`: all begin freely, and none is constant
    (∀ a : ℕ → R, (∀ n, 1 ≤ n → a n = a (n - 1) + 1) ↔ ∀ n, a n = a 0 + n) ∧
    (∀ s : R, ∃ a : ℕ → R, a 0 = s ∧ ∀ n, 1 ≤ n → a n = a (n - 1) + 1) ∧
    (¬ ∃ p : R, ∀ n : ℕ, 1 ≤ n → (fun _ : ℕ => p) n = (fun _ : ℕ => p) (n - 1) + 1) ∧
    -- the least number of moves for the tower, from any peg to any other
    (∀ (n : ℕ) (p q : Fin 3), p ≠ q →
      IsLeast {k | Moves k (tower n p) (tower n q)} (2 ^ n - 1)) := by
  refine ⟨doubling, fun a h h0 n => ?_, adding, fun s => ⟨fun n => s + n, by simp, ?_⟩, ?_,
    fun n _ _ => least n⟩
  · obtain ⟨u, hu⟩ := (doubling a).1 h
    have := hu 0
    rw [h0] at this
    rw [hu n]
    linear_combination -(2 : R) ^ n * this
  · exact (adding _).2 fun n => by simp
  · rintro ⟨p, hp⟩
    simpa using hp 1 le_rfl

end Arche.Developments.RecurrenceKnows.Claim2
