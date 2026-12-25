import Arche.Drills.Json
import Arche.Lessons.First.W8Division.Coins

set_option autoImplicit false

namespace Arche.Drills.Euclid

open Arche.Drills.Json Arche.Lessons.First.W8Division.Euclid Arche.Lessons.First.W8Division.Coins

/-!
Certificate and rows for the drill family `euclid`: the greatest common divisor `d` of `a` and `b`,
and the solution of `a x + b y = d` in integers with the smallest `x ≥ 0`, found from the divisions
of Euclid's algorithm.
-/

/-! ### The theorem -/

/-- The numbers `x ≥ 0` that belong to a solution of `a x + b y = d` in integers. -/
def Xs (a b d : ℤ) : Set ℤ := {x | 0 ≤ x ∧ ∃ y : ℤ, a * x + b * y = d}

/-- The facts for `a`, `b` and their greatest common divisor `d`: exactly one solution has
`0 ≤ x < b / d`; a solution has `0 ≤ x < b / d` if and only if its `x` is the smallest that is not
negative; and the ways back to `0` are the multiples of `(b / d, -a / d)`. -/
def Holds (a b d : ℤ) : Prop :=
  (∃! p : ℤ × ℤ, a * p.1 + b * p.2 = d ∧ 0 ≤ p.1 ∧ p.1 < b / d) ∧
  (∀ x y : ℤ, a * x + b * y = d → ((0 ≤ x ∧ x < b / d) ↔ IsLeast (Xs a b d) x)) ∧
  (∀ u v : ℤ, a * u + b * v = 0 ↔ ∃ k : ℤ, u = k * (b / d) ∧ v = -(k * (a / d)))

theorem holds {a b d : ℤ} (hb : 1 ≤ b) (hd : IsGcd a b d) : Holds a b d := by
  obtain rfl := isGcd_iff.mp hd
  have hab : ¬(a = 0 ∧ b = 0) := fun h => by omega
  have hdpos : (0 : ℤ) < Int.gcd a b := lt_of_le_of_ne (Int.natCast_nonneg _) (quotients hab).1.symm
  have hB : 0 < b / (Int.gcd a b : ℤ) :=
    Int.ediv_pos_of_pos_of_dvd (by omega) hdpos.le (Int.gcd_dvd_right ..)
  have all := fun x₀ y₀ h₀ => ((linear_equation hab (Int.gcd a b)).2.1 x₀ y₀ h₀).1
  unfold Holds
  generalize b / (Int.gcd a b : ℤ) = B at hB all ⊢
  have low : ∀ x y x' y' : ℤ, a * x + b * y = Int.gcd a b → a * x' + b * y' = Int.gcd a b →
      x < B → 0 ≤ x' → x ≤ x' := by
    intro x y x' y' h h' hx hx'
    obtain ⟨k, hk, -⟩ := (all x y h x' y').mp h'
    have : 0 ≤ k := by
      by_contra hk0
      have : k * B ≤ -1 * B := mul_le_mul_of_nonneg_right (by omega) hB.le
      omega
    have := mul_nonneg this hB.le
    omega
  refine ⟨?_, fun x y h => ⟨fun hx => ⟨⟨hx.1, y, h⟩, ?_⟩, fun hx => ⟨hx.1.1, ?_⟩⟩, ?_⟩
  · obtain ⟨x, y, h⟩ := bezout a b
    have e := Int.mul_ediv_add_emod x B
    have h1 := (all x y h (x % B) (y - -(x / B) * (a / Int.gcd a b))).mpr
      ⟨-(x / B), by linear_combination e, rfl⟩
    refine ⟨(x % B, _), ⟨h1, Int.emod_nonneg _ hB.ne', Int.emod_lt_of_pos _ hB⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨h2, h3, h4⟩
    have e1 : x' = x % B := le_antisymm
      (low _ _ _ _ h2 h1 h4 (Int.emod_nonneg _ hB.ne'))
      (low _ _ _ _ h1 h2 (Int.emod_lt_of_pos _ hB) h3)
    subst e1
    refine Prod.ext rfl (mul_left_cancel₀ (show b ≠ 0 by omega) ?_)
    linear_combination h2 - h1
  · rintro x' ⟨hx', y', h'⟩
    exact low _ _ _ _ h h' hx.2 hx'
  · by_contra hlt
    have h1 := (all x y h (x - B) (y - -1 * (a / Int.gcd a b))).mpr ⟨-1, by ring, rfl⟩
    have := hx.2 ⟨by omega, _, h1⟩
    omega
  · intro u v
    obtain ⟨x, y, h⟩ := bezout a b
    constructor
    · intro huv
      obtain ⟨k, h1, h2⟩ := (all x y h (x + u) (y + v)).mp (by linear_combination h + huv)
      exact ⟨k, by omega, by linear_combination h2⟩
    · rintro ⟨k, rfl, rfl⟩
      linear_combination (all x y h _ _).mpr ⟨k, rfl, rfl⟩ - h

/-! ### The divisions and the ledger -/

/-- One division `m = q * t + r`. -/
structure Line where
  m : ℕ
  q : ℕ
  t : ℕ
  r : ℕ
  deriving DecidableEq

/-- The divisions of Euclid's algorithm for `a` and `b`, at most `n` of them. -/
def divide : ℕ → ℕ → ℕ → List Line
  | 0, _, _ => []
  | n + 1, a, b => if b = 0 then [] else ⟨a, a / b, b, a % b⟩ :: divide n b (a % b)

/-- All divisions of Euclid's algorithm for `a` and `b`. The last one leaves `0`. -/
def divisions (a b : ℕ) : List Line := divide b a b

/-- The list is a complete run of Euclid's algorithm for `a` and `b`: each line divides the first
number of the pair by the second, with a remainder smaller than the second; the next pair is the
second number and the remainder; and the list ends with the first remainder `0`. -/
def Run : ℕ → ℕ → List Line → Prop
  | _, _, [] => False
  | a, b, l :: ls => l.m = a ∧ l.t = b ∧ a = l.q * b + l.r ∧ l.r < b ∧
      ((l.r = 0 ∧ ls = []) ∨ (l.r ≠ 0 ∧ Run b l.r ls))

theorem run_divide : ∀ n a b : ℕ, 1 ≤ b → b ≤ n → Run a b (divide n a b) := by
  intro n
  induction n with
  | zero => intro a b h1 h2; omega
  | succ n ih =>
    intro a b h1 h2
    have hlt : a % b < b := Nat.mod_lt _ h1
    rw [divide, ite_eq_right (by omega)]
    refine ⟨rfl, rfl, (Nat.div_add_mod' a b).symm, hlt, ?_⟩
    by_cases h : a % b = 0
    · refine .inl ⟨h, ?_⟩
      show divide n b (a % b) = []
      rw [h]
      cases n <;> simp [divide]
    · exact .inr ⟨h, ih b (a % b) (by omega) (by omega)⟩

theorem run_divisions {a b : ℕ} (hb : 1 ≤ b) : Run a b (divisions a b) :=
  run_divide b a b hb le_rfl

/-- The ledger. It begins with the coefficients `(1, 0)` of `a` and `(0, 1)` of `b`. Each new line is
the line two places above it, minus the quotient times the line just above it. The value is the last
two lines, those of the last divisor and of the remainder `0`. -/
def ledger (ls : List Line) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ls.foldl (fun p l => (p.2, (p.1.1 - l.q * p.2.1, p.1.2 - l.q * p.2.2))) ((1, 0), (0, 1))

/-! ### The rows -/

/-- One case. `lines` are the divisions with a remainder other than `0`, `x0` and `y0` are the
coefficients from the ledger, `b1 = b / d` and `a1 = a / d`, and `key` is the answer. -/
structure Row where
  a : ℕ
  b : ℕ
  d : ℕ
  lines : List Line
  x0 : ℤ
  y0 : ℤ
  b1 : ℕ
  a1 : ℕ
  key : List ℤ
  deriving DecidableEq

/-- The row of a case. The number `d` is the last divisor. -/
def mkRow (a b : ℕ) : Row :=
  let ls := divisions a b
  let d := (ls.getLast?.map Line.t).getD 0
  let c := (ledger ls).1
  { a, b, d, lines := ls.dropLast, x0 := c.1, y0 := c.2, b1 := b / d, a1 := a / d,
    key := if c.1 < 0 then [(d : ℤ), c.1 + (b / d : ℕ), c.2 - (a / d : ℕ)] else [(d : ℤ), c.1, c.2] }

/-- `a` from 30 to 70, `b` from 10 to `a - 1`, three or four divisions, and a greatest common divisor
from 3 to 9. -/
def Case (a b : ℕ) : Prop :=
  30 ≤ a ∧ a ≤ 70 ∧ 10 ≤ b ∧ b < a ∧
    ((divisions a b).length = 3 ∨ (divisions a b).length = 4) ∧ 3 ≤ Nat.gcd a b ∧ Nat.gcd a b ≤ 9

instance (a b : ℕ) : Decidable (Case a b) := by unfold Case; infer_instance

/-- All the cases. -/
def rows : List Row :=
  (List.range 71).flatMap fun a => ((List.range a).filter fun b => Case a b).map fun b => mkRow a b

theorem mem_rows (r : Row) : r ∈ rows ↔ ∃ a b, Case a b ∧ r = mkRow a b := by
  simp only [rows, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, b, ⟨-, h⟩, rfl⟩
    exact ⟨a, b, h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨a, by have := h.2.1; omega, b, ⟨h.2.2.2.1, h⟩, rfl⟩

theorem rows_cases (a b : ℕ) : mkRow a b ∈ rows ↔ Case a b := by
  rw [mem_rows]
  refine ⟨?_, fun h => ⟨a, b, h, rfl⟩⟩
  rintro ⟨a', b', h, e⟩
  have h1 : a = a' := congrArg Row.a e
  have h2 : b = b' := congrArg Row.b e
  rwa [h1, h2]

/-- What is calculated for each row. -/
theorem rows_ok : ∀ r ∈ rows, r.d = Nat.gcd r.a r.b ∧ r.b1 = r.b / r.d ∧ r.a1 = r.a / r.d ∧
    (r.a : ℤ) * r.x0 + r.b * r.y0 = r.d ∧ -(r.b1 : ℤ) ≤ r.x0 ∧ r.x0 < r.b1 ∧
    r.key = (if r.x0 < 0 then [(r.d : ℤ), r.x0 + r.b1, r.y0 - r.a1] else [(r.d : ℤ), r.x0, r.y0]) ∧
    (r.x0, r.y0) = (ledger (divisions r.a r.b)).1 ∧
    r.lines = (divisions r.a r.b).filter (fun l => l.r ≠ 0) ∧ 1 ≤ r.b := by decide +kernel

/-- Certificate of the family `euclid`. -/
theorem certificate :
    -- For all integers `a, b ≥ 1` with greatest common divisor `d` (the greatest number that divides
    -- both) there is exactly one solution with `0 ≤ x < b / d`, it is the one with the smallest
    -- `x ≥ 0`, and the ways back to `0` are the multiples of `(b / d, -a / d)`.
    (∀ a b d : ℤ, 1 ≤ a → 1 ≤ b → IsGcd a b d → Holds a b d) ∧
    -- `divisions` is Euclid's algorithm.
    (∀ a b : ℕ, 1 ≤ b → Run a b (divisions a b)) ∧
    -- The rows are those of the described cases, and each case has one.
    ((∀ a b : ℕ, mkRow a b ∈ rows ↔ Case a b) ∧ ∀ r ∈ rows, r = mkRow r.a r.b) ∧
    ∀ r ∈ rows,
      -- The printed lines are the divisions with a remainder other than `0`.
      r.lines = (divisions r.a r.b).filter (fun l => l.r ≠ 0) ∧
      -- The printed coefficients are those of the ledger, and they solve the equation.
      (r.x0, r.y0) = (ledger (divisions r.a r.b)).1 ∧ (r.a : ℤ) * r.x0 + r.b * r.y0 = r.d ∧
      (r.b1 : ℤ) = r.b / r.d ∧ (r.a1 : ℤ) = r.a / r.d ∧
      -- The key: `d` is the greatest common divisor, and `(x, y)` is the one solution whose `x` is
      -- the smallest that is not negative.
      ∃ x y : ℤ, r.key = [(r.d : ℤ), x, y] ∧ IsGcd r.a r.b r.d ∧
        (r.a : ℤ) * x + r.b * y = r.d ∧ IsLeast (Xs r.a r.b r.d) x ∧
        (∀ x' y' : ℤ, (r.a : ℤ) * x' + r.b * y' = r.d → IsLeast (Xs r.a r.b r.d) x' →
          x' = x ∧ y' = y) ∧
        -- The explanation: without a shift the next smaller `x` is negative, else one shift is enough.
        (0 ≤ r.x0 → (x, y) = (r.x0, r.y0) ∧ r.x0 - r.b1 < 0) ∧
        (r.x0 < 0 → (x, y) = (r.x0 + r.b1, r.y0 - r.a1)) := by
  refine ⟨fun a b d _ hb hd => holds hb hd, fun a b => run_divisions, ⟨rows_cases, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨a, b, -, rfl⟩ := (mem_rows r).mp hr
    rfl
  intro r hr
  obtain ⟨hd, hb1, ha1, h0, hlo, hhi, hk, hl, hlines, hb⟩ := rows_ok r hr
  have hg : IsGcd (r.a : ℤ) r.b r.d := isGcd_iff.mpr (by rw [hd]; simp)
  have hb1' : (r.b1 : ℤ) = r.b / r.d := by rw [hb1]; simp
  have ha1' : (r.a1 : ℤ) = r.a / r.d := by rw [ha1]; simp
  have H := holds (by exact_mod_cast hb) hg
  refine ⟨hlines, hl, h0, hb1', ha1', ?_⟩
  -- a solution with `0 ≤ x < b / d` is all that is needed
  have main : ∀ x y : ℤ, (r.a : ℤ) * x + r.b * y = r.d → 0 ≤ x → x < r.b1 →
      IsLeast (Xs r.a r.b r.d) x ∧ ∀ x' y' : ℤ, (r.a : ℤ) * x' + r.b * y' = r.d →
        IsLeast (Xs r.a r.b r.d) x' → x' = x ∧ y' = y := by
    intro x y h h1 h2
    rw [hb1'] at h2
    refine ⟨(H.2.1 x y h).mp ⟨h1, h2⟩, fun x' y' h' hx' => ?_⟩
    have := H.1.unique (y₁ := (x', y')) (y₂ := (x, y)) ⟨h', (H.2.1 x' y' h').mpr hx'⟩ ⟨h, h1, h2⟩
    exact Prod.mk.inj this
  by_cases hx : r.x0 < 0
  · rw [ite_eq_left hx] at hk
    have h1 : (r.a : ℤ) * (r.x0 + r.b1) + r.b * (r.y0 - r.a1) = r.d := by
      have := (H.2.2 r.b1 (-r.a1)).mpr ⟨1, by rw [hb1', one_mul], by rw [ha1', one_mul]⟩
      linear_combination h0 + this
    obtain ⟨m1, m2⟩ := main _ _ h1 (by omega) (by omega)
    exact ⟨_, _, hk, hg, h1, m1, m2, fun h => absurd hx (by omega), fun _ => rfl⟩
  · rw [ite_eq_right hx] at hk
    obtain ⟨m1, m2⟩ := main _ _ h0 (by omega) hhi
    exact ⟨_, _, hk, hg, h0, m1, m2, fun _ => ⟨rfl, by omega⟩, fun h => absurd h hx⟩

/-! ### Printing -/

/-- A line as an equation, such as `42 = 1 \cdot 30 + 12`. -/
def Line.tex (l : Line) : String := s!"{l.m} = {l.q} \\cdot {l.t} + {l.r}"

def Row.json (r : Row) : String :=
  rowObject s!"a{r.a}-b{r.b}" "integers" (some (if r.x0 < 0 then "shifted" else "direct"))
    [("a", toString r.a), ("b", toString r.b), ("d", toString r.d),
     ("lines", ",\\; ".intercalate (r.lines.map Line.tex)),
     ("xs", toString r.x0), ("ys", if r.y0 < 0 then s!"({r.y0})" else toString r.y0),
     ("bb", toString r.b1), ("aa", toString r.a1)]
    none (numbers r.key)

def print : IO Unit := printRows (rows.map Row.json)

end Arche.Drills.Euclid
