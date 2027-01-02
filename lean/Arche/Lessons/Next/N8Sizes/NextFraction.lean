import Arche.Lessons.InfiniteSets.CalkinWilf

/-! `set.match.next-fraction`: one rule walks through the tree of fractions row by row.

A place of the tree is a path from the root, as in the certificate of `set.size.calkin-wilf`:
`false` is a step to the left, `true` a step to the right, and the last step stands first. -/

namespace Arche.Lessons.Next.N8Sizes.NextFraction

open Arche.Lessons.InfiniteSets.CalkinWilf

/-- The step `s(x) = 1 / (2⌊x⌋ + 1 - x)`. -/
def s (x : ℚ) : ℚ := 1 / (2 * (⌊x⌋ : ℚ) + 1 - x)

/-- The rows of the tree, each from left to right: below each entry stand its two children. The
row with the number `k` of the atom is `rows (k - 1)`. -/
def rows : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (rows k).flatMap fun p => [false :: p, true :: p]

/-- The entry with the number `n` stands at the place `p`: before it stand the
`1 + 2 + ⋯ + 2^(k-1) = 2^k - 1` entries of the earlier rows and `j` entries of its own row. -/
def EntryAt (n : ℕ) (p : List Bool) : Prop :=
  ∃ k j, n = 2 ^ k + j ∧ j < 2 ^ k ∧ (rows k)[j]? = some p

/-! ### The children -/

lemma label_pos (p : List Bool) : 0 < label p := rationals.1 p

lemma label_eq (p : List Bool) : label p = ((node p).1 : ℚ) / (node p).2 := by
  have := Rat.num_div_den (label p)
  rw [← this]
  simp [label]

/-- The left child of `x` is `L(x) = x / (1 + x)`. -/
lemma label_left (p : List Bool) : label (false :: p) = label p / (1 + label p) := by
  obtain ⟨a, b, -⟩ := tree.1 p
  have a' : (0 : ℚ) < (node p).1 := by exact_mod_cast a
  have b' : (0 : ℚ) < (node p).2 := by exact_mod_cast b
  rw [label_eq, label_eq p]
  simp only [node]
  push_cast
  field_simp
  ring

/-- The right child of `x` is `R(x) = 1 + x`. -/
lemma label_right (p : List Bool) : label (true :: p) = 1 + label p := by
  obtain ⟨a, b, -⟩ := tree.1 p
  have b' : (0 : ℚ) < (node p).2 := by exact_mod_cast b
  rw [label_eq, label_eq p]
  simp only [node]
  push_cast
  field_simp
  ring

/-! ### Step 1 -/

/-- Step 1. `s(L(x)) = R(x)`. -/
lemma s_left {x : ℚ} (hx : 0 < x) : s (x / (1 + x)) = 1 + x := by
  have h0 : ⌊x / (1 + x)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  have h1 : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
  rw [s, h0, Int.cast_zero, mul_zero, zero_add, h1, one_div_one_div]

/-- Step 1. `s(R(x)) = L(s(x))`. -/
lemma s_right {x : ℚ} (hx : 0 < x) : s (1 + x) = s x / (1 + s x) := by
  have hf : ⌊1 + x⌋ = ⌊x⌋ + 1 := by rw [add_comm, Int.floor_add_one]
  -- `1 / s(x)` is positive
  have hpos : 0 < 2 * (⌊x⌋ : ℚ) + 1 - x := by
    have h1 : (0 : ℚ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx.le
    linarith [Int.lt_floor_add_one x]
  have left : s (1 + x) = 1 / (2 * (⌊x⌋ : ℚ) + 2 - x) := by
    rw [s, hf]
    push_cast
    congr 1
    ring
  have right : s x / (1 + s x) = 1 / (2 * (⌊x⌋ : ℚ) + 2 - x) := by
    have h2 : 2 * (⌊x⌋ : ℚ) + 2 - x = 1 + (2 * (⌊x⌋ : ℚ) + 1 - x) := by ring
    rw [s, h2]
    generalize 2 * (⌊x⌋ : ℚ) + 1 - x = d at hpos
    field_simp
    ring
  rw [left, right]

/-! ### Rows -/

lemma children_get (l : List (List Bool)) (j : ℕ) :
    (l.flatMap fun p => [false :: p, true :: p])[2 * j]? = l[j]?.map (false :: ·) ∧
    (l.flatMap fun p => [false :: p, true :: p])[2 * j + 1]? = l[j]?.map (true :: ·) := by
  induction l generalizing j with
  | nil => simp
  | cons p l ih =>
    cases j with
    | zero => simp
    | succ j =>
      have := ih j
      simpa [List.flatMap_cons, Nat.mul_succ] using this

/-- Step 4. The `j` entries before an entry have `2j` children, which stand before its own. -/
lemma rows_succ (k j : ℕ) : (rows (k + 1))[2 * j]? = (rows k)[j]?.map (false :: ·) ∧
    (rows (k + 1))[2 * j + 1]? = (rows k)[j]?.map (true :: ·) := children_get _ j

/-- The row with the number `k` of the atom has `2^(k-1)` entries. -/
lemma length_rows (k : ℕ) : (rows k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rows, ih, pow_succ]

/-- Step 2. In every row `s` leads from each entry to its right neighbour. -/
lemma neighbour (k : ℕ) : ∀ i p q, (rows k)[i]? = some p → (rows k)[i + 1]? = some q →
    s (label p) = label q := by
  induction k with
  | zero =>
    intro i p q _ h
    simp [rows] at h
  | succ k ih =>
    intro i p q hp hq
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [(rows_succ k a).1, Option.map_eq_some_iff] at hp
      rw [(rows_succ k a).2, Option.map_eq_some_iff] at hq
      obtain ⟨u, hu, rfl⟩ := hp
      obtain ⟨v, hv, rfl⟩ := hq
      obtain rfl : u = v := Option.some.inj (hu.symm.trans hv)
      rw [label_left, label_right, s_left (label_pos u)]
    · rw [(rows_succ k a).2, Option.map_eq_some_iff] at hp
      rw [show 2 * a + 1 + 1 = 2 * (a + 1) by ring, (rows_succ k (a + 1)).1,
        Option.map_eq_some_iff] at hq
      obtain ⟨u, hu, rfl⟩ := hp
      obtain ⟨v, hv, rfl⟩ := hq
      rw [label_right, s_right (label_pos u), ih a u v hu hv, label_left]

/-- Step 3. The first entry of a row; with the row number `k + 1` it is `1 / (k + 1)`. -/
lemma first_entry (k : ℕ) : ∃ p, (rows k)[0]? = some p ∧ label p = 1 / ((k : ℚ) + 1) := by
  induction k with
  | zero => exact ⟨[], rfl, by rw [label_eq]; simp [node]⟩
  | succ k ih =>
    obtain ⟨p, hp, e⟩ := ih
    refine ⟨false :: p, by simpa [hp] using (rows_succ k 0).1, ?_⟩
    rw [label_left, e]
    push_cast
    field_simp

/-- Step 3. The last entry of a row; with the row number `k + 1` it is `k + 1`. -/
lemma last_entry (k : ℕ) : ∃ p, (rows k)[2 ^ k - 1]? = some p ∧ label p = (k : ℚ) + 1 := by
  induction k with
  | zero => exact ⟨[], rfl, by rw [label_eq]; simp [node]⟩
  | succ k ih =>
    obtain ⟨p, hp, e⟩ := ih
    refine ⟨true :: p, ?_, ?_⟩
    · have h : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        have := Nat.one_le_two_pow (n := k)
        rw [pow_succ]
        omega
      rw [h, (rows_succ k _).2, hp]
      rfl
    · rw [label_right, e]
      push_cast
      ring

/-- Step 3. `s(k) = 1 / (k + 1)`. -/
lemma s_nat (k : ℕ) : s (k : ℚ) = 1 / ((k : ℚ) + 1) := by
  rw [s, Int.floor_natCast, Int.cast_natCast]
  congr 1
  ring

/-! ### Step 4 -/

lemma row_of {k j k' j' : ℕ} (hj : j < 2 ^ k) (hj' : j' < 2 ^ k') (h : 2 ^ k + j = 2 ^ k' + j') :
    k = k' ∧ j = j' := by
  have e : ∀ {a b : ℕ}, b < 2 ^ a → Nat.log 2 (2 ^ a + b) = a := fun {a b} hb =>
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have hk : k = k' := by rw [← e hj, ← e hj', h]
  subst hk
  exact ⟨rfl, by omega⟩

/-- Every number `n ≥ 1` belongs to exactly one entry. -/
lemma entry_unique {n : ℕ} {p q : List Bool} (hp : EntryAt n p) (hq : EntryAt n q) : p = q := by
  obtain ⟨k, j, rfl, hj, h⟩ := hp
  obtain ⟨k', j', e, hj', h'⟩ := hq
  obtain ⟨rfl, rfl⟩ := row_of hj hj' e
  exact Option.some.inj (h.symm.trans h')

/-- Step 4. The children of the entry `n` have the numbers `2n` and `2n + 1`. -/
lemma children {n : ℕ} {p : List Bool} (h : EntryAt n p) :
    EntryAt (2 * n) (false :: p) ∧ EntryAt (2 * n + 1) (true :: p) := by
  obtain ⟨k, j, rfl, hj, h⟩ := h
  refine ⟨⟨k + 1, 2 * j, by ring, by rw [pow_succ]; omega, ?_⟩,
    ⟨k + 1, 2 * j + 1, by ring, by rw [pow_succ]; omega, ?_⟩⟩
  · rw [(rows_succ k j).1, h]; rfl
  · rw [(rows_succ k j).2, h]; rfl

/-- Every place has a number. -/
lemma has_number (p : List Bool) : ∃ n, EntryAt n p := by
  induction p with
  | nil => exact ⟨1, 0, 0, rfl, by norm_num, rfl⟩
  | cons b p ih =>
    obtain ⟨n, hn⟩ := ih
    cases b
    · exact ⟨_, (children hn).1⟩
    · exact ⟨_, (children hn).2⟩

/-- A number below the root comes from the parent. -/
lemma parent {n : ℕ} {b : Bool} {p : List Bool} (h : EntryAt n (b :: p)) :
    ∃ m, EntryAt m p ∧ n = 2 * m + b.toNat := by
  obtain ⟨k, j, rfl, hj, h⟩ := h
  cases k with
  | zero =>
    obtain rfl : j = 0 := by simpa using hj
    simp [rows] at h
  | succ k =>
    rw [pow_succ] at hj
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [(rows_succ k a).1, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨2 ^ k + a, ⟨k, a, rfl, by omega, hu⟩, by simp; ring⟩
    · rw [(rows_succ k a).2, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, e⟩ := h
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨2 ^ k + a, ⟨k, a, rfl, by omega, hu⟩, by simp; ring⟩

lemma root_number {n : ℕ} (h : EntryAt n []) : n = 1 := by
  obtain ⟨k, j, rfl, hj, h⟩ := h
  cases k with
  | zero =>
    obtain rfl : j = 0 := by simpa using hj
    rfl
  | succ k =>
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [(rows_succ k a).1, Option.map_eq_some_iff] at h
      obtain ⟨u, -, e⟩ := h
      cases e
    · rw [(rows_succ k a).2, Option.map_eq_some_iff] at h
      obtain ⟨u, -, e⟩ := h
      cases e

/-- No place has two numbers. -/
lemma number_unique {p : List Bool} : ∀ {m n : ℕ}, EntryAt m p → EntryAt n p → m = n := by
  induction p with
  | nil => exact fun hm hn => (root_number hm).trans (root_number hn).symm
  | cons b p ih =>
    intro m n hm hn
    obtain ⟨m', hm', rfl⟩ := parent hm
    obtain ⟨n', hn', rfl⟩ := parent hn
    rw [ih hm' hn']

/-- Steps 2 and 3 together: the sequence reads the tree row by row. -/
lemma reads {x : ℕ → ℚ} (h1 : x 1 = 1)
    (hs : ∀ n, 1 ≤ n → x (n + 1) = 1 / (2 * (⌊x n⌋ : ℚ) + 1 - x n)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ p, EntryAt n p ∧ x n = label p := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨[], ⟨0, 0, rfl, by norm_num, rfl⟩, by rw [h1, label_eq]; simp [node]⟩
  | succ n hn ih =>
    obtain ⟨p, ⟨k, j, rfl, hj, hp⟩, e⟩ := ih
    have step : x (2 ^ k + j + 1) = s (label p) := by rw [hs _ hn, e]; rfl
    by_cases hlast : j + 1 < 2 ^ k
    · obtain ⟨q, hq⟩ : ∃ q, (rows k)[j + 1]? = some q :=
        ⟨_, List.getElem?_eq_getElem (by rw [length_rows]; exact hlast)⟩
      exact ⟨q, ⟨k, j + 1, by ring, hlast, hq⟩, by rw [step, neighbour k j p q hp hq]⟩
    · obtain ⟨l, hl, el⟩ := last_entry k
      obtain ⟨f, hf, ef⟩ := first_entry (k + 1)
      have hj' : j = 2 ^ k - 1 := by omega
      obtain rfl : p = l := by
        rw [hj'] at hp
        exact Option.some.inj (hp.symm.trans hl)
      refine ⟨f, ⟨k + 1, 0, by rw [pow_succ]; omega, by positivity, hf⟩, ?_⟩
      have := s_nat (k + 1)
      push_cast at this ef
      rw [step, el, this, ef]

/-- `set.match.next-fraction.proof`. Let `x₁ = 1` and `xₙ₊₁ = 1 / (2⌊xₙ⌋ + 1 - xₙ)`.
(a) All `xₙ` are positive, and every positive rational number is `xₙ` for exactly one `n ≥ 1`.
(b) The numbers `n ≥ 1` correspond to the places of the tree, row by row; the place `p` with the
number `n` carries the fraction `xₙ`, and its children have the numbers `2n` and `2n + 1`. -/
theorem next_fraction (x : ℕ → ℚ) (h1 : x 1 = 1)
    (hs : ∀ n, 1 ≤ n → x (n + 1) = 1 / (2 * (⌊x n⌋ : ℚ) + 1 - x n)) :
    -- (a)
    ((∀ n, 1 ≤ n → 0 < x n) ∧ ∀ q : ℚ, 0 < q → ∃! n, 1 ≤ n ∧ x n = q) ∧
    -- (b)
    ((∀ n, 1 ≤ n → ∃! p, EntryAt n p) ∧ (∀ p, ∃! n, EntryAt n p) ∧
      (∀ n p, EntryAt n p → 1 ≤ n ∧ x n = label p) ∧
      ∀ n p, EntryAt n p → EntryAt (2 * n) (false :: p) ∧ EntryAt (2 * n + 1) (true :: p)) := by
  have ge : ∀ {n p}, EntryAt n p → 1 ≤ n := by
    rintro _ p ⟨k, j, rfl, -, -⟩
    have := Nat.one_le_two_pow (n := k)
    omega
  have val : ∀ n p, EntryAt n p → 1 ≤ n ∧ x n = label p := by
    intro n p h
    obtain ⟨q, hq, e⟩ := reads h1 hs n (ge h)
    exact ⟨ge h, by rw [e, entry_unique h hq]⟩
  refine ⟨⟨fun n hn => ?_, fun q hq => ?_⟩, fun n hn => ?_, fun p => ?_, val,
    fun n p h => children h⟩
  · obtain ⟨p, -, e⟩ := reads h1 hs n hn
    rw [e]
    exact label_pos p
  · obtain ⟨p, hp, uniq⟩ := rationals.2 q hq
    obtain ⟨n, hn⟩ := has_number p
    refine ⟨n, ⟨ge hn, (val n p hn).2.trans hp⟩, ?_⟩
    rintro m ⟨hm, em⟩
    obtain ⟨p', hp', e'⟩ := reads h1 hs m hm
    obtain rfl := uniq p' (e'.symm.trans em)
    exact number_unique hp' hn
  · obtain ⟨p, hp, -⟩ := reads h1 hs n hn
    exact ⟨p, hp, fun q hq => entry_unique hq hp⟩
  · obtain ⟨n, hn⟩ := has_number p
    exact ⟨n, hn, fun m hm => number_unique hm hn⟩

/-- Remark. From the root to `22/7` lead six steps to the left and three to the right, and its
number is `1000000111` in the binary system, that is `519`. -/
theorem remark :
    label [true, true, true, false, false, false, false, false, false] = 22 / 7 ∧
    EntryAt 519 [true, true, true, false, false, false, false, false, false] ∧
    519 = 0b1000000111 := by
  refine ⟨by rw [label_eq]; norm_num [node], ?_, by norm_num⟩
  have h : EntryAt 1 [] := ⟨0, 0, rfl, by norm_num, rfl⟩
  exact (children (children (children (children (children (children (children (children
    (children h).1).1).1).1).1).1).2).2).2

end Arche.Lessons.Next.N8Sizes.NextFraction
