import Arche.Lessons.First.W9Counting.Dividing

set_option autoImplicit false

namespace Arche.Developments.HowManyChoices.Claim5

/-!
Certificate for the claim `m5` of `dev.comb.tally.multinomial.how-many-choices`, stated in the section
"The fourth number".

`Selection n k` is the type of the maps `m : Fin n → ℕ` with sum `k`. A row of stars and bars is a list
of `Sign`s.
-/

open Finset Function Arche.Lessons.First.W9Counting.Dividing

/-- The two letters of a row. -/
inductive Sign
  | star
  | bar
  deriving DecidableEq

open Sign (bar)

/-- The row that belongs to a list of numbers `m₁, m₂, …`: `m₁` stars, a bar, `m₂` stars, a bar, and so
on, with no bar after the last stars. -/
def row : List ℕ → List Sign
  | [] => []
  | [a] => List.replicate a Sign.star
  | a :: b :: l => List.replicate a Sign.star ++ bar :: row (b :: l)

/-- One more star at the front. -/
def more : List ℕ → List ℕ
  | [] => []
  | a :: l => (a + 1) :: l

/-- Read off the numbers of stars between the bars. -/
def read : List Sign → List ℕ
  | [] => [0]
  | .star :: s => more (read s)
  | bar :: s => 0 :: read s

/-- At least one number is read off. -/
theorem read_ne_nil (s : List Sign) : read s ≠ [] := by
  induction s with
  | nil => simp [read]
  | cons c s ih =>
    cases c with
    | bar => simp [read]
    | star =>
      cases h : read s with
      | nil => exact absurd h ih
      | cons a l => simp [read, h, more]

/-- One more star in the first number is one more star at the front of the row. -/
theorem row_more (m : List ℕ) (hm : m ≠ []) : row (more m) = Sign.star :: row m := by
  match m with
  | [] => exact absurd rfl hm
  | [a] => simp [more, row, List.replicate_succ]
  | a :: b :: l => simp [more, row, List.replicate_succ]

/-- Reading a row and writing it again gives the same row. -/
theorem row_read (s : List Sign) : row (read s) = s := by
  induction s with
  | nil => simp [read, row]
  | cons c s ih =>
    cases c with
    | star => rw [read, row_more _ (read_ne_nil s), ih]
    | bar =>
      cases h : read s with
      | nil => exact absurd h (read_ne_nil s)
      | cons a l => rw [h] at ih; simp [read, h, row, ih]

/-- Reading `a` stars and then `s` adds `a` to the first number. -/
theorem read_stars (a : ℕ) (s : List Sign) :
    read (List.replicate a Sign.star ++ s) = more^[a] (read s) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, List.cons_append, read, ih, iterate_succ_apply']

/-- Adding `1` to the first number `a` times. -/
theorem more_iterate (a b : ℕ) (l : List ℕ) : more^[a] (b :: l) = (b + a) :: l := by
  induction a with
  | zero => rfl
  | succ a ih => rw [iterate_succ_apply', ih]; rfl

/-- Writing a row and reading it gives the same numbers. -/
theorem read_row (m : List ℕ) (hm : m ≠ []) : read (row m) = m := by
  induction m with
  | nil => exact absurd rfl hm
  | cons a l ih =>
    cases l with
    | nil =>
      have := read_stars a []
      rw [List.append_nil] at this
      rw [row, this, read, more_iterate, zero_add]
    | cons b l => rw [row, read_stars, read, ih (by simp), more_iterate, zero_add]

/-- The number of stars is the sum. -/
theorem count_star (m : List ℕ) : (row m).count Sign.star = m.sum := by
  induction m with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [row]
    | cons b l => simp [row, ih]

/-- There is one bar less than there are numbers. -/
theorem count_bar (m : List ℕ) : (row m).count bar = m.length - 1 := by
  induction m with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [row, List.count_replicate]
    | cons b l => simp [row, List.count_replicate, ih]

/-- The rows of `k` stars and `b` bars. -/
abbrev Row (k b : ℕ) := {s : List Sign // s.count Sign.star = k ∧ s.count bar = b}

/-- The row that belongs to a selection. -/
def rowOf {n k : ℕ} (m : Selection n k) : Row k (n - 1) :=
  ⟨row (List.ofFn m.1), by rw [count_star, List.sum_ofFn, m.2], by rw [count_bar, List.length_ofFn]⟩

/-- Selections and rows correspond one to one. -/
theorem rowOf_bijective {n k : ℕ} (hn : 1 ≤ n) : Bijective (rowOf (n := n) (k := k)) := by
  constructor
  · intro m m' h
    have ne (f : Fin n → ℕ) : List.ofFn f ≠ [] := by
      rw [Ne, List.ofFn_eq_nil_iff]
      omega
    have h' := congrArg (fun s : Row k (n - 1) => read s.1) h
    simp only [rowOf, read_row _ (ne _)] at h'
    exact Subtype.ext (List.ofFn_injective h')
  · rintro ⟨s, hs, hb⟩
    have hl : (read s).length = n := by
      have h1 := count_bar (read s)
      rw [row_read, hb] at h1
      have := List.length_pos_iff.2 (read_ne_nil s)
      omega
    have hsum : (read s).sum = k := by rw [← count_star, row_read, hs]
    subst hl
    refine ⟨⟨fun i => (read s).get i, ?_⟩, Subtype.ext ?_⟩
    · rw [← List.sum_ofFn, List.ofFn_get, hsum]
    · change row (List.ofFn (read s).get) = s
      rw [List.ofFn_get, row_read]

/-- Stars and bars, with the number of the stars below. -/
theorem card_selection (n k : ℕ) (hn : 1 ≤ n) :
    Nat.card (Selection n k) = (n + k - 1).choose k := by
  rw [card_selections n k hn]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- Give each `mᵢ` its `1` at once; then `k - n` are left to be shared out freely. -/
theorem card_positive_eq (n k : ℕ) (hk : n ≤ k) :
    Nat.card {m : Fin n → ℕ // ∑ i, m i = k ∧ ∀ i, 1 ≤ m i} = Nat.card (Selection n (k - n)) := by
  symm
  refine Nat.card_eq_of_bijective (fun m => ⟨fun i => m.1 i + 1, ?_, fun i => Nat.le_add_left 1 _⟩)
    ⟨fun m m' h => ?_, ?_⟩
  · rw [sum_add_distrib, m.2]
    simp
    omega
  · ext i
    simpa using congrFun (congrArg Subtype.val h) i
  · rintro ⟨m, hm, h1⟩
    have e (i) : m i - 1 + 1 = m i := Nat.sub_add_cancel (h1 i)
    refine ⟨⟨fun i => m i - 1, ?_⟩, Subtype.ext (funext e)⟩
    have : ∑ i, (m i - 1 + 1) = k := by simp only [e, hm]
    rw [sum_add_distrib] at this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    change ∑ i, (m i - 1) = k - n
    omega

/-- The claim `m5`. -/
theorem certificate :
    -- "write `m₁` stars, a bar, `m₂` stars, a bar, and so on" is a one-to-one correspondence between
    -- the selections and the rows of `k` stars and `n - 1` bars, which have `n + k - 1` places
    (∀ n k : ℕ, 1 ≤ n →
      Bijective (fun m : {m : Fin n → ℕ // ∑ i, m i = k} =>
        (⟨row (List.ofFn m.1), (rowOf m).2⟩ :
          {s : List Sign // s.count Sign.star = k ∧ s.count bar = n - 1})) ∧
      (∀ m : {m : Fin n → ℕ // ∑ i, m i = k}, (row (List.ofFn m.1)).length = n + k - 1) ∧
      -- and there are `binom (n + k - 1) k` of both
      Nat.card {m : Fin n → ℕ // ∑ i, m i = k} = (n + k - 1).choose k ∧
      Nat.card {s : List Sign // s.count Sign.star = k ∧ s.count bar = n - 1} = (n + k - 1).choose k) ∧
    -- solutions with all `mᵢ ≥ 1`
    (∀ n k : ℕ, 1 ≤ n → n ≤ k →
      Nat.card {m : Fin n → ℕ // ∑ i, m i = k ∧ ∀ i, 1 ≤ m i} = (k - 1).choose (k - n) ∧
      (k - 1).choose (k - n) = (k - 1).choose (n - 1)) := by
  refine ⟨fun n k hn => ⟨rowOf_bijective hn, fun m => ?_, card_selection n k hn, ?_⟩,
    fun n k hn hk => ⟨?_, Nat.choose_symm_of_eq_add (by omega)⟩⟩
  · have key (s : List Sign) : s.length = s.count Sign.star + s.count bar := by
      induction s with
      | nil => rfl
      | cons c s ih => cases c <;> simp [ih] <;> omega
    have h1 : (row (List.ofFn m.1)).count Sign.star = k := (rowOf m).2.1
    have h2 : (row (List.ofFn m.1)).count bar = n - 1 := (rowOf m).2.2
    rw [key, h1, h2]
    omega
  · rw [← Nat.card_eq_of_bijective _ (rowOf_bijective hn), card_selection n k hn]
  · rw [card_positive_eq n k hk, card_selection _ _ hn]
    congr 1
    omega

end Arche.Developments.HowManyChoices.Claim5
