import Arche.Lessons.Complexity.CookLevinMachine

/-!
# The table of a computation

Steps 1 and 3 of `logic.complexity.cook-levin.proof`. The computation of a machine with one tape is
described by a table with the rows `0, …, N`, one for each time, and `2 N + 1` columns for the cells
`-N, …, N`. An entry is the symbol in the cell, and in addition the state if the head is there. An
entry is determined by the three entries over it (`window_lemma`). So a table that fulfils the local
conditions `Good` is the table of a computation that accepts, for some word `w` of length at most `m`
(`table_iff`).
-/

namespace Arche.Lessons.Complexity.CookLevinTable

open Function CookLevinMachine
open TapeMachine (Tape)
open Loops (Word)

variable (M : Mono)

/-- An entry: the symbol, and the state if the head is there. -/
abbrev Entry := M.Γ × Option M.Q

/-- The entry of an empty cell. -/
def void : Entry M := (M.blank, none)

variable {M}

/-- The entry of the cell `z` in a configuration. -/
def entry (s : M.Q × Tape M.Γ) (z : ℤ) : Entry M :=
  (s.2.cells z, if z = s.2.head then some s.1 else none)

/-- The step in the state `q` for the symbol `g`. A machine that has stopped repeats its
configuration. -/
def eff (q : M.Q) (g : M.Γ) : M.Q × M.Γ × SignType :=
  if (M.out q).isSome then (q, g, 0) else M.move q g

lemma next_eq (s : M.Q × Tape M.Γ) : M.next s =
    ((eff s.1 s.2.read).1, s.2.act (eff s.1 s.2.read).2.1 (eff s.1 s.2.read).2.2) := by
  unfold Mono.next eff
  split_ifs
  · rw [UniversalCore.act_read]; simp
  · rfl

/-- The new state, if the head stands at the entry `e` and moves by `d`. -/
def moved (e : Entry M) (d : SignType) : Option M.Q :=
  e.2.bind fun q => if (eff q e.1).2.2 = d then some (eff q e.1).1 else none

/-- The entry that belongs to the three entries over it. -/
def window (a b c : Entry M) : Entry M :=
  (b.2.elim b.1 fun q => (eff q b.1).2.1, (moved a 1).or ((moved b 0).or (moved c (-1))))

lemma moved_none (g : M.Γ) (d : SignType) : moved ((g, none) : Entry M) d = none := rfl

lemma moved_entry (s : M.Q × Tape M.Γ) (z : ℤ) (d : SignType) : moved (entry s z) d =
    if z = s.2.head ∧ (eff s.1 s.2.read).2.2 = d then some (eff s.1 s.2.read).1 else none := by
  by_cases h : z = s.2.head
  · subst h; simp [moved, entry, Tape.read]
  · simp [moved, entry, h]

/-- **The window lemma.** An entry is determined by the three entries over it. -/
theorem window_lemma (s : M.Q × Tape M.Γ) (z : ℤ) :
    entry (M.next s) z = window (entry s (z - 1)) (entry s z) (entry s (z + 1)) := by
  rw [next_eq]
  refine Prod.ext ?_ ?_
  · by_cases h : z = s.2.head
    · subst h; simp [entry, window, Tape.act, Tape.read]
    · simp [entry, window, Tape.act, h]
  · simp only [window, moved_entry]
    generalize eff s.1 s.2.read = e
    simp only [entry, Tape.act]
    rcases e.2.2.trichotomy with h | h | h <;> rw [h]
    · by_cases hz : z = s.2.head + ((-1 : SignType) : ℤ)
      · have : z + 1 = s.2.head := by rw [hz]; simp
        simp [hz]
      · have : ¬ z + 1 = s.2.head := by intro c; apply hz; rw [← c]; simp
        simp only [this, false_and, ite_false]
        refine Eq.trans (ite_eq_right ?_) (by simp)
        exact hz
    · by_cases hz : z = s.2.head <;> simp [hz]
    · by_cases hz : z = s.2.head + ((1 : SignType) : ℤ)
      · have : z - 1 = s.2.head := by rw [hz]; simp
        simp [hz]
      · have : ¬ z - 1 = s.2.head := by intro c; apply hz; rw [← c]; simp
        simp only [this, false_and, ite_false]
        refine Eq.trans (ite_eq_right ?_) (by simp)
        exact hz

/-- After `i` steps the head is at most `i` cells away from its first place. -/
lemma head_bound (s : M.Q × Tape M.Γ) (i : ℕ) : |((M.next)^[i] s).2.head - s.2.head| ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', next_eq]
    generalize (M.next)^[i] s = t at *
    simp only [Tape.act]
    rw [abs_le] at *
    push_cast
    rcases (eff t.1 t.2.read).2.2.trichotomy with h | h | h <;> rw [h] <;> simp <;> omega

/-! ### The conditions -/

/-- The conditions for a single entry of row `0`: a beginning with `x` and the mark, the head at the
first of them; then `m` cells with `0`, `1` or nothing; all other cells are empty. -/
def First (x : Word) (m : ℕ) (z : ℤ) (a : Entry M) : Prop :=
  match lay (content x []) z with
  | some o => a = (M.sym o, if z = 0 then some M.start else none)
  | none => a = void M ∨ (0 ≤ z ∧ z ≤ x.length + m) ∧ ∃ b, a = (M.sym (some b), none)

/-- The cell is one of those for the certificate. -/
def Free (x : Word) (m : ℕ) (z : ℤ) : Prop := x.length < z ∧ z ≤ x.length + m

/-- The entry accepts. -/
def Accepts (a : Entry M) : Prop := ∃ q, a.2 = some q ∧ M.out q = some true

/-- The entry to the left of the column `j`; a place outside the table is treated as empty. -/
def before (r : ℕ → Entry M) (j : ℕ) : Entry M := if j = 0 then void M else r (j - 1)

/-- The entry to the right of the column `j`. -/
def after (N : ℕ) (r : ℕ → Entry M) (j : ℕ) : Entry M := if j = 2 * N then void M else r (j + 1)

/-- The conditions for a table `r`. The column `j` belongs to the cell `j - N`. -/
structure Good (x : Word) (m N : ℕ) (r : ℕ → ℕ → Entry M) : Prop where
  first : ∀ j ≤ 2 * N, First x m (j - N) (r 0 j)
  blanks : ∀ j ≤ 2 * N, Free x m (j - N) → r 0 j = void M → r 0 (j + 1) = void M
  step : ∀ i < N, ∀ j ≤ 2 * N, r (i + 1) j = window (before (r i) j) (r i j) (after N (r i) j)
  last : ∃ j ≤ 2 * N, Accepts (r N j)

/-- A row of cells in which only empty cells follow on an empty cell holds a word. -/
lemma certificate (m : ℕ) (g : ℕ → Option Bool)
    (h : ∀ k, k + 1 < m → g k = none → g (k + 1) = none) :
    ∃ w : Word, w.length ≤ m ∧ ∀ k < m, g k = w[k]? := by
  induction m generalizing g with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ m ih =>
    cases h₀ : g 0 with
    | none =>
      refine ⟨[], by simp, fun k hk => ?_⟩
      induction k with
      | zero => simpa using h₀
      | succ k ihk => simpa using h k hk (by simpa using ihk (by omega))
    | some b =>
      obtain ⟨w, hw, e⟩ := ih (fun k => g (k + 1)) fun k hk => h (k + 1) (by omega)
      refine ⟨b :: w, by simpa using hw, fun k hk => ?_⟩
      cases k with
      | zero => simpa using h₀
      | succ k => simpa using e k (by omega)

lemma lay_content (x w : Word) (z : ℤ) : lay (content x w) z =
    if z ≤ x.length then lay (content x []) z else (w[(z - x.length - 1).toNat]?).map some := by
  unfold lay content
  by_cases h : 0 ≤ z
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast, Nat.cast_le, List.map_nil]
    split_ifs with hn
    · rcases Nat.lt_or_ge n (x.map some).length with h' | h'
      · rw [List.getElem?_append_left h', List.getElem?_append_left h']
      · rw [List.getElem?_append_right h', List.getElem?_append_right h']
        have : n - (x.map some).length = 0 := by simp; omega
        rw [this]; rfl
    · rw [List.getElem?_append_right (by simp; omega)]
      have : n - (x.map some).length = (n - x.length - 1) + 1 := by simp; omega
      rw [this, List.getElem?_cons_succ, List.getElem?_map]
      congr 3; omega
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega)]

lemma lay_first {x : Word} {z : ℤ} : lay (content x []) z = none ↔ z < 0 ∨ x.length < z := by
  unfold lay
  split_ifs with h
  · rw [List.getElem?_eq_none_iff, content_length]; simp; omega
  · simp; omega

lemma entry_init (x w : Word) (z : ℤ) : entry (M.init x w) z =
    ((lay (content x w) z).elim M.blank M.sym, if z = 0 then some M.start else none) := rfl

/-- **Step 3.** There is a table that fulfils the conditions exactly if the machine accepts `x`, mark,
`w` for some word `w` of length at most `m`. -/
theorem table_iff {x : Word} {m N : ℕ} (hN : x.length + m + 1 ≤ N) :
    (∃ r : ℕ → ℕ → Entry M, Good x m N r) ↔
      ∃ w : Word, w.length ≤ m ∧ M.out (M.next^[N] (M.init x w)).1 = some true := by
  have nb (w : Word) {i : ℕ} (hi : i < N) {j : ℕ} (hj : j ≤ 2 * N) :
      let row := fun j : ℕ => entry (M.next^[i] (M.init x w)) (j - N)
      entry (M.next^[i + 1] (M.init x w)) (j - N) = window (before row j) (row j) (after N row j) := by
    intro row
    have hb := abs_le.mp (head_bound (M.init x w) i)
    have h0 : (M.init x w).2.head = 0 := rfl
    rw [h0, sub_zero] at hb
    rw [iterate_succ_apply', window_lemma]
    have e (z : ℤ) (hz : z ≠ (M.next^[i] (M.init x w)).2.head) (a b c : Entry M) :
        window (entry (M.next^[i] (M.init x w)) z) b c = window (void M) b c ∧
        window a b (entry (M.next^[i] (M.init x w)) z) = window a b (void M) := by
      simp [window, entry, hz, moved, void]
    unfold before after
    split_ifs with h₁ h₂ h₂
    · omega
    · rw [(e _ (by omega) (void M) _ _).1]
      congr 2; push_cast; ring
    · rw [(e _ (by omega) _ _ (void M)).2]
      congr 2; omega
    · congr 2
      · omega
      · push_cast; ring
  constructor
  · rintro ⟨r, H⟩
    have hf (k : ℕ) (hk : k < m) : ∃ o : Option Bool,
        r 0 (N + x.length + 1 + k) = o.elim (void M) fun b => (M.sym (some b), none) := by
      have := H.first (N + x.length + 1 + k) (by omega)
      unfold First at this
      rw [lay_first.mpr (by right; push_cast; omega)] at this
      rcases this with h | ⟨-, b, h⟩
      exacts [⟨none, h⟩, ⟨some b, h⟩]
    have ex : ∃ g : ℕ → Option Bool, ∀ k < m, r 0 (N + x.length + 1 + k) =
        (g k).elim (void M) fun b => (M.sym (some b), none) := by
      choose g hg using hf
      exact ⟨fun k => if h : k < m then g k h else none, fun k hk => by simp only [hk, dite_true, hg]⟩
    obtain ⟨g, hg⟩ := ex
    have ne (b : Bool) : ((M.sym (some b), none) : Entry M) ≠ void M := fun h =>
      M.sym_ne _ (congrArg Prod.fst h)
    obtain ⟨w, hw, e⟩ := certificate m g fun k hk h => by
      have h₁ := hg k (by omega)
      have h₂ := hg (k + 1) hk
      rw [h] at h₁
      have := H.blanks _ (by omega) ⟨by push_cast; omega, by push_cast; omega⟩ h₁
      rw [show N + x.length + 1 + k + 1 = N + x.length + 1 + (k + 1) by ring, h₂] at this
      cases h₃ : g (k + 1) with
      | none => rfl
      | some b => rw [h₃] at this; exact absurd this (ne b)
    refine ⟨w, hw, ?_⟩
    have row (i : ℕ) (hi : i ≤ N) : ∀ j ≤ 2 * N, r i j = entry (M.next^[i] (M.init x w)) (j - N) := by
      induction i with
      | zero =>
        intro j hj
        have := H.first j hj
        rw [iterate_zero_apply, entry_init, lay_content]
        unfold First at this
        cases hl : lay (content x []) (j - N) with
        | some o =>
          rw [hl] at this
          have : ¬ ((j : ℤ) - N < 0 ∨ x.length < (j : ℤ) - N) := by rw [← lay_first, hl]; simp
          rw [ite_eq_left (by omega)]
          assumption
        | none =>
          rw [hl] at this
          have hz := lay_first.mp hl
          have h0 : ¬ (j : ℤ) - N = 0 := by omega
          rw [ite_eq_right h0]
          by_cases hc : x.length < (j : ℤ) - N ∧ (j : ℤ) - N ≤ x.length + m
          · rw [ite_eq_right (by omega)]
            obtain ⟨k, rfl⟩ : ∃ k, j = N + x.length + 1 + k := ⟨j - (N + x.length + 1), by omega⟩
            rw [hg k (by omega), e k (by omega)]
            have : ((N + x.length + 1 + k : ℕ) - N - x.length - 1 : ℤ).toNat = k := by omega
            rw [this]
            cases w[k]? <;> rfl
          · have hv : r 0 j = void M := by
              rcases this with h | ⟨h, -⟩
              · exact h
              · exfalso; omega
            rw [hv]
            split_ifs with h
            · rfl
            · rw [List.getElem?_eq_none (by omega)]; rfl
      | succ i ih =>
        intro j hj
        have ih := ih (by omega)
        rw [H.step i (by omega) j hj, nb w (by omega) hj, ih j hj]
        congr 1
        · unfold before; split_ifs
          · rfl
          · exact ih _ (by omega)
        · unfold after; split_ifs
          · rfl
          · exact ih _ (by omega)
    obtain ⟨j, hj, q, h₁, h₂⟩ := H.last
    rw [row N le_rfl j hj] at h₁
    simp only [entry] at h₁
    split_ifs at h₁
    rw [Option.some.inj h₁, h₂]
  · rintro ⟨w, hw, acc⟩
    refine ⟨fun i j => entry (M.next^[i] (M.init x w)) (j - N), ?_, ?_, fun i hi j hj => nb w hi hj, ?_⟩
    · intro j hj
      rw [iterate_zero_apply, entry_init, lay_content]
      unfold First
      cases hl : lay (content x []) (j - N) with
      | some o =>
        have : ¬ ((j : ℤ) - N < 0 ∨ x.length < (j : ℤ) - N) := by rw [← lay_first, hl]; simp
        rw [ite_eq_left (by omega)]; rfl
      | none =>
        have hz := lay_first.mp hl
        have h0 : ¬ (j : ℤ) - N = 0 := by omega
        rw [ite_eq_right h0]
        dsimp only
        split_ifs with h
        · exact .inl rfl
        · cases hk : w[((j : ℤ) - N - x.length - 1).toNat]? with
          | none => exact .inl rfl
          | some b =>
            have := (List.getElem?_eq_some_iff.mp hk).1
            exact .inr ⟨by omega, b, rfl⟩
    · intro j hj ⟨h₁, h₂⟩ hv
      simp only [iterate_zero_apply, entry_init, lay_content x w] at hv ⊢
      rw [ite_eq_right (by omega)] at hv ⊢
      have hl : w.length ≤ ((j : ℤ) - N - x.length - 1).toNat := by
        by_contra h
        rw [List.getElem?_eq_getElem (by omega)] at hv
        exact M.sym_ne _ (congrArg Prod.fst hv)
      rw [List.getElem?_eq_none (by push_cast; omega), ite_eq_right (by push_cast; omega)]
      rfl
    · have hb := abs_le.mp (head_bound (M.init x w) N)
      have h0 : (M.init x w).2.head = 0 := rfl
      rw [h0, sub_zero] at hb
      refine ⟨((M.next^[N] (M.init x w)).2.head + N).toNat, by omega, _, ?_, acc⟩
      simp only [entry]
      rw [ite_eq_left (by omega)]

end Arche.Lessons.Complexity.CookLevinTable
