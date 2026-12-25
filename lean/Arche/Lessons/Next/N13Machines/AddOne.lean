import Arche.Lessons.Next.N13Machines.Tape
import Mathlib.Data.Nat.Digits.Lemmas

/-! A machine with one tape and three states that adds one. -/
namespace Arche.Lessons.Next.N13Machines.AddOne
open Shared Tape Function

/-- The three states. -/
inductive St
  | r | c | e
  deriving DecidableEq, Fintype

/-- The table of Step 1. The blank is `none`, and `some d` is the digit `d`. -/
def table : St → Option (Fin 10) → Option (Option (Fin 10) × Bool × St)
  | .r, some d => some (some d, true, .r)
  | .r, none => some (none, false, .c)
  | .c, some d => if d = 9 then some (some 0, false, .c) else some (some (d + 1), false, .e)
  | .c, none => some (some 1, false, .e)
  | .e, _ => none

/-- The machine. -/
abbrev M : TapeMachine where
  A := Option (Fin 10)
  Q := St
  finA := inferInstance
  finQ := inferInstance
  blank := none
  table := table

/-- The usual digits of `x`, the last digit first. The number `0` has the one digit `0`. -/
def dig (x : ℕ) : List (Fin 10) :=
  if x = 0 then [0] else (Nat.digits 10 x).map (Fin.ofNat 10)

/-- The number of the digits `9` at the end of `x`. -/
def nines (L : List (Fin 10)) : ℕ := (L.takeWhile (· = 9)).length

/-- The tape with the digits of `L`, the last digit in the cell `p` and the others to the left of
it, and blanks in all other cells. -/
def written (L : List (Fin 10)) (p : ℤ) (i : ℤ) : Option (Fin 10) :=
  if i ≤ p then L[(p - i).toNat]? else none

lemma written_sub (L : List (Fin 10)) (p : ℤ) (k : ℕ) : written L p (p - k) = L[k]? := by
  rw [written, ite_eq_left (by omega)]
  congr 1
  omega

lemma written_right (L : List (Fin 10)) {p i : ℤ} (h : p < i) : written L p i = none := by
  rw [written, ite_eq_right (by omega)]

lemma written_fin (L : List (Fin 10)) (p : ℤ) : {i | written L p i ≠ none}.Finite := by
  refine (Set.finite_Icc (p - L.length) p).subset fun i hi => ?_
  by_contra k
  apply hi
  rw [Set.mem_Icc, not_and_or] at k
  by_cases h : i ≤ p
  · rw [written, ite_eq_left h, List.getElem?_eq_none]
    omega
  · exact written_right L (by omega)

/-- The tape is determined by the cells up to `p` and those after `p`. -/
lemma eq_written {T : ℤ → Option (Fin 10)} {L : List (Fin 10)} {p : ℤ}
    (h : ∀ k : ℕ, T (p - k) = L[k]?) (h' : ∀ i, p < i → T i = none) : T = written L p := by
  funext i
  by_cases k : i ≤ p
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr k)
    obtain rfl : i = p - j := by omega
    rw [h, written_sub]
  · rw [h' i (by omega), written_right L (by omega)]

/-! ### Carrying by hand -/

/-- What one does by hand: the digits `9` at the end become `0`, the digit before them grows by
`1`, and if there is none, a new digit `1` is written in front. -/
def carry : List (Fin 10) → List (Fin 10)
  | [] => [1]
  | d :: L => if d = 9 then 0 :: carry L else (d + 1) :: L

lemma carry_digits (x : ℕ) : carry ((Nat.digits 10 x).map (Fin.ofNat 10)) =
    (Nat.digits 10 (x + 1)).map (Fin.ofNat 10) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [carry]; rfl
    · rw [Nat.digits_def' (by norm_num) hx, Nat.digits_def' (by norm_num) (Nat.succ_pos x),
        List.map_cons, List.map_cons, carry]
      by_cases h : x % 10 = 9
      · rw [ite_eq_left (by simp [h]), ih _ (by omega),
          show (x + 1) / 10 = x / 10 + 1 by omega, show (x + 1) % 10 = 0 by omega]
        rfl
      · rw [ite_eq_right (by simpa [Fin.ext_iff] using h), show (x + 1) / 10 = x / 10 by omega]
        congr 1
        simp only [Fin.ext_iff, Fin.val_add, Fin.val_ofNat, Fin.val_one]
        omega

/-- By hand one gets the digits of `x + 1`. -/
lemma carry_dig (x : ℕ) : carry (dig x) = dig (x + 1) := by
  rw [dig, dig, ite_eq_right (Nat.succ_ne_zero x)]
  split_ifs with h
  · subst h; simp [carry]; rfl
  · exact carry_digits x

/-- `dig x` is the usual way to write `x`: the value is `x`, there is at least one digit, and the
first digit is not `0`, unless `x = 0`. -/
lemma dig_usual (x : ℕ) : Nat.ofDigits 10 ((dig x).map Fin.val) = x ∧ 1 ≤ (dig x).length ∧
    (x ≠ 0 → (dig x).getLast? ≠ some 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [dig]
  have hv : (dig x).map Fin.val = Nat.digits 10 x := by
    rw [dig, ite_eq_right hx, List.map_map]
    refine (List.map_congr_left fun d hd => ?_).trans (List.map_id _)
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
  refine ⟨by rw [hv, Nat.ofDigits_digits], ?_, fun _ h => ?_⟩
  · rw [← List.length_map (f := Fin.val), hv]
    exact List.length_pos_iff.mpr hne
  · have h2 : ((dig x).map Fin.val).getLast? = some 0 := by rw [List.getLast?_map, h]; rfl
    rw [hv, List.getLast?_eq_some_getLast hne, Option.some.injEq] at h2
    exact Nat.getLast_digit_ne_zero 10 hx h2

/-! ### The run -/

/-- The configuration in the state `q` with `L` on the tape, its last digit in `p`, and the head
in `i`. -/
def cfg (q : St) (L : List (Fin 10)) (p i : ℤ) : Cfg M := ⟨q, written L p, written_fin L p, i⟩

/-- The start: the first digit of `x` is in the cell `a`, where the head stands. -/
def start (x : ℕ) (a : ℤ) : Cfg M := cfg .r (dig x) (a + (dig x).length - 1) a

/-- In the state `r` the head walks over the digits: one step for each. -/
lemma walk (L : List (Fin 10)) (a : ℤ) : ∀ j ≤ L.length,
    Steps (step M) j (cfg .r L (a + L.length - 1) a) (cfg .r L (a + L.length - 1) (a + j)) := by
  intro j
  induction j with
  | zero => intro _; simpa using Steps.zero _
  | succ j ih =>
    intro hj
    refine (ih (by omega)).succ ?_
    obtain ⟨d, hd⟩ : ∃ d, written L (a + L.length - 1) (a + j) = some d := by
      rw [written, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)]
      exact ⟨_, rfl⟩
    refine step_eq (a := some d) (d := true) (q := St.r) ?_ rfl ?_ ?_
    · change table .r (written L _ (a + j)) = _
      rw [hd]; rfl
    · change written L _ = update (written L _) (a + j) (some d)
      rw [← hd, update_eq_self]
    · change a + ((j + 1 : ℕ) : ℤ) = a + j + 1
      push_cast; ring

/-- At the blank the machine turns back to the last digit, in the state `c`. -/
lemma turn (L : List (Fin 10)) (a : ℤ) :
    step M (cfg .r L (a + L.length - 1) (a + L.length)) =
      some (cfg .c L (a + L.length - 1) (a + L.length - 1)) := by
  have hb : written L (a + L.length - 1) (a + L.length) = none := written_right L (by omega)
  refine step_eq (a := (none : Option (Fin 10))) (d := false) (q := St.c) ?_ rfl ?_ rfl
  · change table .r (written L _ (a + L.length)) = _
    rw [hb]; rfl
  · change written L _ = update (written L _) (a + L.length) none
    rw [← hb, update_eq_self]

/-- In the state `c` the machine carries: one step for each digit `9` at the end, and one at the
cell before them. The cells to the right of the head are not changed. -/
lemma back (L : List (Fin 10)) : ∀ (k : Cfg M) (p : ℤ), k.state = St.c → k.head = p →
    (∀ j : ℕ, k.tape (p - j) = L[j]?) →
    ∃ k' : Cfg M, Steps (step M) (nines L + 1) k k' ∧ k'.state = St.e ∧
      k'.head = p - nines L - 1 ∧ (∀ j : ℕ, k'.tape (p - j) = (carry L)[j]?) ∧
      ∀ i, p < i → k'.tape i = k.tape i := by
  -- the last step, which writes the symbol `s` and goes to the state `e`
  have last : ∀ (k : Cfg M) (p : ℤ) (s : Fin 10) (R : List (Fin 10)), k.head = p →
      M.table k.state (k.tape k.head) = some (some s, false, St.e) →
      (∀ j : ℕ, k.tape (p - (j + 1 : ℕ)) = R[j]?) →
      ∃ k' : Cfg M, Steps (step M) 1 k k' ∧ k'.state = St.e ∧ k'.head = p - 1 ∧
        (∀ j : ℕ, k'.tape (p - j) = (s :: R)[j]?) ∧ ∀ i, p < i → k'.tape i = k.tape i := by
    rintro k p s R rfl ht hR
    refine ⟨⟨St.e, update k.tape k.head (some s), fin_update k.fin _ _, k.head - 1⟩,
      Steps.one (step_eq ht rfl rfl rfl), rfl, rfl, fun j => ?_, fun i hi =>
        update_of_ne (by omega) _ _⟩
    rcases j with _ | j
    · simp
    · change update k.tape k.head (some s) _ = _
      rw [update_of_ne (by push_cast; omega), hR, List.getElem?_cons_succ]
  induction L with
  | nil =>
    rintro k p hq hp hT
    have h0 : k.tape k.head = none := by simpa [hp] using hT 0
    obtain ⟨k', h1, h2, h3, h4, h5⟩ := last k p 1 [] hp (by rw [hq, h0]; rfl) fun j => by
      rw [hT]; simp
    exact ⟨k', h1, h2, by simpa [nines] using h3, h4, h5⟩
  | cons d L ih =>
    rintro k p hq hp hT
    have h0 : k.tape k.head = some d := by simpa [hp] using hT 0
    by_cases hd : d = 9
    · subst hd
      let m : Cfg M := ⟨St.c, update k.tape k.head (some 0), fin_update k.fin _ _, p - 1⟩
      have hm : step M k = some m :=
        step_eq (a := some 0) (d := false) (q := St.c) (by rw [hq, h0]; rfl) rfl rfl
          (by rw [hp]; rfl)
      have mt : ∀ i, i ≠ p → m.tape i = k.tape i := fun i hi =>
        update_of_ne (by rw [hp]; exact hi) _ _
      have m0 : m.tape p = some 0 := by
        change update k.tape k.head (some 0) p = _
        rw [hp, update_self]
      obtain ⟨k', h1, h2, h3, h4, h5⟩ := ih m (p - 1) rfl rfl fun j => by
        rw [mt _ (by omega), show p - 1 - (j : ℤ) = p - (j + 1 : ℕ) by push_cast; ring, hT,
          List.getElem?_cons_succ]
      have hn : nines (9 :: L) = nines L + 1 := by simp [nines]
      refine ⟨k', ?_, h2, by rw [h3, hn]; push_cast; ring, fun j => ?_, fun i hi => ?_⟩
      · rw [hn, Nat.add_comm (nines L + 1) 1]
        exact (Steps.one hm).trans h1
      · rw [carry, ite_eq_left rfl]
        rcases j with _ | j
        · rw [Nat.cast_zero, sub_zero, h5 p (by omega), m0]; rfl
        · rw [show p - ((j + 1 : ℕ) : ℤ) = p - 1 - j by push_cast; ring, h4,
            List.getElem?_cons_succ]
      · rw [h5 i (by omega), mt i (by omega)]
    · have hn : nines (d :: L) = 0 := by simp [nines, hd]
      obtain ⟨k', h1, h2, h3, h4, h5⟩ := last k p (d + 1) L hp
        (by rw [hq, h0]; exact ite_eq_right hd) fun j => by rw [hT, List.getElem?_cons_succ]
      exact ⟨k', by rw [hn]; exact h1, h2, by simpa [hn] using h3,
        by rw [carry, ite_eq_right hd]; exact h4, h5⟩

/-- Steps 1 and 2 for every `x`, with the first digit in any cell `a`. The last digit of `x + 1`
is where the last digit of `x` was. -/
theorem adds (x : ℕ) (a : ℤ) : ∃ k : Cfg M,
    StopsIn (step M) ((dig x).length + nines (dig x) + 2) (start x a) k ∧ k.state = St.e ∧
    k.tape = written (dig (x + 1)) (a + (dig x).length - 1) := by
  obtain ⟨k, h1, h2, -, h4, h5⟩ := back (dig x)
    (cfg .c (dig x) (a + (dig x).length - 1) (a + (dig x).length - 1)) (a + (dig x).length - 1) rfl rfl
    fun j => written_sub _ _ j
  refine ⟨k, ⟨?_, ?_⟩, h2, eq_written (fun j => by rw [h4, carry_dig]) fun i hi => ?_⟩
  · have := ((walk (dig x) a _ le_rfl).succ (turn (dig x) a)).trans h1
    rwa [show (dig x).length + 1 + (nines (dig x) + 1) = (dig x).length + nines (dig x) + 2 by
      ring] at this
  · simp only [step, h2]; rfl
  · rw [h5 i hi]; exact written_right _ hi

lemma dig_199 : dig 199 = [9, 9, 1] := by norm_num [dig]; rfl
lemma dig_200 : dig 200 = [0, 0, 2] := by norm_num [dig]

/-- x.logic.machines.add-one.solution. The machine has three states. For every `x` with `n` digits
and exactly `z` digits `9` at the end it stops after exactly `n + z + 2` steps with `x + 1` on the
tape and nothing else. For `199` it is at the blank after `3` steps, turns back in the fourth, and
stops after `7` steps with `200` on the tape. -/
theorem solution :
    Nat.card M.Q = 3 ∧
    (∀ (x n z : ℕ) (a : ℤ), (dig x).length = n → nines (dig x) = z →
      ∃ k : Cfg M, StopsIn (step M) (n + z + 2) (start x a) k ∧
        k.tape = written (dig (x + 1)) (a + n - 1)) ∧
    Steps (step M) 3 (start 199 0) (cfg .r [9, 9, 1] 2 3) ∧
    Steps (step M) 4 (start 199 0) (cfg .c [9, 9, 1] 2 2) ∧
    ∃ k : Cfg M, StopsIn (step M) 7 (start 199 0) k ∧ k.tape = written [0, 0, 2] 2 := by
  have w := walk (dig 199) 0 _ le_rfl
  have t := w.succ (turn (dig 199) 0)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Nat.card St = 3
    rw [Nat.card_eq_fintype_card]; rfl
  · rintro x _ _ a rfl rfl
    obtain ⟨k, h1, -, h3⟩ := adds x a
    exact ⟨k, h1, h3⟩
  · simpa [start, dig_199] using w
  · simpa [start, dig_199] using t
  · obtain ⟨k, h1, -, h3⟩ := adds 199 0
    refine ⟨k, ?_, ?_⟩
    · have e : (dig 199).length + nines (dig 199) + 2 = 7 := by rw [dig_199]; decide
      rwa [e] at h1
    · rw [h3, dig_200, dig_199]; norm_num

end Arche.Lessons.Next.N13Machines.AddOne
