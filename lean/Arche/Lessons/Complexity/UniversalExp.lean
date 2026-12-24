import Arche.Lessons.Complexity.UniversalDiagonal
import Mathlib.Data.Set.Finite.List

/-!
# Two machines for step 3 of `logic.complexity.hierarchy.proof`

A machine that writes `8^(n+1)` marks in at most `200 · 8^(n+1)` steps, and the machine that knows
the answers for short inputs by heart.
-/

namespace Arche.Lessons.Complexity.UniversalExp

open TapeMachine UniversalCore UniversalDiagonal

/-! ### The clock -/

abbrev StC := Store Bool (Option Bool) Unit
abbrev PrC := Prog Bool (Option Bool) Unit

/-- Two tapes `A` and `B`, and the position `h` on the input. -/
def two (h : ℤ) (A B : Tape (Option Bool)) : StC := ⟨(), h, fun k => if k then B else A⟩

/-- Write `a`, `b` on the two tapes and move the heads. -/
def wr (i : SignType) (a b : Option Bool) (d e : SignType) : Action Bool (Option Bool) Unit :=
  ⟨(), i, fun k => if k then b else a, fun k => if k then e else d⟩

lemma two_wr {h : ℤ} {A B : Tape (Option Bool)} {i : SignType} {a b : Option Bool}
    {d e : SignType} :
    (two h A B).apply (wr i a b d e) = two (h + i) (A.act a d) (B.act b e) := by
  unfold Store.apply two wr
  congr 1
  funext k; cases k <;> rfl

lemma cnt_pop (n : ℕ) : (cnt (n + 1)).act none (-1) = cnt n := by
  ext1
  · simpa [cnt, Tape.act] using marks_pop n
  · simp [cnt, Tape.act]; ring

/-- The tape with `n` marks and the head behind them. -/
def pile (n : ℕ) : Tape (Option Bool) := ⟨marks n, n⟩

lemma pile_push (n : ℕ) : (pile n).act (some true) 1 = pile (n + 1) := by
  ext1
  · simpa [pile, Tape.act] using marks_push n
  · simp [pile, Tape.act]

/-- Replace `a` marks on `A` by `2a` marks, by way of `B`. -/
def double : PrC := .seq
  (.loop (fun _ _ r => r false == some true)
    (.seq (.act fun _ _ _ => wr 0 none (some true) (-1) 1)
      (.act fun _ _ r => wr 0 (r false) (some true) 0 1)))
  (.seq (.act fun _ _ r => wr 0 (r false) (r true) 1 (-1))
    (.seq (.loop (fun _ _ r => r true == some true)
      (.act fun _ _ _ => wr 0 (some true) none 1 (-1)))
      (.act fun _ _ r => wr 0 (r false) (r true) (-1) 1)))

variable {x : List Bool} {h : ℤ}

lemma read_false {A B : Tape (Option Bool)} : (two h A B).reads false = A.read := rfl
lemma read_true {A B : Tape (Option Bool)} : (two h A B).reads true = B.read := rfl

lemma double_spec (a : ℕ) :
    Triple x (· = two h (cnt a) (pile 0)) double (7 * a + 4)
      (· = two h (cnt (2 * a)) (pile 0)) := by
  have z : ∀ h : ℤ, h + ((0 : SignType) : ℤ) = h := fun h => by simp
  have turn : ∀ (n : ℕ), (cnt 0).act (cnt 0).read 1 = pile 0 ∧
      (pile n).act (pile n).read (-1) = cnt n ∧ (pile n).act (pile n).read 0 = pile n := fun n => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [act_read] <;> simp [cnt, pile, sub_eq_add_neg]
  have A₁ := Triple.loop_const (x := x) (c := fun _ _ r => r false == some true)
    (p := .seq (.act fun _ _ _ => wr 0 none (some true) (-1) 1)
      (.act fun _ _ r => wr 0 (r false) (some true) 0 1))
    (fun i => (· = two h (cnt (a - i)) (pile (2 * i)))) a 2
    (fun i hi s e => by
      subst e
      simp only [Store.check, read_false, cnt_read]; rw [ite_eq_right (by omega)]; rfl)
    (fun s e => by subst e; simp [Store.check, read_false, cnt_read])
    (fun i hi => (Triple.act (Z := (· = two h (cnt (a - (i + 1))) (pile (2 * i + 1))))
        fun s e => by
          subst e
          obtain ⟨m, hm⟩ : ∃ m, a - i = m + 1 := ⟨a - i - 1, by omega⟩
          rw [Store.fire, two_wr, hm, cnt_pop, pile_push, z]
          congr 2; omega).seq
      (Triple.act fun s e => by
        subst e
        rw [Store.fire, two_wr, read_false, act_read, pile_push, z]
        congr 1; simp [cnt]))
  have A₂ := Triple.loop_const (x := x) (c := fun _ _ r => r true == some true)
    (p := .act fun _ _ _ => wr 0 (some true) none 1 (-1))
    (fun i => (· = two h (pile i) (cnt (2 * a - i)))) (2 * a) 1
    (fun i hi s e => by
      subst e
      simp only [Store.check, read_true, cnt_read]; rw [ite_eq_right (by omega)]; rfl)
    (fun s e => by subst e; simp [Store.check, read_true, cnt_read])
    (fun i hi => Triple.act fun s e => by
      subst e
      obtain ⟨m, hm⟩ : ∃ m, 2 * a - i = m + 1 := ⟨2 * a - i - 1, by omega⟩
      rw [Store.fire, two_wr, hm, cnt_pop, pile_push, z]
      congr 2; omega)
  refine (A₁.seq ((Triple.act fun s e => ?_).seq (A₂.seq (Triple.act fun s e => ?_)))).weaken
    (fun s e => by simpa using e) (by omega) fun _ h => h
  · subst e
    rw [Nat.sub_self, Store.fire, two_wr, read_false, read_true, (turn 0).1, (turn _).2.1, z]
    simp
  · subst e
    rw [Nat.sub_self, Store.fire, two_wr, read_false, read_true, (turn 0).1, (turn _).2.1, z]

/-- One mark, then eight times as many; and again for each symbol of the input. -/
def eights : PrC := .seq (.act fun _ _ r => wr 0 (some true) (r true) 0 0)
  (.seq (double.rep 3) (.loop (fun _ i _ => i != none)
    (.seq (double.rep 3) (.act fun _ _ r => wr 1 (r false) (r true) 0 0))))

lemma eight_spec (a : ℕ) :
    Triple x (· = two h (cnt a) (pile 0)) (double.rep 3) (84 * a + 13)
      (· = two h (cnt (8 * a)) (pile 0)) := by
  refine (Triple.rep (fun i => (· = two h (cnt (2 ^ i * a)) (pile 0))) 3 (28 * a + 4)
    fun i hi => ?_).weaken (by simp) (by omega) (by norm_num)
  have : 2 ^ i ≤ 4 := by interval_cases i <;> norm_num
  refine (double_spec (2 ^ i * a)).weaken (fun _ h => h) ?_ fun s e => ?_
  · have := Nat.mul_le_mul_right a this; omega
  · rw [e, pow_succ]; congr 2; ring

lemma sum_bound (n : ℕ) :
    ∑ i ∈ Finset.range n, (84 * 8 ^ (i + 1) + 13 + 1 + 1) ≤ 99 * 8 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ 8 (n + 1)]
    have : 1 ≤ 8 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma eights_spec : Triple x (· = two 0 (pile 0) (pile 0)) eights (200 * 8 ^ (x.length + 1))
    (· = two x.length (cnt (8 ^ (x.length + 1))) (pile 0)) := by
  have st : ∀ T : Tape (Option Bool), T.act T.read 0 = T := act_stay
  have A₁ : Triple x (· = two 0 (pile 0) (pile 0))
      (.act fun _ _ r => wr 0 (some true) (r true) 0 0) 1 (· = two 0 (cnt 1) (pile 0)) :=
    Triple.act fun s e => by
      subst e
      rw [Store.fire, two_wr, read_true, st]
      congr 1
      ext1
      · simpa [cnt, pile, Tape.act] using marks_push 0
      · simp [cnt, pile, Tape.act]
  have A₂ := Triple.loop (x := x) (c := fun _ i _ => i != none)
    (p := .seq (double.rep 3) (.act fun _ _ r => wr 1 (r false) (r true) 0 0))
    (fun i => (· = two (i : ℤ) (cnt (8 ^ (i + 1))) (pile 0))) x.length
    (fun i => 84 * 8 ^ (i + 1) + 13 + 1)
    (fun i hi s e => by
      subst e
      simp only [Store.check, two, bne_iff_ne]
      exact Option.isSome_iff_ne_none.1 (inputCell_isSome.2 (by omega)))
    (fun s e => by subst e; simp [Store.check, two, inputCell_nat])
    (fun i hi => (eight_spec (8 ^ (i + 1))).seq (Triple.act fun s e => by
      subst e
      rw [Store.fire, two_wr, read_false, read_true, st, st]
      congr 2; ring))
  refine (A₁.seq ((eight_spec 1).seq (A₂.weaken (by simp) le_rfl fun _ h => h))).weaken
    (fun _ h => h) ?_ fun _ h => h
  have := sum_bound x.length
  have : 8 ≤ 8 ^ (x.length + 1) := Nat.le_self_pow (by omega) 8
  omega

lemma ncard_marks (n : ℕ) : {z | marks n z = some true}.ncard = n := by
  have : {z | marks n z = some true} = ((Finset.Ico (0 : ℤ) n : Finset ℤ) : Set ℤ) := by
    ext z; simp [marks]
  rw [this, Set.ncard_coe_finset]; simp

/-- `8^(n+1)` marks can be written in `O(8^(n+1))` steps. -/
theorem clock_eight : Clock fun n => 8 ^ (n + 1) := by
  refine ⟨eights.compile none () fun _ => true, false, some true, 200, by simp [Prog.compile],
    fun x => ?_⟩
  obtain ⟨n, t, hn, ev, e⟩ := eights_spec (x := x) _ rfl
  subst e
  have run := compile_run ev none () fun _ => true
  have hi : (two 0 (pile 0) (pile 0)).at (some eights.entry) =
      (eights.compile none () fun _ => true).init := by
    have m0 : pile 0 = ⟨fun _ => none, 0⟩ := by
      ext z
      · simp only [pile, marks]; rw [ite_eq_right (by omega)]
      · rfl
    rw [m0]; unfold two Store.at Machine.init; congr 1; funext k; cases k <;> rfl
  rw [hi] at run
  refine ⟨n, hn, ?_, ?_⟩
  · unfold Machine.run; rw [run]; rfl
  · unfold Machine.run; rw [run]; exact ncard_marks _

/-! ### Answers that are stored -/

section
variable (M : Machine) (N : ℕ)

/-- The memory: the first symbols of the input, at most `N` of them; the number of steps for the way
back; the state of `M`. -/
abbrev Seen := {l : List Bool // l.length ≤ N} × Fin (N + 1) × M.Q

instance : Finite {l : List Bool // l.length ≤ N} := (List.finite_length_le Bool N).to_subtype

/-- Read the next symbol. -/
def readOn : Rule M.K M.Γ (Seen M N) (Seen M N) := fun m i r =>
  ⟨(if h : (m.1.1 ++ i.toList).length ≤ N then ⟨m.1.1 ++ i.toList, h⟩ else m.1, m.2), 1, r,
    fun _ => 0⟩

/-- Go back to the beginning of the input, then work like `M`. -/
def backAndRun : Rule M.K M.Γ (Seen M N) (Seen M N) := fun m i r =>
  if (m.2.1 : ℕ) = 0 then ⟨(m.1, m.2.1, (M.move m.2.2 i r).next), (M.move m.2.2 i r).inMove,
    (M.move m.2.2 i r).write, (M.move m.2.2 i r).move⟩
  else ⟨(m.1, ⟨m.2.1 - 1, by omega⟩, m.2.2), -1, r, fun _ => 0⟩

/-- Read at most `N` symbols; if there are no more, the answer is known; otherwise go back and run
`M`. -/
def learned : Prog M.K M.Γ (Seen M N) := .seq
  (.loop (fun m i _ => i != none && decide (m.1.1.length < N)) (.act (readOn M N)))
  (.loop (fun m _ _ =>
      decide (m.1.1.length = N) && (decide ((m.2.1 : ℕ) ≠ 0) || M.out m.2.2 == none))
    (.act (backAndRun M N)))

open Classical in
/-- The machine that has learned the answers for the inputs shorter than `N`. -/
noncomputable def wise (L : Set (List Bool)) : Machine :=
  (learned M N).compile M.blank (⟨[], by simp⟩, Fin.last N, M.start) fun m =>
    if m.1.1.length < N then decide (m.1.1 ∈ L) else (M.out m.2.2).getD false

variable {M}

/-- A machine for `L` can be changed so that it needs at most `2n+2` steps for the inputs of length
`n < N`. For the others it reads `N` symbols and returns, and then works as before. -/
theorem stored {L : Set (List Bool)} {t : ℕ → ℕ} (hM : M.DecidesIn L t) :
    InTime L fun n => if n < N then 2 * n + 2 else 4 * N + 2 * t n + 2 := by
  classical
  refine ⟨wise M N L, fun x => ?_⟩
  -- the first loop
  let s : ℕ → Store M.K M.Γ (Seen M N) := fun i =>
    ⟨(⟨(x.take i).take N, by simp⟩, Fin.last N, M.start), i, M.init.tape⟩
  have A := Triple.loop_const (x := x)
    (c := fun m i _ => i != none && decide (m.1.1.length < N)) (p := .act (readOn M N))
    (fun i => (· = s i)) (min x.length N) 1
    (fun i hi v e => by
      subst e
      simp only [Store.check, s, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      refine ⟨Option.isSome_iff_ne_none.1 (inputCell_isSome.2 (by omega)), ?_⟩
      simp only [List.length_take]; omega)
    (fun v e => by
      subst e
      simp only [Store.check, s, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      rcases le_total x.length N with h | h
      · left; rw [min_eq_left h, inputCell_nat]; simp
      · right; simp only [List.length_take]; omega)
    (fun i hi => Triple.act fun v e => by
      subst e
      have hx : inputCell x (i : ℤ) = some x[i] := by
        rw [inputCell_nat, List.getElem?_eq_getElem]
      have hl : (x.take i).take N ++ (inputCell x (i : ℤ)).toList = (x.take (i + 1)).take N := by
        rw [hx, List.take_take, List.take_take, min_eq_right (by omega), min_eq_right (by omega),
          List.take_succ_eq_append_getElem (by omega)]
        rfl
      ext1
      · simp only [Store.fire, Store.apply, readOn, s, hl]
        rw [dite_eq_left (by simp)]
      · simp [Store.fire, Store.apply, readOn, s]
      · funext k; exact act_stay _)
  obtain ⟨n₁, _, le₁, ev₁, rfl⟩ := A (s 0) rfl
  have hs : (s (min x.length N)).mem.1.1 = x.take N := by
    simp only [s, List.take_take]
    rcases le_total x.length N with h | h
    · rw [List.take_of_length_le (by omega), List.take_of_length_le h]
    · congr 1; omega
  have hi : (s 0).at (some (learned M N).entry) = (wise M N L).init := by
    unfold Machine.init
    refine Store.ext (Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)) rfl rfl
    simp [s, Store.at, wise, Prog.compile]
  by_cases short : x.length < N
  · have ev := ev₁.seq (Eval.loop_false (p := .act (backAndRun M N)) (c := fun m _ _ =>
      decide (m.1.1.length = N) && (decide ((m.2.1 : ℕ) ≠ 0) || M.out m.2.2 == none)) (by
        simp only [Store.check, hs, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left; simp only [List.length_take]; omega))
    have run : (wise M N L).StopsFrom x ((s 0).at (some (learned M N).entry)) _ _ :=
      compile_stops ev _ _ _
    rw [hi] at run
    simp only [hs, List.take_of_length_le short.le, short, ite_true] at run ⊢
    exact ⟨_, run.mono (by omega), by simp⟩
  · obtain ⟨b, stop, hb⟩ := hM x
    -- the second loop
    let u : ℕ → Store M.K M.Γ (Seen M N) := fun i =>
      ⟨((s (min x.length N)).mem.1, ⟨N - i, by omega⟩, (M.run x (i - N)).mem),
        (N - i : ℕ) + (M.run x (i - N)).inp, (M.run x (i - N)).tape⟩
    have hl : (s (min x.length N)).mem.1.1.length = N := by
      rw [hs, List.length_take]; omega
    have hu : s (min x.length N) = u 0 := by
      ext1
      · simp only [u]; rw [Nat.zero_sub]; rfl
      · simp only [u, s, Machine.run, Nat.zero_sub, Function.iterate_zero, id, Machine.init]; omega
      · simp only [u]; rw [Nat.zero_sub]; rfl
    obtain ⟨i, hi', out, -, ev₂⟩ := loop_first (x := x) (c := fun m _ _ =>
        decide (m.1.1.length = N) && (decide ((m.2.1 : ℕ) ≠ 0) || M.out m.2.2 == none))
      (f := backAndRun M N) u (N + t x.length)
      (fun i hc => by
        simp only [Store.check, u, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hc
        by_cases h : N - i = 0
        · have o : M.out (M.run x (i - N)).mem = none := by
            rcases hc.2 with h' | h'
            · exact absurd h h'
            · exact h'
          have e : M.run x (i + 1 - N) = (M.run x (i - N)).fire x M.move := by
            rw [show i + 1 - N = i - N + 1 by omega, ← Machine.next_of_none o]
            exact Function.iterate_succ_apply' _ _ _
          have h' : N - (i + 1) = 0 := by omega
          simp only [u, e, h, h', Store.fire, backAndRun, ite_true, Store.apply, Nat.cast_zero,
            zero_add]
          rfl
        · have e : i - N = 0 := by omega
          have e' : i + 1 - N = 0 := by omega
          simp only [Store.fire, u, backAndRun, h, ite_false, Store.apply, e, e']
          ext1
          · simp only [Nat.sub_sub]
          · simp only [SignType.coe_neg_one]; omega
          · funext k; exact act_stay _)
      (by
        simp only [Store.check, u, Bool.and_eq_false_iff, Bool.or_eq_false_iff]
        right
        refine ⟨by simp, ?_⟩
        rw [Nat.add_sub_cancel_left]
        have : M.out (M.run x (t x.length)).mem = some b := stop
        rw [this]; rfl)
    rw [← hu] at ev₂
    have run : (wise M N L).StopsFrom x ((s 0).at (some (learned M N).entry)) _ _ :=
      compile_stops (ev₁.seq ev₂) _ _ _
    rw [hi] at run
    have ans : M.out (M.run x (i - N)).mem = some b := by
      simp only [Store.check, u, hl, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at out
      rcases out with h | ⟨-, h⟩
      · simp at h
      · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (by simpa using h)
        rw [hb']; exact congrArg some (Machine.StopsFrom.unique hb' stop)
    simp only [u, hl, lt_irrefl, ite_false, ans, Option.getD_some] at run
    simp only [short, ite_false]
    exact ⟨b, run.mono (by omega), hb⟩

end

end Arche.Lessons.Complexity.UniversalExp
