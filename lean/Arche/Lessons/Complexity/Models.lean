import Arche.Lessons.Complexity.ModelsStack
import Arche.Lessons.Complexity.Universal

/-!
# A tape is two stacks

The other half of the comparison of the two machine models, and the comparison itself. A machine with
tapes is first given one work tape (`Universal.one_tape`). Then the input tape and the work tape are
kept as two stacks each, the symbols to the right and to the left of the head; the symbol under the
head is in the state. A head moves by a push on one stack and a pop on the other, so each step is a
bounded number of steps of the stack machine. Here the words hold bits, and a symbol, which may be
empty, needs two of them.

`inP_iff` : the problems in `P` for the machines with tapes of the atom `logic.complexity.machine` are
exactly those in `P` for Mathlib's stack machines; `inEXP_iff` is the same for `EXP`.
-/

namespace Arche.Lessons.Complexity.Models

open Function TapeMachine Universal UniversalCode TauCeti.Computability
open Turing.TM2 (Stmt stepAux)
open Loops (Word)

/-! ### A tape as two stacks -/

/-- The direction of a side: `true` is the right side. -/
def sgn (s : Bool) : SignType := if s then 1 else -1

/-- The tape `T` has `c` under the head and the symbols `l true`, `l false` on its two sides, from
the head outwards; beyond them it is empty. -/
structure Halves (T : Tape (Option Bool)) (c : Option Bool) (l : Bool → List (Option Bool)) (m : ℕ) :
    Prop where
  cur : T.read = c
  side : ∀ s (j : ℕ), T.cells (T.head + (sgn s : ℤ) * (1 + j)) = (l s)[j]?.join
  len : ∀ s, (l s).length ≤ m

/-- The new halves after a move to the side `s`. -/
def turn (l : Bool → List (Option Bool)) (c : Option Bool) (s : Bool) : Bool → List (Option Bool) :=
  fun s' => if s' = s then (l s).tail else c :: l s'

variable {T : Tape (Option Bool)} {c : Option Bool} {l : Bool → List (Option Bool)} {m : ℕ}

lemma Halves.write (H : Halves T c l m) (a : Option Bool) : Halves (T.act a 0) a l m := by
  refine ⟨by simp [Tape.read, Tape.act], fun s j => ?_, H.len⟩
  rw [← H.side]
  simp only [Tape.act, SignType.coe_zero, add_zero]
  rw [update_of_ne]
  cases s <;> simp [sgn] <;> omega

lemma Halves.move (H : Halves T c l m) (s : Bool) :
    Halves ⟨T.cells, T.head + sgn s⟩ (l s).head?.join (turn l c s) (m + 1) := by
  refine ⟨?_, fun s' j => ?_, fun s' => ?_⟩
  · have := H.side s 0
    simp only [Nat.cast_zero, add_zero, mul_one] at this
    simp [Tape.read, this, List.head?_eq_getElem?]
  · by_cases h : s' = s
    · subst h
      have := H.side s' (j + 1)
      simp only [turn, ite_true, List.getElem?_tail, ← this]
      congr 1; push_cast; ring
    · have e : (sgn s : ℤ) = -(sgn s' : ℤ) := by
        cases s <;> cases s' <;> first | exact absurd rfl h | simp [sgn]
      simp only [turn, h, ite_false, e]
      cases j with
      | zero =>
        have := H.cur
        simp only [Tape.read] at this
        simp [this]
      | succ j =>
        rw [List.getElem?_cons_succ, ← H.side]
        congr 1; push_cast; ring
  · have := H.len s'
    have := H.len s
    unfold turn
    split_ifs <;> simp <;> omega

lemma act_eq (T : Tape (Option Bool)) (a : Option Bool) (d : SignType) :
    T.act a d = ⟨(T.act a 0).cells, (T.act a 0).head + d⟩ := by simp [Tape.act]

/-! ### The program -/

/-- The stacks: one for the input word, and for each of the two tapes (`true` is the work tape), each
side and each of the two bits of a symbol. -/
abbrev Ix := Option (Bool × Bool × Bool)

/-- The two bits of a symbol. -/
def bit (b : Bool) (o : Option Bool) : Bool := if b then o.isSome else o.getD false

/-- The contents of the stacks. -/
def words (w : Word) (l : Bool → Bool → List (Option Bool)) : Ix → Word
  | none => w
  | some (t, s, b) => (l t s).map (bit b)

variable (M : OneTape)

/-- The registers: the state, the symbols under the heads, the moves of the heads. -/
structure Reg where
  q : M.Q
  cur : Bool → Option Bool
  dir : Bool → SignType

instance : Finite M.Q := M.finQ

instance : Finite (Reg M) := Finite.of_injective (fun m : Reg M => (m.q, m.cur, m.dir))
  (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

abbrev Pg := Program (fun _ : Ix => Bool) (Reg M × Option Bool)

variable {M}

abbrev Go (p : Pg M) (m : Reg M) (r : Option Bool) (S : Ix → Word) (n : ℕ) (m' : Reg M)
    (r' : Option Bool) (S' : Ix → Word) : Prop := Program.Eval p ((m, r), S) n ((m', r'), S')

/-- Move the head of the tape `t` to the side `s`. -/
def mv (t s : Bool) : Pg M := .instruction
  (.push (some (t, !s, true)) (fun v => bit true (v.1.cur t))
    (.push (some (t, !s, false)) (fun v => bit false (v.1.cur t))
      (.pop (some (t, s, true)) (fun v o => (v.1, o))
        (.pop (some (t, s, false)) (fun v o => (⟨v.1.q,
          update v.1.cur t (if v.2 = some true then o else none), v.1.dir⟩, none)) .halt))))

lemma pop_bits (L : List (Option Bool)) : (if (L.map (bit true)).head? = some true then
    (L.map (bit false)).head? else none) = L.head?.join := by
  rcases L with _ | ⟨_ | _, L⟩ <;> simp [bit]

lemma go_mv (t s : Bool) (m : Reg M) (r : Option Bool) (w : Word)
    (l : Bool → Bool → List (Option Bool)) :
    Go (mv t s) m r (words w l) 1 ⟨m.q, update m.cur t (l t s).head?.join, m.dir⟩ none
      (words w (update l t (turn (l t) (m.cur t) s))) := by
  apply Program.Eval.instruction_of_execute
  have hs : ∀ b, (some (t, s, b) : Ix) ≠ some (t, !s, true) ∧ (some (t, s, b) : Ix) ≠
      some (t, !s, false) := by intro b; cases s <;> simp
  simp only [Stmt.execute_def, stepAux]
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · simp only [ne_eq, hs, not_false_eq_true, update_of_ne, Option.some.injEq, Prod.mk.injEq,
      Bool.false_eq_true, and_false]
    congr 2
    exact pop_bits _
  · funext k
    rcases k with _ | ⟨t', s', b⟩
    · simp [words]
    · by_cases ht : t' = t
      · subst ht
        cases s <;> cases s' <;> cases b <;> simp [words, turn]
      · simp [words, update_of_ne, ht]

/-- An instruction for the registers alone. -/
def ld (f : Reg M → Reg M) : Pg M := .instruction (.load (fun v => (f v.1, none)) .halt)

lemma go_ld (f : Reg M → Reg M) (m : Reg M) (r : Option Bool) (S : Ix → Word) :
    Go (ld f) m r S 1 (f m) none S :=
  Program.Eval.instruction_of_execute (by simp [Stmt.execute_def, stepAux])

/-- Move the head of the tape `t` as the registers say. -/
def go (t : Bool) : Pg M := .branch (fun v => v.1.dir t = 1) (mv t true)
  (.branch (fun v => v.1.dir t = -1) (mv t false) (ld id))

/-- The tape `t` is represented by the registers and the stacks. -/
abbrev Holds (T : Tape (Option Bool)) (m : Reg M) (l : Bool → Bool → List (Option Bool)) (t : Bool)
    (k : ℕ) : Prop := Halves T (m.cur t) (l t) k

lemma go_go (t : Bool) {m : Reg M} {r : Option Bool} {w : Word}
    {l : Bool → Bool → List (Option Bool)} {T : Tape (Option Bool)} {k : ℕ} (H : Holds T m l t k) :
    ∃ n ≤ 3, ∃ m' l', Go (go t) m r (words w l) n m' none (words w l') ∧ m'.q = m.q ∧
      m'.dir = m.dir ∧ Holds ⟨T.cells, T.head + m.dir t⟩ m' l' t (k + 1) ∧
      m'.cur (!t) = m.cur (!t) ∧ l' (!t) = l (!t) := by
  have ne : (!t) ≠ t := by simp
  rcases (m.dir t).trichotomy with h | h | h
  · refine ⟨_, ?_, _, _, .branch_false (by simp [h]) (.branch_true (by simp [h])
      (go_mv t false m r w l)), rfl, rfl, ?_, by simp, by simp⟩
    · omega
    · have := Halves.move H false
      simp only [Holds, update_self, h]
      exact this
  · refine ⟨_, ?_, _, _, .branch_false (by simp [h]) (.branch_false (by simp [h])
      (go_ld id m r _)), rfl, rfl, ?_, rfl, rfl⟩
    · omega
    · simp only [Holds, h]
      refine ⟨?_, ?_, fun s => (H.len s).trans (by omega)⟩
      · simpa [Tape.read] using H.cur
      · simpa using H.side
  · refine ⟨_, ?_, _, _, .branch_true (by simp [h]) (go_mv t true m r w l), rfl, rfl, ?_, by simp,
      by simp⟩
    · omega
    · have := Halves.move H true
      simp only [Holds, update_self, h]
      exact this

/-- One step of the machine: look up the action, then move both heads. -/
def step : Pg M := .seq (ld fun m =>
    let a := M.move m.q (m.cur false) fun _ => m.cur true
    ⟨a.next, fun t => if t then a.write () else m.cur false, fun t => if t then a.move () else a.inMove⟩)
  (.seq (go false) (go true))

/-- The registers and stacks represent the configuration `s`. -/
structure Is (x : Word) (s : M.machine.Conf) (m : Reg M) (l : Bool → Bool → List (Option Bool))
    (k : ℕ) : Prop where
  q : m.q = s.mem
  inp : Holds ⟨inputCell x, s.inp⟩ m l false k
  work : Holds (s.tape ()) m l true k

lemma go_step {x : Word} {s : M.machine.Conf} {m : Reg M} {r : Option Bool}
    {l : Bool → Bool → List (Option Bool)} {k : ℕ} (H : Is x s m l k) :
    ∃ n ≤ 7, ∃ m' l', Go step m r (words [] l) n m' none (words [] l') ∧
      Is x (s.fire x M.machine.move) m' l' (k + 1) := by
  have e₁ : inputCell x s.inp = m.cur false := H.inp.cur
  have e₂ : s.reads = fun _ => m.cur true := funext fun _ => H.work.cur
  have hf : s.fire x M.machine.move =
      s.apply (M.move m.q (m.cur false) fun _ => m.cur true) := by
    rw [Store.fire, e₁, e₂, ← H.q]; rfl
  rw [hf]
  generalize hA : (M.move m.q (m.cur false) fun _ => m.cur true) = A
  have L := go_ld (fun m : Reg M =>
    let a := M.move m.q (m.cur false) fun _ => m.cur true
    ⟨a.next, fun t => if t then a.write () else m.cur false,
      fun t => if t then a.move () else a.inMove⟩) m r (words [] l)
  simp only [hA] at L
  obtain ⟨n₁, h₁, m₁, l₁, E₁, q₁, d₁, I₁, c₁, k₁⟩ := go_go (r := none) (w := []) false
    (m := ⟨A.next, fun t => if t then A.write () else m.cur false,
      fun t => if t then A.move () else A.inMove⟩) (l := l) (T := ⟨inputCell x, s.inp⟩) (k := k)
    H.inp
  have W : Holds ((s.tape ()).act (A.write ()) 0) m₁ l₁ true k := by
    have := H.work.write (A.write ())
    simp only [Bool.not_false] at c₁ k₁
    simp only [Holds, c₁, k₁]
    exact this
  obtain ⟨n₂, h₂, m₂, l₂, E₂, q₂, d₂, I₂, c₂, k₂⟩ := go_go (r := none) (w := []) true W
  refine ⟨_, ?_, m₂, l₂, .seq L (.seq E₁ E₂), q₂.trans q₁, ?_, ?_⟩
  · omega
  · simp only [Bool.not_true] at c₂ k₂
    simp only [Holds, c₂, k₂]
    exact I₁
  · rw [d₁] at I₂
    exact (congrArg (fun T => Holds T m₂ l₂ true (k + 1)) (act_eq (s.tape ()) _ _)).mpr I₂

/-- Simulate the machine until it stops. -/
def simulate : Pg M := .while (fun v => M.out v.1.q == none) step

lemma go_simulate {x : Word} (T : ℕ) {b : Bool} {s : M.machine.Conf} {m : Reg M} {r : Option Bool}
    {l : Bool → Bool → List (Option Bool)} {k : ℕ} (H : Is x s m l k)
    (stops : M.machine.StopsFrom x s T b) : ∃ n ≤ 8 * T + 1, ∃ m' l' r',
      Go simulate m r (words [] l) n m' r' (words [] l') ∧ M.out m'.q = some b ∧
      ∀ t s, (l' t s).length ≤ k + T := by
  induction T generalizing s m r l k with
  | zero =>
    have : M.out m.q = some b := by rw [H.q]; exact stops
    refine ⟨1, by omega, m, l, r, .while_false (by simp [this]), this, ?_⟩
    rintro (_ | _) s
    exacts [H.inp.len s, H.work.len s]
  | succ T ih =>
    cases out : M.out m.q with
    | some b' =>
      rw [H.q] at out
      have e := Machine.StopsFrom.unique (M := M.machine) (m := 0) (by exact out) stops
      subst e
      rw [← H.q] at out
      refine ⟨1, by omega, m, l, r, .while_false (by simp [out]), out, ?_⟩
      rintro (_ | _) s
      exacts [(H.inp.len s).trans (by omega), (H.work.len s).trans (by omega)]
    | none =>
      obtain ⟨n, hn, m₁, l₁, E, H₁⟩ := go_step (r := r) H
      have st : M.machine.StopsFrom x (s.fire x M.machine.move) T b := by
        unfold Machine.StopsFrom at stops ⊢
        rwa [iterate_succ_apply, Machine.next_of_none (M := M.machine)
          (by rw [← H.q]; exact out)] at stops
      obtain ⟨n', hn', m₂, l₂, r₂, E', o, len⟩ := ih (r := none) H₁ st
      exact ⟨_, by omega, m₂, l₂, r₂, .while_true (by simp [out]) E E', o,
        fun t s => (len t s).trans (by omega)⟩

/-! ### Reading the input -/

/-- Move the word to the left side of the input tape. -/
def readIn : Pg M := .seq (.instruction (.pop none (fun v o => (v.1, o)) .halt))
  (.while (fun v => v.2.isSome) (.instruction
    (.push (some (false, false, true)) (fun v => bit true v.2)
      (.push (some (false, false, false)) (fun v => bit false v.2)
        (.pop none (fun v o => (v.1, o)) .halt)))))

/-- The sides after a word has been read. -/
def sides (L : List (Option Bool)) (t s : Bool) : List (Option Bool) :=
  if t = false ∧ s = false then L else []

lemma go_readIn (m : Reg M) (r : Option Bool) (x : Word) :
    ∃ n ≤ 2 * x.length + 2, Go readIn m r (words x (sides [])) n m none
      (words [] (sides (x.reverse.map some))) := by
  have pop (r : Option Bool) (w : Word) (L : List (Option Bool)) :
      Go (.instruction (.pop none (fun v o => (v.1, o)) .halt)) m r (words w (sides L)) 1 m w.head?
        (words w.tail (sides L)) := by
    apply Program.Eval.instruction_of_execute
    simp only [Stmt.execute_def, stepAux]
    refine Prod.ext rfl (funext fun k => ?_)
    rcases k with _ | k <;> simp [words]
  have loop (w : Word) (L : List (Option Bool)) : ∃ n ≤ 2 * w.length + 1,
      Go (.while (fun v => v.2.isSome) (.instruction
        (.push (some (false, false, true)) (fun v => bit true v.2)
          (.push (some (false, false, false)) (fun v => bit false v.2)
            (.pop none (fun v o => (v.1, o)) .halt))))) m w.head? (words w.tail (sides L)) n m none
        (words [] (sides (w.reverse.map some ++ L))) := by
    induction w generalizing L with
    | nil => exact ⟨1, by simp, by simpa using .while_false (by simp)⟩
    | cons b w ih =>
      obtain ⟨n, hn, E⟩ := ih (some b :: L)
      refine ⟨n + (1 + 1), by simp; omega, .while_true (by simp) (t := ((m, w.head?),
        words w.tail (sides (some b :: L)))) (.instruction_of_execute ?_) (by simpa using E)⟩
      simp only [Stmt.execute_def, stepAux]
      refine Prod.ext (by simp [words]) (funext fun k => ?_)
      rcases k with _ | ⟨_ | _, _ | _, _ | _⟩ <;> simp [words, sides, bit]
  obtain ⟨n, hn, E⟩ := loop x []
  exact ⟨n + 1, by omega, .seq (pop r x []) (by simpa using E)⟩

/-- Move the input head back to the first letter. -/
def rewind : Pg M := .seq (mv false false)
  (.seq (.while (fun v => (v.1.cur false).isSome) (mv false false)) (mv false true))

lemma go_rewind {x : Word} {m : Reg M} {l : Bool → Bool → List (Option Bool)} {k : ℕ}
    (H : Holds ⟨inputCell x, x.length⟩ m l false k) (hm : m.cur true = none) (hl : l true = fun _ => []) :
    ∃ n ≤ 2 * x.length + 3, ∃ m' l', Go rewind m none (words [] l) n m' none (words [] l') ∧
      m'.q = m.q ∧ Holds ⟨inputCell x, 0⟩ m' l' false (k + x.length + 2) ∧
      m'.cur true = none ∧ l' true = fun _ => [] := by
  have loop (j : ℕ) (hj : j ≤ x.length) {m : Reg M} {l : Bool → Bool → List (Option Bool)} {k : ℕ}
      (H : Holds ⟨inputCell x, (j : ℤ) - 1⟩ m l false k) (hm : m.cur true = none)
      (hl : l true = fun _ => []) : ∃ n ≤ 2 * j + 1, ∃ m' l',
      Go (.while (fun v => (v.1.cur false).isSome) (mv false false)) m none (words [] l) n m' none
        (words [] l') ∧ m'.q = m.q ∧ Holds ⟨inputCell x, -1⟩ m' l' false (k + j) ∧
      m'.cur true = none ∧ l' true = fun _ => [] := by
    induction j generalizing m l k with
    | zero =>
      have c := H.cur
      simp only [Tape.read] at c
      rw [inputCell_neg (by simp)] at c
      exact ⟨1, by omega, m, l, .while_false (by simp [← c]), rfl, by simpa using H, hm, hl⟩
    | succ j ih =>
      have c := H.cur
      simp only [Tape.read, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, inputCell_nat] at c
      have := Halves.move H false
      obtain ⟨n, hn, m', l', E, q, H', hm', hl'⟩ := ih (by omega)
        (m := ⟨m.q, update m.cur false (l false false).head?.join, m.dir⟩)
        (l := update l false (turn (l false) (m.cur false) false)) (k := k + 1)
        (by
          simp only [Holds, update_self]
          convert this using 2
          simp [sgn, sub_eq_add_neg])
        (by simpa using hm) (by simpa using hl)
      refine ⟨_, by omega, m', l', .while_true ?_ (go_mv false false m none [] l) E, q, ?_, hm', hl'⟩
      · simp only [← c]
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      · rwa [show k + (j + 1) = k + 1 + j by ring]
  have h₁ := Halves.move H false
  obtain ⟨n, hn, m', l', E, q, H', hm', hl'⟩ := loop x.length le_rfl
    (m := ⟨m.q, update m.cur false (l false false).head?.join, m.dir⟩)
    (l := update l false (turn (l false) (m.cur false) false)) (k := k + 1)
    (by
      simp only [Holds, update_self]
      convert h₁ using 2
      simp [sgn, sub_eq_add_neg])
    (by simpa using hm) (by simpa using hl)
  refine ⟨_, ?_, _, _, .seq (go_mv false false m none [] l) (.seq E (go_mv false true m' none [] l')),
    q, ?_, by simpa using hm', by simpa using hl'⟩
  · omega
  · have := Halves.move H' true
    simp only [Holds, update_self]
    rw [show k + 1 + x.length + 1 = k + x.length + 2 by ring] at this
    convert this using 2
    simp [sgn]

/-! ### The answer -/

/-- Empty some stacks. -/
def clearAll : List Ix → Pg M
  | [] => ld id
  | k :: ks => .seq (Program.clear k) (clearAll ks)

lemma go_clearAll (ks : List Ix) (m : Reg M) (r : Option Bool) (S : Ix → Word) (B : ℕ)
    (hB : ∀ k, (S k).length ≤ B) : ∃ n ≤ ks.length * (3 * B + 2) + 1,
      Go (clearAll ks) m r S n m none (fun k => if k ∈ ks then [] else S k) := by
  induction ks generalizing r S with
  | nil => exact ⟨1, by simp, by
    simp only [List.not_mem_nil, ite_false]; exact go_ld id m r S⟩
  | cons k ks ih =>
    obtain ⟨n, hn, E⟩ := Program.eval_clear k m r S
    obtain ⟨n', hn', E'⟩ := ih none (update S k []) fun k' => by
      by_cases h : k' = k
      · subst h; simp
      · simpa [h] using hB k'
    refine ⟨n' + n, ?_, .seq E ?_⟩
    · have := hB k
      rw [List.length_cons, Nat.succ_mul]; omega
    · convert E' using 2
      funext k'
      by_cases h : k' = k
      · subst h; simp
      · simp [h]

variable (M) in
/-- The first registers. -/
def start : Reg M := ⟨M.start, fun _ => none, fun _ => 0⟩

/-- All stacks for the tapes. -/
def used : List Ix := [some (false, false, false), some (false, false, true),
  some (false, true, false), some (false, true, true), some (true, false, false),
  some (true, false, true), some (true, true, false), some (true, true, true)]

variable (M) in
/-- The whole program. -/
def whole : Pg M := .seq readIn (.seq rewind (.seq simulate (.seq (clearAll used) (.instruction
  (.push none (fun v => (M.out v.1.q).getD false) (.load (fun _ => (start M, none)) .halt))))))

lemma go_whole {x : Word} {T : ℕ} {b : Bool} (stops : M.machine.StopsFrom x M.machine.init T b) :
    ∃ n ≤ 80 * (T + x.length + 1), Program.Eval (whole M) ((start M, none),
      update (fun _ => []) none x) n ((start M, none), update (fun _ => []) none [b]) := by
  obtain ⟨n₁, h₁, E₁⟩ := go_readIn (start M) none x
  have H : Holds ⟨inputCell x, x.length⟩ (start M) (sides (x.reverse.map some)) false x.length := by
    refine ⟨by simp [Tape.read, inputCell_nat, start], ?_, ?_⟩
    · rintro (_ | _) j
      · simp only [sgn, sides, and_self, ite_true]
        by_cases hj : j < x.length
        · have e : (x.length : ℤ) + ((if (false : Bool) = true then 1 else -1 : SignType) : ℤ) *
              (1 + j) = (x.length - 1 - j : ℕ) := by
            simp; omega
          rw [e, inputCell_nat, List.getElem?_map, List.getElem?_reverse hj]
          cases x[x.length - 1 - j]? <;> rfl
        · rw [inputCell_neg (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
      · simp only [sgn, sides, ite_true]
        have e : (x.length : ℤ) + ((1 : SignType) : ℤ) * (1 + j) = (x.length + 1 + j : ℕ) := by
          simp; ring
        rw [e, inputCell_nat, List.getElem?_eq_none (by omega)]; simp
    · rintro (_ | _) <;> simp [sides]
  obtain ⟨n₂, h₂, m₂, l₂, E₂, q₂, I₂, c₂, k₂⟩ := go_rewind H rfl (by funext s; simp [sides])
  have I : Is x M.machine.init m₂ l₂ (x.length + x.length + 2) := by
    refine ⟨q₂, I₂, ?_⟩
    simp only [Holds, c₂, k₂]
    exact ⟨rfl, fun s j => rfl, fun _ => by simp⟩
  obtain ⟨n₃, h₃, m₃, l₃, r₃, E₃, o, len⟩ := go_simulate T (r := none) I stops
  obtain ⟨n₄, h₄, E₄⟩ := go_clearAll used m₃ r₃ (words [] l₃) (x.length + x.length + 2 + T) (by
    rintro (_ | ⟨t, s, b⟩)
    · simp [words]
    · simpa [words] using len t s)
  have hs : (update (fun _ => []) none x : Ix → Word) = words x (sides []) := by
    funext k; rcases k with _ | k <;> simp [words, sides]
  rw [hs]
  refine ⟨_, ?_, .seq E₁ (.seq E₂ (.seq E₃ (.seq E₄ (.instruction_of_execute ?_))))⟩
  · have : used.length = 8 := rfl
    rw [this] at h₄; omega
  · simp only [Stmt.execute_def, stepAux]
    refine Prod.ext rfl (funext fun k => ?_)
    rcases k with _ | ⟨_ | _, _ | _, _ | _⟩ <;> simp [words, used, o]

/-! ### The comparison -/

/-- `t` steps of a machine with tapes cost at most `C ((t + 1)² + n + 1)` steps of a stack machine. -/
theorem stack_of_tape {L : Set Word} {t : ℕ → ℕ} (h : InTime L t) :
    ∃ C, NpFacts.DecidedIn L fun n => C * ((t n + 1) ^ 2 + n + 1) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨c, hc⟩ := one_tape (M := N)
  choose b hb hL using hN
  have run (x : Word) := go_whole (hc x (t x.length + 1) (b x) (by omega) ((hb x).mono (by omega)))
  obtain ⟨M, hM⟩ := machineOfProgram (whole (single N)) none (start (single N), none)
    (fun x => [b x]) (fun n => 80 * (c * (t n + 1) ^ 2 + n + 1)) run
  refine ⟨80 * (c + 1), fun x => [b x], M, fun n => ?_, fun x => ?_⟩
  · rw [hM]; dsimp only; nlinarith [Nat.zero_le (c * n), Nat.zero_le ((t n + 1) ^ 2)]
  · exact (hL x).symm.trans ⟨fun h => congrArg (fun b => [b]) h, fun h => (List.cons.inj h).1⟩

/-- `t` steps of a stack machine cost at most `C (t + n + 1)` steps of a machine with tapes. -/
theorem tape_of_stack {L : Set Word} {t : ℕ → ℕ} (h : NpFacts.DecidedIn L t) :
    ∃ C, InTime L fun n => C * (t n + n + 1) := by
  obtain ⟨f, M, hM, hL⟩ := h
  obtain ⟨C, N, hN⟩ := ModelsStack.tape_of_stack M
  have e : L = {x | f x = [true]} := Set.ext hL
  exact ⟨C, N, e ▸ hN.mono fun n => by have := hM n; gcongr⟩

/-- **P is the same for both machine models**: the tape machines of the atom
`logic.complexity.machine` and Mathlib's machines with stacks. -/
theorem inP_iff {L : Set Word} : L ∈ TapeMachine.P ↔ InP L := by
  refine Iff.trans ?_ (NpFacts.inP_iff_decidedIn (L := L)).symm
  constructor
  · rintro ⟨C, k, h⟩
    obtain ⟨D, f, M, hM, hL⟩ := stack_of_tape h
    refine ⟨D * ((C + 1) ^ 2 + 2), 2 * k + 1, f, M, fun n => (hM n).trans ?_, hL⟩
    have h₁ : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h₂ : (C * (n + 1) ^ k + 1) ^ 2 ≤ ((C + 1) * (n + 1) ^ k) ^ 2 :=
      Nat.pow_le_pow_left (by nlinarith) 2
    have h₃ : ((C + 1) * (n + 1) ^ k) ^ 2 ≤ (C + 1) ^ 2 * (n + 1) ^ (2 * k + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]; gcongr; omega
    have h₄ : n + 1 ≤ (n + 1) ^ (2 * k + 1) := Nat.le_self_pow (by omega) _
    dsimp only; rw [mul_assoc]; gcongr; nlinarith
  · rintro ⟨C, k, h⟩
    obtain ⟨D, N, hN⟩ := tape_of_stack h
    refine ⟨D * (C + 1), k + 1, N, hN.mono fun n => ?_⟩
    have h₁ : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₂ : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    rw [mul_assoc]; gcongr; nlinarith

/-- **EXP is the same for both machine models.** -/
theorem inEXP_iff {L : Set Word} : L ∈ TapeMachine.EXP ↔ NpFacts.InEXP L := by
  have key (D C k n A : ℕ) (hA : A ≤ D * 2 ^ (C * (n + 1) ^ k)) :
      A ≤ 2 ^ ((D + C) * (n + 1) ^ k) := by
    have h₁ : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h₂ : D ≤ 2 ^ (D * (n + 1) ^ k) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
    rw [add_mul, pow_add]
    exact hA.trans (by gcongr)
  have up (C k n : ℕ) : 2 ^ (C * (n + 1) ^ k) ≤ 2 ^ (2 * (C + 1) * (n + 1) ^ (k + 1)) ∧
      (2 ^ (C * (n + 1) ^ k)) ^ 2 ≤ 2 ^ (2 * (C + 1) * (n + 1) ^ (k + 1)) ∧
      n + 1 ≤ 2 ^ (2 * (C + 1) * (n + 1) ^ (k + 1)) := by
    have h₁ : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₂ : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    have h₃ : C * (n + 1) ^ k ≤ C * (n + 1) ^ (k + 1) := Nat.mul_le_mul_left _ h₁
    have h₄ : 2 * (C + 1) * (n + 1) ^ (k + 1) =
      2 * (C * (n + 1) ^ (k + 1)) + 2 * (n + 1) ^ (k + 1) := by ring
    refine ⟨Nat.pow_le_pow_right (by omega) (by omega), ?_, ?_⟩
    · rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  constructor
  · rintro ⟨C, k, h⟩
    obtain ⟨D, f, M, hM, hL⟩ := stack_of_tape h
    refine ⟨_, _, f, M, fun n => (hM n).trans (key (D * 5) (2 * (C + 1)) (k + 1) n _ ?_), hL⟩
    dsimp only
    obtain ⟨h₁, h₂, h₃⟩ := up C k n
    have h₄ : 1 ≤ 2 ^ (C * (n + 1) ^ k) := Nat.one_le_two_pow
    rw [mul_assoc]; gcongr; nlinarith
  · rintro ⟨C, k, h⟩
    obtain ⟨D, N, hN⟩ := tape_of_stack h
    refine ⟨_, _, N, hN.mono fun n => key (D * 2) (2 * (C + 1)) (k + 1) n _ ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := up C k n
    rw [mul_assoc]; gcongr; omega

end Arche.Lessons.Complexity.Models
