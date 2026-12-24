import Arche.Lessons.Complexity.UniversalCore

/-!
# Descriptions of machines with one work tape

Each such machine gets a word, and `core`, started with this word and an input `x` on its first two
tapes, gives the answer of the machine on `x`. The number of steps is at most a constant times the
number of steps of the machine; the constant depends on the description.
-/

namespace Arche.Lessons.Complexity.UniversalCode

open TapeMachine UniversalCore

/-- A machine with one work tape, on which it writes `0` and `1`. -/
structure OneTape where
  Q : Type
  finQ : Finite Q
  start : Q
  out : Q → Option Bool
  move : Rule Unit (Option Bool) Q Q

/-- The same as a machine in the general sense. -/
def OneTape.machine (M : OneTape) : Machine :=
  ⟨Unit, Option Bool, M.Q, inferInstance, inferInstance, M.finQ, none, M.start, M.out, M.move⟩

variable (M : OneTape)

/-- All states, the first one in front. -/
noncomputable def states : List M.Q :=
  letI := M.finQ
  letI := Fintype.ofFinite M.Q
  M.start :: Finset.univ.toList

lemma mem_states (q : M.Q) : q ∈ states M := by simp [states]

open Classical in
/-- The number of fields before the part of the state `q`. -/
noncomputable def place (q : M.Q) : ℕ := 18 * (states M).idxOf q

lemma place_start : place M M.start = 0 := by simp [place, states]

/-- The operation in the state `q` for the symbols `u`. -/
def op (q : M.Q) (u : Option Bool × Option Bool) : Op := match M.out q with
  | some b => .inl b
  | none => .inr ((M.move q u.1 fun _ => u.2).inMove, (M.move q u.1 fun _ => u.2).write (),
      (M.move q u.1 fun _ => u.2).move ())

/-- The place of the next state. -/
noncomputable def goal (q : M.Q) (u : Option Bool × Option Bool) : ℕ := match M.out q with
  | some _ => 0
  | none => place M (M.move q u.1 fun _ => u.2).next

/-- The list of numbers that describes `M`. -/
noncomputable def table : List ℕ :=
  (states M).flatMap fun q => syms.flatMap fun u => [(opE (op M q u) : ℕ), goal M q u]

/-- The description of `M`, a word. -/
noncomputable def describe : List Bool := code (table M)

lemma flatMap_split {α β : Type} [DecidableEq α] (f : α → List β) (c : ℕ)
    (hc : ∀ a, (f a).length = c) {l : List α} {a : α} (ha : a ∈ l) :
    ∃ pre post, l.flatMap f = pre ++ (f a ++ post) ∧ pre.length = c * l.idxOf a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases e : b = a
    · subst e; exact ⟨[], l.flatMap f, by simp, by simp⟩
    · obtain ⟨pre, post, h, h'⟩ := ih (by simpa [Ne.symm e] using ha)
      exact ⟨f b ++ pre, post, by simp [h], by
        rw [List.idxOf_cons_ne _ e, List.length_append, hc, h', Nat.mul_succ, Nat.add_comm]⟩

lemma table_split (q : M.Q) (u : Option Bool × Option Bool) :
    ∃ pre post, table M = pre ++ (opE (op M q u) : ℕ) :: goal M q u :: post ∧
      pre.length = place M q + 2 * syms.idxOf u := by
  classical
  obtain ⟨p₁, r₁, h₁, l₁⟩ := flatMap_split
    (fun q => syms.flatMap fun u => [(opE (op M q u) : ℕ), goal M q u]) 18
    (fun q => by simp [syms]) (mem_states M q)
  obtain ⟨p₂, r₂, h₂, l₂⟩ := flatMap_split (fun u => [(opE (op M q u) : ℕ), goal M q u]) 2
    (fun u => rfl) (syms_mem u)
  refine ⟨p₁ ++ p₂, r₂ ++ r₁, ?_, ?_⟩
  · rw [table, h₁]; simp only [h₂]; simp
  · rw [List.length_append, l₁, l₂, place]; congr!

/-- Simulate rounds until there is an answer. -/
noncomputable def core : Pr := .seq
  (.act fun m _ r => go m r 0 0 0 (-1) (r .work) (r .cnt))
  (.loop (fun m _ _ => m.2.2 == none) round)

/-- The first store of `core`: the words `w` and `x` on two tapes, the other two tapes empty, all
heads at the beginning. -/
def Loaded (w x : List Bool) (s : St) : Prop :=
  s.mem = (0, 0, none) ∧ s.tape = fun
    | .prog => ⟨inputCell w, 0⟩ | .inp => ⟨inputCell x, 0⟩
    | .work => ⟨fun _ => none, 0⟩ | .cnt => ⟨fun _ => none, 0⟩

/-- The number of steps for one simulated step. -/
noncomputable def cost : ℕ :=
  (describe M).length * (2 * (describe M).length + 4) + 6 * (describe M).length + 21

lemma rounds {x v y : List Bool} (T : ℕ) (b : Bool) (c : M.machine.Conf)
    (stops : M.machine.StopsFrom x c T b) (s : St) (k : ℕ)
    (H : Cf (describe M ++ v) x 0 c.inp (c.tape ()) (cnt (place M c.mem)) k 0 none s) :
    ∃ n ≤ (T + 1) * cost M + 1, ∃ t,
      Eval y (.loop (fun m _ _ => m.2.2 == none) round) s n t ∧ t.mem.2.2 = some b := by
  induction T generalizing c s k with
  | zero =>
    have out : M.out c.mem = some b := stops
    obtain ⟨pre, post, e, len⟩ := table_split M c.mem (inputCell x c.inp, (c.tape ()).read)
    obtain ⟨n, t, hn, ev, H'⟩ := round_spec (y := y) (k := k) (x := x) (h := c.inp)
      (W := c.tape ()) (v := v) (by rw [describe, e]) len le_rfl s H
    have g : t.mem.2.2 = some b := by rw [H'.g]; simp [op, out, eff]
    refine ⟨_, ?_, t, .loop_true (by simp [Store.check, H.g]) ev
      (.loop_false (by simp [Store.check, g])), g⟩
    rw [← e] at hn
    simp only [cost, describe] at *; omega
  | succ T ih =>
    cases out : M.out c.mem with
    | some b' =>
      have : b' = b := Machine.StopsFrom.unique (M := M.machine) (x := x) (s := c) (m := 0)
        (by exact out) stops
      subst this
      obtain ⟨n, hn, t, ev⟩ := ih c (show M.machine.StopsFrom x c T b' from
        Machine.StopsFrom.mono (m := 0) (by exact out) (Nat.zero_le _)) s k H
      exact ⟨n, hn.trans (by gcongr; omega), t, ev⟩
    | none =>
      obtain ⟨pre, post, e, len⟩ := table_split M c.mem (inputCell x c.inp, (c.tape ()).read)
      obtain ⟨n, t, hn, ev, H'⟩ := round_spec (y := y) (k := k) (x := x) (h := c.inp)
        (W := c.tape ()) (v := v) (by rw [describe, e]) len le_rfl s H
      have nx : M.machine.next x c = c.fire x M.move := Machine.next_of_none (by exact out)
      have st : M.machine.StopsFrom x (c.fire x M.move) T b := by
        have := stops
        unfold Machine.StopsFrom at this ⊢
        rwa [Function.iterate_succ_apply, nx] at this
      have H'' : Cf (describe M ++ v) x 0 (c.fire x M.move).inp ((c.fire x M.move).tape ())
          (cnt (place M (c.fire x M.move).mem)) 0 0 none t := by
        simp only [op, goal, out, eff] at H'
        exact H'
      obtain ⟨m, hm, u, ev', g⟩ := ih _ st t 0 H''
      refine ⟨_, ?_, u, .loop_true (by simp [Store.check, H.g]) ev ev', g⟩
      rw [← e] at hn
      have : (T + 1 + 1) * cost M = (T + 1) * cost M + cost M := by ring
      simp only [cost, describe] at *; omega

/-- `core` simulates `T` steps of a machine with one work tape in at most `c (T+1)` steps. The
description may be followed by any word `v`. -/
theorem core_spec : ∃ c : ℕ, ∀ (v x y : List Bool) (T : ℕ) (b : Bool) (s : St),
    M.machine.StopsFrom x M.machine.init T b → Loaded (describe M ++ v) x s →
      ∃ n ≤ c * (T + 1), ∃ t, Eval y core s n t ∧ t.mem.2.2 = some b := by
  refine ⟨cost M + 2, fun v x y T b s stops L => ?_⟩
  obtain ⟨L₁, L₂⟩ := L
  have H : Cf (describe M ++ v) x 0 0 ⟨fun _ => none, 0⟩ ⟨fun _ => none, 0⟩ 0 0 none s := by
    constructor <;> simp [L₁, L₂]
  have H' := H.step (y := y) (f := fun m _ r => go m r 0 0 0 (-1) (r .work) (r .cnt)) rfl
    (i' := 0) (h' := 0) (by simp) (by simp) H.keepW (C' := cnt (place M M.start))
    (by
      rw [H.rcnt, act_read, place_start]
      ext z
      · simp only [cnt, marks]; rw [ite_eq_right (by omega)]
      · simp [cnt])
    H.k H.o H.g
  obtain ⟨n, hn, t, ev, g⟩ := rounds M T b M.machine.init stops _ 0 H'
  refine ⟨_, ?_, t, .seq (.act _ _) ev, g⟩
  have : (cost M + 2) * (T + 1) = (T + 1) * cost M + 2 * (T + 1) := by ring
  omega

end Arche.Lessons.Complexity.UniversalCode
