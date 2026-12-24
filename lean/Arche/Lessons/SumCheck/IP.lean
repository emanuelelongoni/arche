import Arche.Lessons.Complexity.Shared

/-!
# Interactive proofs: the class IP

This file formalises the definition `logic.interactive.proof` and proves only what is needed to use
it. It is written to be imported by other certificates.

A verifier is a function `act`. From the word `x`, his random choices so far and the messages sent
so far (both lists in the order of time) it computes what he does next: he sends a message and gets
an answer, or he chooses a uniform element of `{1, …, M}`, or he ends the conversation and accepts
or rejects. The function `act` is computed by a machine in polynomial time (`Poly`), and there is a
polynomial `q` such that for every `x`, whatever answers and random numbers he gets, there are at
most `q(|x|)` actions, he sends words of at most `q(|x|)` letters, he reads at most the first
`q(|x|)` letters of each answer, and each `M` has at most `q(|x|)` binary digits. So `act` is always
applied to data of polynomial length, and the number of steps in the whole conversation is at most a
polynomial in `|x|`. Conversely an algorithm with at most `q(|x|)` steps in the whole conversation
gives such a function `act`: carry it out again from the beginning with the recorded choices and
answers.

A prover is an arbitrary function of `x` and the messages sent so far. He does not see the random
choices.
-/

namespace Arche.Lessons.SumCheck.IP

open TauCeti.Computability Arche.Lessons.Complexity

abbrev Word := List Bool

/-- What the verifier does next. -/
inductive Action
  /-- choose a uniform element of `{1, …, M}` -/
  | choose (M : ℕ)
  /-- send the word `w` and wait for the answer -/
  | send (w : Word)
  /-- end the conversation; `true` means that he accepts -/
  | stop (b : Bool)
  deriving DecidableEq

/-- An action as a triple: its kind, its number and its word. -/
def Action.triple : Action → Option Bool × ℕ × Word
  | .choose M => (none, M, [])
  | .send w => (some true, 0, w)
  | .stop b => (some false, 0, [b])

lemma Action.triple_injective : Function.Injective Action.triple := by
  rintro (M | w | b) (M' | w' | b') h <;> simp_all [Action.triple]

/-- Actions are written as words by way of the triple. -/
instance : Coded Action where
  Slot := Slot (Option Bool × ℕ × Word)
  fin := inferInstance
  enc a := enc a.triple
  inj _ _ h := Action.triple_injective (Coded.inj h)

/-- What the verifier knows: the word `x`, his random choices and all messages sent so far, both in
the order of time. In the list of messages his own ones and the answers alternate. -/
abbrev Known := Word × List ℕ × List Word

/-- A prover: an arbitrary function that gives an answer for `x` and the messages sent so far. The
last one is the message to be answered. -/
abbrev Prover := Word → List Word → Word

/-- Whatever answers and random numbers come, the conversation ends after at most `t` actions from
the present state on. The messages sent have at most `B` letters, the numbers `M` at most `B` binary
digits, and of an answer at most `B` letters are read. -/
def Ends (act : Known → Action) (B : ℕ) (x : Word) : ℕ → List ℕ → List Word → Prop
  | 0, _, _ => False
  | t + 1, cs, ms => match act (x, cs, ms) with
    | .stop _ => True
    | .choose M => 1 ≤ M ∧ M.size ≤ B ∧ ∀ r, 1 ≤ r → r ≤ M → Ends act B x t (cs ++ [r]) ms
    | .send w => w.length ≤ B ∧
        ∀ a : Word, a.length ≤ B → Ends act B x t cs (ms ++ [w, a])

/-- The probability that the verifier accepts from the present state on, in a conversation with the
prover `P` with at most `t` further actions. A random choice is the mean over the `M` numbers. Of an
answer only the first `B` letters are read. -/
noncomputable def win (act : Known → Action) (P : Prover) (B : ℕ) (x : Word) :
    ℕ → List ℕ → List Word → ℝ
  | 0, _, _ => 0
  | t + 1, cs, ms => match act (x, cs, ms) with
    | .stop b => if b then 1 else 0
    | .choose M => (∑ r ∈ Finset.Icc 1 M, win act P B x t (cs ++ [r]) ms) / M
    | .send w => win act P B x t cs (ms ++ [w, (P x (ms ++ [w])).take B])

/-- A verifier: a function computed in polynomial time that says what to do next, and a polynomial
`q` such that every conversation about `x` stays within the bound `q(|x|)`. -/
structure Verifier where
  act : Known → Action
  poly : Poly act
  q : Polynomial ℕ
  ends : ∀ x : Word, Ends act (q.eval x.length) x (q.eval x.length) [] []

/-- The probability that `V` accepts `x` in the conversation with the prover `P`. -/
noncomputable def Verifier.accepts (V : Verifier) (P : Prover) (x : Word) : ℝ :=
  win V.act P (V.q.eval x.length) x (V.q.eval x.length) [] []

set_option linter.dupNamespace false in
/-- The class `IP` of `logic.interactive.proof`: some verifier accepts each word of the problem with
probability at least `2/3` for a suitable prover, and each other word with probability at most `1/3`
for every prover. -/
def IP : Set (Language Bool) :=
  {L | ∃ V : Verifier,
    (∀ x, x ∈ L → ∃ P : Prover, 2 / 3 ≤ V.accepts P x) ∧
    (∀ x, x ∉ L → ∀ P : Prover, V.accepts P x ≤ 1 / 3)}

/-! ### Tools -/

variable {α : Type} [Coded α]

lemma poly_action {f : α → Action} (h : Poly fun a => (f a).triple) : Poly f := fun u => h u

lemma poly_choose {M : α → ℕ} (h : Poly M) : Poly fun a => Action.choose (M a) :=
  poly_action (f := fun a => .choose (M a)) (by unfold Action.triple; fun_prop)

lemma poly_send {w : α → Word} (h : Poly w) : Poly fun a => Action.send (w a) :=
  poly_action (f := fun a => .send (w a)) (by unfold Action.triple; fun_prop)

lemma poly_stop {b : α → Bool} (h : Poly b) : Poly fun a => Action.stop (b a) :=
  poly_action (f := fun a => .stop (b a)) (by unfold Action.triple; fun_prop)

section
variable {act : Known → Action} {P : Prover} {B : ℕ} {x : Word} {t : ℕ} {cs : List ℕ}
  {ms : List Word}

lemma ends_stop {b : Bool} (h : act (x, cs, ms) = .stop b) : Ends act B x (t + 1) cs ms := by
  simp [Ends, h]

lemma ends_choose {M : ℕ} (h : act (x, cs, ms) = .choose M) : Ends act B x (t + 1) cs ms ↔
    1 ≤ M ∧ M.size ≤ B ∧ ∀ r, 1 ≤ r → r ≤ M → Ends act B x t (cs ++ [r]) ms := by
  simp [Ends, h]

lemma ends_send {w : Word} (h : act (x, cs, ms) = .send w) : Ends act B x (t + 1) cs ms ↔
    w.length ≤ B ∧ ∀ a : Word, a.length ≤ B → Ends act B x t cs (ms ++ [w, a]) := by
  simp [Ends, h]

lemma win_stop {b : Bool} (h : act (x, cs, ms) = .stop b) :
    win act P B x (t + 1) cs ms = if b then 1 else 0 := by simp [win, h]

lemma win_choose {M : ℕ} (h : act (x, cs, ms) = .choose M) : win act P B x (t + 1) cs ms =
    (∑ r ∈ Finset.Icc 1 M, win act P B x t (cs ++ [r]) ms) / M := by simp [win, h]

lemma win_send {w : Word} (h : act (x, cs, ms) = .send w) : win act P B x (t + 1) cs ms =
    win act P B x t cs (ms ++ [w, (P x (ms ++ [w])).take B]) := by simp [win, h]

/-- Probabilities lie between 0 and 1. -/
lemma win_mem (act : Known → Action) (P : Prover) (B : ℕ) (x : Word) (t : ℕ) (cs : List ℕ)
    (ms : List Word) : 0 ≤ win act P B x t cs ms ∧ win act P B x t cs ms ≤ 1 := by
  induction t generalizing cs ms with
  | zero => simp [win]
  | succ t ih =>
    cases h : act (x, cs, ms) with
    | stop b => rw [win_stop h]; cases b <;> simp
    | send w => rw [win_send h]; exact ih _ _
    | choose M =>
      rw [win_choose h]
      refine ⟨div_nonneg (Finset.sum_nonneg fun r _ => (ih _ _).1) (Nat.cast_nonneg _),
        div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
      calc _ ≤ ∑ _r ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun r _ => (ih _ _).2
        _ = M := by simp

/-- More actions than needed change nothing. -/
lemma win_of_ends (h : Ends act B x t cs ms) {t' : ℕ} (ht : t ≤ t') :
    win act P B x t' cs ms = win act P B x t cs ms := by
  induction t generalizing cs ms t' with
  | zero => exact h.elim
  | succ t ih =>
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t' ≠ 0)
    cases ha : act (x, cs, ms) with
    | stop b => rw [win_stop ha, win_stop ha]
    | send w =>
      rw [win_send ha, win_send ha]
      exact ih (((ends_send ha).mp h).2 _ (by simp)) (by omega)
    | choose M =>
      rw [win_choose ha, win_choose ha]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      exact ih (((ends_choose ha).mp h).2.2 r hr.1 hr.2) (by omega)

lemma Ends.mono (h : Ends act B x t cs ms) {t' : ℕ} (ht : t ≤ t') : Ends act B x t' cs ms := by
  induction t generalizing cs ms t' with
  | zero => exact h.elim
  | succ t ih =>
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t' ≠ 0)
    cases ha : act (x, cs, ms) with
    | stop b => exact ends_stop ha
    | send w =>
      rw [ends_send ha] at h ⊢
      exact ⟨h.1, fun a l => ih (h.2 a l) (by omega)⟩
    | choose M =>
      rw [ends_choose ha] at h ⊢
      exact ⟨h.1, h.2.1, fun r h₁ h₂ => ih (h.2.2 r h₁ h₂) (by omega)⟩

end

end Arche.Lessons.SumCheck.IP
