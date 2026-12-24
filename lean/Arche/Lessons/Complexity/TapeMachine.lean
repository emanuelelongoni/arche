import Mathlib.Basic.Sign.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Turing machines with an input tape and work tapes

The machine of the atom `logic.complexity.machine`: finite sets of states and symbols, one input
tape that is only read, a fixed finite family of work tapes. One step reads one cell on each tape,
writes on the work tapes, moves each head by at most one cell and changes the state. All time
bounds count these steps. Then a small structured language (`Prog`: single steps, sequence, branch,
loop), whose programs are compiled to machines with the exact number of steps (`compile_run`), and
rules for total correctness with a step bound (`Triple`).
-/

set_option linter.dupNamespace false

namespace Arche.Lessons.Complexity.TapeMachine

/-! ### Tapes and machines -/

/-- A tape that is infinite in both directions, and the position of its head. -/
@[ext] structure Tape (Γ : Type) where
  cells : ℤ → Γ
  head : ℤ

/-- The symbol under the head. -/
def Tape.read {Γ : Type} (T : Tape Γ) : Γ := T.cells T.head

/-- Write `a` in the cell under the head, then move the head by `d`, which is `-1`, `0` or `1`. -/
def Tape.act {Γ : Type} (T : Tape Γ) (a : Γ) (d : SignType) : Tape Γ :=
  ⟨Function.update T.cells T.head a, T.head + d⟩

/-- The input tape: the word stands in the cells `0, …, |x| - 1`; the others are empty. -/
def inputCell (x : List Bool) (z : ℤ) : Option Bool := if 0 ≤ z then x[z.toNat]? else none

/-- A configuration: the state, the position of the input head, the work tapes. -/
@[ext] structure Store (K Γ σ : Type) where
  mem : σ
  inp : ℤ
  tape : K → Tape Γ

/-- What is done in one step: the new state, the move on the input tape, and for each work tape
the symbol that is written and the move. -/
structure Action (K Γ σ : Type) where
  next : σ
  inMove : SignType
  write : K → Γ
  move : K → SignType

/-- A transition rule: the action depends on the state and on the symbols that are read. -/
abbrev Rule (K Γ σ σ' : Type) := σ → Option Bool → (K → Γ) → Action K Γ σ'

section Store
variable {K Γ σ σ' : Type}

/-- The symbols under the heads of the work tapes. -/
def Store.reads (s : Store K Γ σ) : K → Γ := fun k => (s.tape k).read

/-- Carry out an action. -/
def Store.apply (s : Store K Γ σ) (a : Action K Γ σ') : Store K Γ σ' :=
  ⟨a.next, s.inp + a.inMove, fun k => (s.tape k).act (a.write k) (a.move k)⟩

/-- Read, look up the rule, act. -/
def Store.fire (x : List Bool) (f : Rule K Γ σ σ') (s : Store K Γ σ) : Store K Γ σ' :=
  s.apply (f s.mem (inputCell x s.inp) s.reads)

end Store

/-- A machine. `out q = some true` says that `q` is an accepting state, `out q = some false` that it
is a rejecting state; in all other states the machine makes a step by the rule `move`. -/
structure Machine where
  K : Type
  Γ : Type
  Q : Type
  finK : Finite K
  finΓ : Finite Γ
  finQ : Finite Q
  blank : Γ
  start : Q
  out : Q → Option Bool
  move : Rule K Γ Q Q

namespace Machine
variable (M : Machine)

abbrev Conf := Store M.K M.Γ M.Q

/-- One step; a machine that has stopped stays as it is. -/
def next (x : List Bool) (s : M.Conf) : M.Conf :=
  if (M.out s.mem).isSome then s else s.fire x M.move

/-- The first configuration: empty work tapes, all heads at the cell `0`. -/
def init : M.Conf := ⟨M.start, 0, fun _ => ⟨fun _ => M.blank, 0⟩⟩

/-- The configuration after `n` steps, or the last one if the machine stops earlier. -/
def run (x : List Bool) (n : ℕ) : M.Conf := (M.next x)^[n] M.init

/-- From the configuration `s` the machine stops after at most `n` steps, with the answer `b`. -/
def StopsFrom (x : List Bool) (s : M.Conf) (n : ℕ) (b : Bool) : Prop :=
  M.out ((M.next x)^[n] s).mem = some b

/-- `M` decides `L`, with at most `t |x|` steps for each word `x`. -/
def DecidesIn (L : Set (List Bool)) (t : ℕ → ℕ) : Prop :=
  ∀ x, ∃ b, M.StopsFrom x M.init (t x.length) b ∧ (b = true ↔ x ∈ L)

variable {M}

lemma next_of_out {x : List Bool} {s : M.Conf} {b : Bool} (h : M.out s.mem = some b) :
    M.next x s = s := by simp [next, h]

lemma next_of_none {x : List Bool} {s : M.Conf} (h : M.out s.mem = none) :
    M.next x s = s.fire x M.move := by simp [next, h]

lemma StopsFrom.mono {x : List Bool} {s : M.Conf} {m n : ℕ} {b : Bool}
    (h : M.StopsFrom x s m b) (le : m ≤ n) : M.StopsFrom x s n b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  unfold StopsFrom at *
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed (next_of_out h)]
  exact h

lemma StopsFrom.unique {x : List Bool} {s : M.Conf} {m n : ℕ} {a b : Bool}
    (h : M.StopsFrom x s m a) (h' : M.StopsFrom x s n b) : a = b := by
  have h₁ := h.mono (le_max_left m n)
  have h₂ := h'.mono (le_max_right m n)
  unfold StopsFrom at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

lemma DecidesIn.mono {L : Set (List Bool)} {t u : ℕ → ℕ} (h : M.DecidesIn L t)
    (le : ∀ n, t n ≤ u n) : M.DecidesIn L u := fun x => by
  obtain ⟨b, hb, e⟩ := h x
  exact ⟨b, hb.mono (le _), e⟩

end Machine

/-- `L` can be decided in time `t`. -/
def InTime (L : Set (List Bool)) (t : ℕ → ℕ) : Prop := ∃ M : Machine, M.DecidesIn L t

/-- The problems that can be decided in time `C (n+1)^k` for some constants. -/
def P : Set (Set (List Bool)) := {L | ∃ C k : ℕ, InTime L fun n => C * (n + 1) ^ k}

/-- The problems that can be decided in time `2^(C (n+1)^k)` for some constants. -/
def EXP : Set (Set (List Bool)) := {L | ∃ C k : ℕ, InTime L fun n => 2 ^ (C * (n + 1) ^ k)}

/-! ### A structured language -/

/-- A test of the memory and of the symbols that are read. -/
abbrev Test (K Γ σ : Type) := σ → Option Bool → (K → Γ) → Bool

def Store.check {K Γ σ : Type} (x : List Bool) (c : Test K Γ σ) (s : Store K Γ σ) : Bool :=
  c s.mem (inputCell x s.inp) s.reads

/-- Programs with a finite memory `σ`. -/
inductive Prog (K Γ σ : Type)
  | act (f : Rule K Γ σ σ)
  | seq (p q : Prog K Γ σ)
  | ite (c : Test K Γ σ) (p q : Prog K Γ σ)
  | loop (c : Test K Γ σ) (p : Prog K Γ σ)

/-- `Eval x p s n t`: on the input `x` the program `p` leads from `s` to `t` in exactly `n` steps.
An instruction is one step, and so is each test. -/
inductive Eval {K Γ σ : Type} (x : List Bool) : Prog K Γ σ → Store K Γ σ → ℕ → Store K Γ σ → Prop
  | act (f s) : Eval x (.act f) s 1 (s.fire x f)
  | seq {p q s t u n m} : Eval x p s n t → Eval x q t m u → Eval x (.seq p q) s (m + n) u
  | ite_true {c p q s t n} : s.check x c = true → Eval x p s n t → Eval x (.ite c p q) s (n + 1) t
  | ite_false {c p q s t n} : s.check x c = false → Eval x q s n t → Eval x (.ite c p q) s (n + 1) t
  | loop_false {c p s} : s.check x c = false → Eval x (.loop c p) s 1 s
  | loop_true {c p s t u n m} : s.check x c = true → Eval x p s n t → Eval x (.loop c p) t m u →
      Eval x (.loop c p) s (m + (n + 1)) u

namespace Prog
variable {K Γ σ : Type}

/-- The program points; each becomes a state of the machine, together with the memory. -/
abbrev Label : Prog K Γ σ → Type
  | .act _ => Unit
  | .seq p q => Label p ⊕ Label q
  | .ite _ p q => Unit ⊕ Label p ⊕ Label q
  | .loop _ p => Unit ⊕ Label p

lemma finLabel : (p : Prog K Γ σ) → Finite p.Label
  | .act _ => inferInstanceAs (Finite Unit)
  | .seq p q => by have := p.finLabel; have := q.finLabel; exact inferInstanceAs (Finite (_ ⊕ _))
  | .ite _ p q => by
    have := p.finLabel; have := q.finLabel; exact inferInstanceAs (Finite (Unit ⊕ _ ⊕ _))
  | .loop _ p => by have := p.finLabel; exact inferInstanceAs (Finite (Unit ⊕ _))

def entry : (p : Prog K Γ σ) → p.Label
  | .act _ => ()
  | .seq p _ => .inl p.entry
  | .ite _ _ _ => .inl ()
  | .loop _ _ => .inl ()

/-- Change only the state. -/
def idle {τ : Type} (q : τ) (r : K → Γ) : Action K Γ τ := ⟨q, 0, r, fun _ => 0⟩

/-- The transition rule at each program point. The program continues at `next` when it ends. -/
def rule {Λ : Type} : (p : Prog K Γ σ) → (p.Label → Λ) → Λ → p.Label → Rule K Γ σ (Λ × σ)
  | .act f, _, next, _ => fun m i r =>
    ⟨(next, (f m i r).next), (f m i r).inMove, (f m i r).write, (f m i r).move⟩
  | .seq p q, em, _, .inl l => p.rule (em ∘ Sum.inl) (em (.inr q.entry)) l
  | .seq _ q, em, next, .inr l => q.rule (em ∘ Sum.inr) next l
  | .ite c p q, em, _, .inl _ => fun m i r =>
    idle (if c m i r then em (.inr (.inl p.entry)) else em (.inr (.inr q.entry)), m) r
  | .ite _ p _, em, next, .inr (.inl l) => p.rule (fun l => em (.inr (.inl l))) next l
  | .ite _ _ q, em, next, .inr (.inr l) => q.rule (fun l => em (.inr (.inr l))) next l
  | .loop c p, em, next, .inl _ => fun m i r =>
    idle (if c m i r then em (.inr p.entry) else next, m) r
  | .loop _ p, em, _, .inr l => p.rule (em ∘ Sum.inr) (em (.inl ())) l

/-- The machine of a program. It stops at the end of the program with the answer `ans`. -/
def compile [Finite K] [Finite Γ] [Finite σ] (p : Prog K Γ σ) (blank : Γ) (start : σ)
    (ans : σ → Bool) : Machine where
  K := K
  Γ := Γ
  Q := Option p.Label × σ
  finK := inferInstance
  finΓ := inferInstance
  finQ := by have := p.finLabel; infer_instance
  blank := blank
  start := (some p.entry, start)
  out q := q.1.elim (some (ans q.2)) fun _ => none
  move q := q.1.elim (fun _ r => idle q r) fun l => p.rule some none l q.2

end Prog

section Compile
variable {K Γ σ Λ : Type}

/-- The configuration with the memory `s` at the program point `l`. -/
def Store.at (s : Store K Γ σ) (l : Λ) : Store K Γ (Λ × σ) := ⟨(l, s.mem), s.inp, s.tape⟩

lemma Store.apply_idle {τ : Type} (s : Store K Γ σ) (q : τ) :
    s.apply (Prog.idle q s.reads) = ⟨q, s.inp, s.tape⟩ := by
  ext <;> simp [Store.apply, Prog.idle, Tape.act, Store.reads, Tape.read]

private lemma eval_steps {x : List Bool} {p : Prog K Γ σ} {s t : Store K Γ σ} {n : ℕ}
    (h : Eval x p s n t) (G : Store K Γ (Λ × σ) → Store K Γ (Λ × σ)) (em : p.Label → Λ)
    (nx : Λ) (hG : ∀ l (s : Store K Γ σ), G (s.at (em l)) = s.fire x (p.rule em nx l)) :
    G^[n] (s.at (em p.entry)) = t.at nx := by
  induction h generalizing nx with
  | act f s => simpa [Store.fire, Store.apply, Store.at, Prog.rule] using hG () s
  | @seq p q s t u n m _ _ hp hq =>
    rw [Function.iterate_add_apply]
    have h₁ := hp (em ∘ Sum.inl) (em (.inr q.entry)) fun l => hG (.inl l)
    have h₂ := hq (em ∘ Sum.inr) nx fun l => hG (.inr l)
    simp only [Function.comp_apply] at h₁ h₂
    simp only [Prog.entry, h₁, h₂]
  | @ite_true c p q s t n hc _ hp =>
    rw [Function.iterate_succ_apply]
    have e := hG (.inl ()) s
    simp only [Store.check] at hc
    simp only [Store.fire, Prog.rule, hc, ite_true, Store.apply_idle] at e
    simp only [Prog.entry, e]
    exact hp (fun l => em (.inr (.inl l))) nx fun l => hG (.inr (.inl l))
  | @ite_false c p q s t n hc _ hq =>
    rw [Function.iterate_succ_apply]
    have e := hG (.inl ()) s
    simp only [Store.check] at hc
    simp only [Store.fire, Prog.rule, hc, Store.apply_idle] at e
    simp only [Prog.entry, e]
    exact hq (fun l => em (.inr (.inr l))) nx fun l => hG (.inr (.inr l))
  | @loop_false c p s hc =>
    have e := hG (.inl ()) s
    simp only [Store.check] at hc
    simp only [Store.fire, Prog.rule, hc, Store.apply_idle] at e
    simp only [Bool.false_eq_true, ite_false] at e
    exact e
  | @loop_true c p s t u n m hc _ _ hp hl =>
    rw [Function.iterate_add_apply, Function.iterate_succ_apply]
    have e := hG (.inl ()) s
    simp only [Store.check] at hc
    simp only [Store.fire, Prog.rule, hc, ite_true, Store.apply_idle] at e
    have h₁ := hp (em ∘ Sum.inr) (em (.inl ())) fun l => hG (.inr l)
    have h₂ := hl em nx hG
    change G^[m] (G^[n] (G (s.at (em (.inl ()))))) = _
    rw [e]
    change G^[m] (G^[n] (s.at (em (.inr p.entry)))) = _
    exact (congrArg _ h₁).trans h₂

variable [Finite K] [Finite Γ] [Finite σ]

/-- The machine of a program makes exactly the steps that `Eval` counts, and then it has stopped. -/
theorem compile_run {x : List Bool} {p : Prog K Γ σ} {s t : Store K Γ σ} {n : ℕ}
    (h : Eval x p s n t) (blank : Γ) (start : σ) (ans : σ → Bool) :
    ((p.compile blank start ans).next x)^[n] (s.at (some p.entry)) = t.at none :=
  eval_steps h _ some none fun l s =>
    Machine.next_of_none (M := p.compile blank start ans) (s := s.at (some l)) rfl

lemma compile_stops {x : List Bool} {p : Prog K Γ σ} {s t : Store K Γ σ} {n : ℕ}
    (h : Eval x p s n t) (blank : Γ) (start : σ) (ans : σ → Bool) :
    (p.compile blank start ans).StopsFrom x (s.at (some p.entry)) n (ans t.mem) := by
  unfold Machine.StopsFrom; rw [compile_run h]; rfl

end Compile

/-! ### Correctness with a step bound -/

section Triple
variable {K Γ σ : Type} {x : List Bool}

/-- From each store with `A` the program reaches in at most `B` steps a store with `Z`. -/
def Triple (x : List Bool) (A : Store K Γ σ → Prop) (p : Prog K Γ σ) (B : ℕ)
    (Z : Store K Γ σ → Prop) : Prop :=
  ∀ s, A s → ∃ n t, n ≤ B ∧ Eval x p s n t ∧ Z t

variable {A Z Y : Store K Γ σ → Prop} {p q : Prog K Γ σ} {B C : ℕ}

lemma Triple.act {f : Rule K Γ σ σ} (h : ∀ s, A s → Z (s.fire x f)) :
    Triple x A (.act f) 1 Z := fun s hs => ⟨1, _, le_rfl, .act f s, h s hs⟩

lemma Triple.seq (h : Triple x A p B Z) (h' : Triple x Z q C Y) :
    Triple x A (.seq p q) (B + C) Y := fun s hs => by
  obtain ⟨n, t, hn, e, ht⟩ := h s hs
  obtain ⟨m, u, hm, e', hu⟩ := h' t ht
  exact ⟨m + n, u, by omega, e.seq e', hu⟩

lemma Triple.weaken {A' Z' : Store K Γ σ → Prop} (h : Triple x A p B Z) (hA : ∀ s, A' s → A s)
    (hB : B ≤ C) (hZ : ∀ s, Z s → Z' s) : Triple x A' p C Z' := fun s hs => by
  obtain ⟨n, t, hn, e, ht⟩ := h s (hA s hs)
  exact ⟨n, t, hn.trans hB, e, hZ t ht⟩

/-- A loop with `N` rounds, where `I i` holds after `i` rounds and round `i` takes at most `B i`
steps. -/
lemma Triple.loop {c : Test K Γ σ} (I : ℕ → Store K Γ σ → Prop) (N : ℕ) (B : ℕ → ℕ)
    (go : ∀ i < N, ∀ s, I i s → s.check x c = true) (stop : ∀ s, I N s → s.check x c = false)
    (body : ∀ i < N, Triple x (I i) p (B i) (I (i + 1))) :
    Triple x (I 0) (.loop c p) (∑ i ∈ Finset.range N, (B i + 1) + 1) (I N) := by
  induction N generalizing I B with
  | zero => exact fun s hs => ⟨1, s, by simp, .loop_false (stop s hs), hs⟩
  | succ N ih =>
    intro s hs
    obtain ⟨n, t, hn, e, ht⟩ := body 0 (by omega) s hs
    obtain ⟨m, u, hm, e', hu⟩ := ih (fun i => I (i + 1)) (fun i => B (i + 1))
      (fun i hi => go (i + 1) (by omega)) stop (fun i hi => body (i + 1) (by omega)) t ht
    refine ⟨_, u, ?_, .loop_true (go 0 (by omega) s hs) e e', hu⟩
    rw [Finset.sum_range_succ']; omega

/-- The same with one bound for all rounds. -/
lemma Triple.loop_const {c : Test K Γ σ} (I : ℕ → Store K Γ σ → Prop) (N B : ℕ)
    (go : ∀ i < N, ∀ s, I i s → s.check x c = true) (stop : ∀ s, I N s → s.check x c = false)
    (body : ∀ i < N, Triple x (I i) p B (I (i + 1))) :
    Triple x (I 0) (.loop c p) (N * (B + 1) + 1) (I N) := by
  simpa using Triple.loop I N (fun _ => B) go stop body

/-- `n` times the same program (and one idle step). -/
def Prog.rep (p : Prog K Γ σ) : ℕ → Prog K Γ σ
  | 0 => .act fun m _ r => Prog.idle m r
  | n + 1 => .seq p (p.rep n)

lemma Triple.rep (I : ℕ → Store K Γ σ → Prop) (N B : ℕ)
    (body : ∀ i < N, Triple x (I i) p B (I (i + 1))) :
    Triple x (I 0) (p.rep N) (N * B + 1) (I N) := by
  induction N generalizing I with
  | zero =>
    refine (Triple.act fun s hs => ?_).weaken (fun _ h => h) (by simp) fun _ h => h
    rw [Store.fire, Store.apply_idle]; exact hs
  | succ N ih =>
    refine ((body 0 (by omega)).seq (ih (fun i => I (i + 1)) fun i hi => body (i + 1)
      (by omega))).weaken (fun _ h => h) ?_ fun _ h => h
    rw [Nat.succ_mul]; omega

/-- A loop over single steps that ends at the first moment when the test fails; `s i` is the store
after `i` rounds. -/
lemma loop_first {c : Test K Γ σ} {f : Rule K Γ σ σ} (s : ℕ → Store K Γ σ) (N : ℕ)
    (step : ∀ i, (s i).check x c = true → (s i).fire x f = s (i + 1))
    (stop : (s N).check x c = false) :
    ∃ i ≤ N, (s i).check x c = false ∧ (∀ j < i, (s j).check x c = true) ∧
      Eval x (.loop c (.act f)) (s 0) (2 * i + 1) (s i) := by
  induction N generalizing s with
  | zero => exact ⟨0, le_rfl, stop, by simp, .loop_false stop⟩
  | succ N ih =>
    cases h : (s 0).check x c with
    | false => exact ⟨0, by omega, h, by simp, .loop_false h⟩
    | true =>
      obtain ⟨i, hi, hs, hj, e⟩ := ih (fun i => s (i + 1)) (fun i => step (i + 1)) stop
      refine ⟨i + 1, by omega, hs, fun j hj' => ?_, ?_⟩
      · cases j with
        | zero => exact h
        | succ j => exact hj j (by omega)
      · have := Eval.loop_true h (.act f (s 0)) (step 0 h ▸ e)
        exact this

end Triple

/-! ### Input words and marks on a tape -/

lemma inputCell_neg {x : List Bool} {z : ℤ} (h : z < 0) : inputCell x z = none := by
  simp [inputCell, h]

lemma inputCell_nat (x : List Bool) (i : ℕ) : inputCell x i = x[i]? := by simp [inputCell]

lemma inputCell_isSome {x : List Bool} {z : ℤ} :
    (inputCell x z).isSome = true ↔ 0 ≤ z ∧ z < x.length := by
  unfold inputCell
  split_ifs with h
  · rw [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff]; omega
  · simp; omega

/-- A tape with `some true` in the cells `0, …, n - 1` and nothing else. -/
def marks (n : ℕ) (z : ℤ) : Option Bool := if 0 ≤ z ∧ z < n then some true else none

lemma marks_push (n : ℕ) : Function.update (marks n) n (some true) = marks (n + 1) := by
  funext z
  by_cases h : z = n
  · subst h; simp [marks]
  · rw [Function.update_of_ne h]; unfold marks; push_cast; congr 1; apply propext; omega

lemma marks_pop (n : ℕ) : Function.update (marks (n + 1)) n none = marks n := by
  funext z
  by_cases h : z = n
  · subst h; simp [marks]
  · rw [Function.update_of_ne h]; unfold marks; push_cast; congr 1; apply propext; omega

end Arche.Lessons.Complexity.TapeMachine
