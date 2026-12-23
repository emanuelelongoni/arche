import Arche.Lessons.Complexity.Machine

/-!
# Guessing machines

A nondeterministic machine is given by a partial table; in each state it may also give up. Some
lemmas on acceptance from a given configuration.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

variable {ι Γ Q : Type}

/-- The table with a further state `none`, in which the machine rejects. -/
def Table.orStop (tr : Table ι Γ Q Q) : Table ι Γ (Option Q) (Option Q) :=
  fun q a g q' d g' μ => (∃ r r', q = some r ∧ q' = some r' ∧ tr r a g r' d g' μ) ∨
    (q' = none ∧ d = .S ∧ g' = g ∧ μ = fun _ => .S)

/-- The nondeterministic machine with a given table. -/
def guess [Finite ι] [Finite Q] [Finite Γ] (blank : Γ) (start fin : Q) (tr : Table ι Γ Q Q) :
    TM where
  ι := ι
  Q := Option Q
  Γ := Γ
  finι := inferInstance
  finQ := inferInstance
  finΓ := inferInstance
  blank := blank
  start := some start
  acc := {some fin}
  rej := {none}
  disj := by simp
  tr := tr.orStop
  total _ _ _ g := ⟨none, .S, g, fun _ => .S, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The machine can accept if it goes on from the configuration `c`. -/
def TM.From (M : TM) (x : List Bool) (c : M.Conf) : Prop :=
  ∃ e, ReflTransGen (M.Step x) c e ∧ e.q ∈ M.acc

section
variable [Finite ι] [Finite Q] [Finite Γ] {blank : Γ} {start fin : Q} {tr : Table ι Γ Q Q}
  {x : List Bool}

/-- A step of the table, on configurations with the original states. -/
def wrap (c : Cfg ι Γ Q) : (guess blank start fin tr).Conf := ⟨some c.q, c.p, c.tape, c.head⟩

lemma guess_step {c c' : Cfg ι Γ Q} (h : c.q ≠ fin) (s : tr.Step x c c') :
    (guess blank start fin tr).Step x (wrap c) (wrap c') := by
  obtain ⟨d, g, μ, t, p, T, H⟩ := s
  refine ⟨?_, d, g, μ, .inl ⟨_, _, rfl, rfl, t⟩, p, T, H⟩
  rintro (k | k)
  · exact h (Option.some_injective _ k)
  · cases k

/-- What can happen in one step. -/
lemma guess_cases {c : Cfg ι Γ Q} {c' : (guess blank start fin tr).Conf}
    (s : (guess blank start fin tr).Step x (wrap c) c') :
    c.q ≠ fin ∧ (c'.q = none ∧ c'.head = c.head ∨ ∃ d, c' = wrap d ∧ tr.Step x c d) := by
  obtain ⟨h, d, g, μ, t, p, T, H⟩ := s
  refine ⟨fun k => h (.inl (congrArg some k)), ?_⟩
  rcases t with ⟨r, r', e, e', t⟩ | ⟨e, rfl, rfl, rfl⟩
  · cases e
    exact .inr ⟨⟨r', c'.p, c'.tape, c'.head⟩, Cfg.ext e' rfl rfl rfl, d, g, μ, t, p, T, H⟩
  · refine .inl ⟨e, H.trans ?_⟩
    funext i; simp [wrap, Dir.int]

lemma stopped {c c' : (guess blank start fin tr).Conf} (h : c.q = none)
    (r : ReflTransGen ((guess blank start fin tr).Step x) c c') : c' = c := by
  rcases ReflTransGen.cases_head r with r | ⟨b, s, -⟩
  · exact r.symm
  · exact absurd (.inr h) s.1

/-- An invariant holds for all accepting configurations. -/
lemma guess_inv {I : Cfg ι Γ Q → Prop} (h : ∀ c c', I c → c.q ≠ fin → tr.Step x c c' → I c')
    {c : Cfg ι Γ Q} (h₀ : I c) (acc : (guess blank start fin tr).From x (wrap c)) :
    ∃ c', I c' ∧ c'.q = fin := by
  obtain ⟨e, r, ha⟩ := acc
  have : e.q = none ∨ ∃ d, e = wrap d ∧ I d := by
    clear ha
    induction r with
    | refl => exact .inr ⟨c, rfl, h₀⟩
    | @tail b e _ s ih =>
      rcases ih with n | ⟨d, rfl, hd⟩
      · exact absurd (.inr n) s.1
      · obtain ⟨ne, ⟨n, -⟩ | ⟨d', rfl, k⟩⟩ := guess_cases s
        · exact .inl n
        · exact .inr ⟨d', rfl, h _ _ hd ne k⟩
  rcases this with n | ⟨d, rfl, hd⟩
  · rw [show e.q = some fin from ha] at n; cases n
  · exact ⟨d, hd, Option.some_injective _ ha⟩

/-- An invariant holds for all configurations; if the machine gives up, the heads stay. -/
lemma guess_inv' {I : Cfg ι Γ Q → Prop} (h : ∀ c c', I c → c.q ≠ fin → tr.Step x c c' → I c')
    {c : Cfg ι Γ Q} (h₀ : I c) {e} (r : ReflTransGen ((guess blank start fin tr).Step x) (wrap c) e) :
    ∃ d, I d ∧ e.head = d.head := by
  have : (e.q = none ∧ ∃ d, I d ∧ e.head = d.head) ∨ ∃ d, e = wrap d ∧ I d := by
    induction r with
    | refl => exact .inr ⟨c, rfl, h₀⟩
    | @tail b e _ s ih =>
      rcases ih with n | ⟨d, rfl, hd⟩
      · exact absurd (.inr n.1) s.1
      · obtain ⟨ne, ⟨n, k⟩ | ⟨d', rfl, k⟩⟩ := guess_cases s
        · exact .inl ⟨n, d, hd, k⟩
        · exact .inr ⟨d', rfl, h _ _ hd ne k⟩
  rcases this with ⟨-, n⟩ | ⟨d, rfl, hd⟩
  · exact n
  · exact ⟨d, hd, rfl⟩

/-- If only one step is possible, nothing is lost by it. -/
lemma from_step {c c' : Cfg ι Γ Q} (h : c.q ≠ fin) (s : tr.Step x c c')
    (only : ∀ d, tr.Step x c d → d = c') :
    (guess blank start fin tr).From x (wrap c) ↔ (guess blank start fin tr).From x (wrap c') := by
  constructor
  · rintro ⟨e, r, a⟩
    rcases ReflTransGen.cases_head r with rfl | ⟨b, s', r⟩
    · exact absurd (Option.some_injective _ a) h
    · obtain ⟨-, ⟨n, -⟩ | ⟨d, rfl, k⟩⟩ := guess_cases s'
      · rw [stopped n r, show (guess blank start fin tr).acc = {some fin} from rfl] at a
        rw [show b.q = some fin from a] at n; cases n
      · rw [only d k] at r; exact ⟨e, r, a⟩
  · rintro ⟨e, r, a⟩
    exact ⟨e, .head (guess_step h s) r, a⟩

/-- A way that uses the table only. -/
def Table.Way (tr : Table ι Γ Q Q) (fin : Q) (x : List Bool) : Cfg ι Γ Q → Cfg ι Γ Q → Prop :=
  ReflTransGen fun c c' => c.q ≠ fin ∧ tr.Step x c c'

lemma from_way {c c' : Cfg ι Γ Q} (h : tr.Way fin x c c')
    (a : (guess blank start fin tr).From x (wrap c')) :
    (guess blank start fin tr).From x (wrap c) := by
  obtain ⟨e, r, a⟩ := a
  exact ⟨e, (h.lift wrap fun _ _ h => guess_step h.1 h.2).trans r, a⟩

end

end Arche.Lessons.Complexity.Machine
