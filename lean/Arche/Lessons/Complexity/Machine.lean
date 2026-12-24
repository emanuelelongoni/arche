import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Turing machines, time and space

The definitions of the atom logic.complexity.machine: a finite set of states, a finite set of
symbols with a blank, one read-only input tape with the word between two end marks, finitely many
work tapes, and a transition relation. A machine is deterministic if the relation leaves at most
one possibility. Space is the number of the cells that the head visits on a work tape.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

/-- What one can read on the input tape: a letter or one of the two end marks. -/
inductive Sign
  | left
  | right
  | bit (b : Bool)
  deriving DecidableEq, Fintype

/-- A head moves by at most one cell. -/
inductive Dir
  | L
  | S
  | R
  deriving DecidableEq, Fintype

def Dir.int : Dir → ℤ
  | .L => -1
  | .S => 0
  | .R => 1

/-- The input tape: the left mark in cell `0`, then the word, then the right mark. -/
def sign (x : List Bool) : ℕ → Sign
  | 0 => .left
  | p + 1 => (x[p]?).elim .right .bit

/-- The input head stays on the word and its two end marks. -/
def shift (x : List Bool) (p : ℕ) : Dir → ℕ
  | .L => p - 1
  | .S => p
  | .R => min (p + 1) (x.length + 1)

/-- A configuration: state, position on the input tape, contents and head of each work tape. -/
@[ext] structure Cfg (ι Γ Q : Type) where
  q : Q
  p : ℕ
  tape : ι → ℤ → Γ
  head : ι → ℤ

variable {ι Γ Q Q' : Type}

/-- A transition relation: state, input sign and symbols read; then new state, move on the input
tape, symbols written and moves on the work tapes. -/
abbrev Table (ι Γ Q Q' : Type) :=
  Q → Sign → (ι → Γ) → Q' → Dir → (ι → Γ) → (ι → Dir) → Prop

/-- The effect of a transition on configurations. -/
def Table.Step (x : List Bool) (tr : Table ι Γ Q Q') (c : Cfg ι Γ Q) (c' : Cfg ι Γ Q') : Prop :=
  ∃ d g μ, tr c.q (sign x c.p) (fun i => c.tape i (c.head i)) c'.q d g μ ∧
    c'.p = shift x c.p d ∧
    (c'.tape = fun i => Function.update (c.tape i) (c.head i) (g i)) ∧
    (c'.head = fun i => c.head i + (μ i).int)

/-- At most one possibility in each situation. -/
def Table.Det (tr : Table ι Γ Q Q') : Prop :=
  ∀ q a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂, tr q a g q₁ d₁ g₁ μ₁ → tr q a g q₂ d₂ g₂ μ₂ →
    q₁ = q₂ ∧ d₁ = d₂ ∧ g₁ = g₂ ∧ μ₁ = μ₂

lemma Table.Det.step {tr : Table ι Γ Q Q'} (h : tr.Det) {x c c₁ c₂}
    (h₁ : tr.Step x c c₁) (h₂ : tr.Step x c c₂) : c₁ = c₂ := by
  obtain ⟨d, g, μ, a, b, e, f⟩ := h₁
  obtain ⟨d', g', μ', a', b', e', f'⟩ := h₂
  obtain ⟨q, rfl, rfl, rfl⟩ := h _ _ _ _ _ _ _ _ _ _ _ a a'
  exact Cfg.ext q (b.trans b'.symm) (e.trans e'.symm) (f.trans f'.symm)

/-- A (nondeterministic) Turing machine. It goes on until it is in an accepting or a rejecting
state. -/
structure TM where
  ι : Type
  Q : Type
  Γ : Type
  finι : Finite ι
  finQ : Finite Q
  finΓ : Finite Γ
  blank : Γ
  start : Q
  acc : Set Q
  rej : Set Q
  disj : Disjoint acc rej
  tr : Table ι Γ Q Q
  total : ∀ q, q ∉ acc ∪ rej → ∀ a g, ∃ q' d g' μ, tr q a g q' d g' μ

namespace TM
variable (M : TM)

abbrev Conf := Cfg M.ι M.Γ M.Q

/-- The beginning: starting state, heads at `0`, empty work tapes. -/
def init : M.Conf := ⟨M.start, 0, fun _ _ => M.blank, fun _ => 0⟩

/-- One step of the computation on the input `x`. -/
def Step (x : List Bool) (c c' : M.Conf) : Prop :=
  c.q ∉ M.acc ∪ M.rej ∧ M.tr.Step x c c'

/-- `f 0, …, f N` is a possible computation on `x` (perhaps not yet finished). -/
def Comp (x : List Bool) (f : ℕ → M.Conf) (N : ℕ) : Prop :=
  f 0 = M.init ∧ ∀ i < N, M.Step x (f i) (f (i + 1))

/-- The configurations that can be reached on the input `x`. -/
def Reach (x : List Bool) (c : M.Conf) : Prop := ReflTransGen (M.Step x) M.init c

/-- Some possible computation accepts. -/
def Accepts (x : List Bool) : Prop := ∃ c, M.Reach x c ∧ c.q ∈ M.acc

/-- In every possible computation at most `s |x|` cells are visited on each work tape. -/
def InSpace (s : ℕ → ℕ) : Prop :=
  ∀ x f N, M.Comp x f N → ∀ i : M.ι,
    ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤ s x.length

/-- At most one next step. -/
def Det : Prop := ∀ q, q ∉ M.acc ∪ M.rej → ∀ a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂,
  M.tr q a g q₁ d₁ g₁ μ₁ → M.tr q a g q₂ d₂ g₂ μ₂ → q₁ = q₂ ∧ d₁ = d₂ ∧ g₁ = g₂ ∧ μ₁ = μ₂

/-- The machine accepts exactly the words of `L`. -/
def AcceptsSet (L : Set (List Bool)) : Prop := ∀ x, M.Accepts x ↔ x ∈ L

/-- A deterministic machine that stops for every word and accepts exactly the words of `L`. -/
def Decides (L : Set (List Bool)) : Prop :=
  M.Det ∧ (∀ x, ∃ c, M.Reach x c ∧ c.q ∈ M.acc ∪ M.rej) ∧ M.AcceptsSet L

/-- For each input of length `n` the deterministic machine stops, and then exactly `s n` cells of
one work tape carry a certain mark. -/
def Marks (s : ℕ → ℕ) : Prop :=
  M.Det ∧ ∃ (i : M.ι) (mark : M.Γ), mark ≠ M.blank ∧ ∀ x, ∃ c, M.Reach x c ∧
    c.q ∈ M.acc ∪ M.rej ∧ {z | c.tape i z = mark}.ncard = s x.length

variable {M}

lemma Reach.comp {x c} (h : M.Reach x c) : ∃ f N, M.Comp x f N ∧ f N = c := by
  induction h with
  | refl => exact ⟨fun _ => M.init, 0, ⟨rfl, by simp⟩, rfl⟩
  | @tail b c _ s ih =>
    obtain ⟨f, N, ⟨h0, h⟩, e⟩ := ih
    refine ⟨fun i => if i ≤ N then f i else c, N + 1, ⟨by simp [h0], fun i hi => ?_⟩, by simp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
    · simpa [l.le, Nat.succ_le_of_lt l] using h i l
    · simpa [e] using s

lemma Comp.reach {x f N} (h : M.Comp x f N) : ∀ i ≤ N, M.Reach x (f i) := by
  intro i hi
  induction i with
  | zero => rw [h.1]; exact .refl
  | succ i ih => exact (ih (by omega)).tail (h.2 i (by omega))

/-- If all heads stay between two bounds, then the space is bounded. -/
lemma space_of_bounds {x f N} (h : M.Comp x f N) (i : M.ι) (a b : ℤ)
    (hb : ∀ c, M.Reach x c → a ≤ c.head i ∧ c.head i < b) :
    ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤ (b - a).toNat := by
  rw [← Int.card_Ico]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_Ico.mpr (hb _ (h.reach j (by simpa [Nat.lt_succ_iff] using hj)))

lemma step_head {x} {c c' : M.Conf} (h : M.Step x c c') (i : M.ι) :
    |c'.head i - c.head i| ≤ 1 := by
  obtain ⟨-, d, g, μ, -, -, -, e⟩ := h
  rw [e]
  change |c.head i + (μ i).int - c.head i| ≤ 1
  generalize μ i = t
  cases t <;> simp [Dir.int]

/-- A head that visits at most `S` cells stays at a distance less than `S` from the beginning. -/
lemma head_lt {x c S} (h : M.Reach x c) (i : M.ι)
    (hs : ∀ f N, M.Comp x f N → ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤ S) :
    |c.head i| < S := by
  obtain ⟨f, N, hf, rfl⟩ := h.comp
  have all : ∀ j ≤ N, ∀ z : ℤ, (0 ≤ z ∧ z ≤ (f j).head i ∨ (f j).head i ≤ z ∧ z ≤ 0) →
      z ∈ (Finset.range (N + 1)).image fun j => (f j).head i := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      rw [hf.1] at hz
      have : z = 0 := by simp only [init] at hz; omega
      exact Finset.mem_image.mpr ⟨0, by simp, by simp [hf.1, init, this]⟩
    | succ j ih =>
      intro hj z hz
      by_cases e : z = (f (j + 1)).head i
      · exact Finset.mem_image.mpr ⟨j + 1, by simpa [Nat.lt_succ_iff] using hj, e.symm⟩
      · have := abs_le.mp (step_head (hf.2 j (by omega)) i)
        exact ih (by omega) z (by omega)
  have card := hs f N hf
  by_contra! far
  have sub : Finset.Icc (min 0 ((f N).head i)) (max 0 ((f N).head i)) ⊆
      (Finset.range (N + 1)).image fun j => (f j).head i := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    exact all N le_rfl z (by omega)
  have := Finset.card_le_card sub
  rw [Int.card_Icc] at this
  rcases abs_cases ((f N).head i) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

/-- In a deterministic machine all configurations lie on the way to the last one. -/
lemma Det.path (det : M.Det) {x c e} (hc : M.Reach x c) (he : M.Reach x e)
    (stop : e.q ∈ M.acc ∪ M.rej) : ReflTransGen (M.Step x) c e := by
  have uniq : Relator.RightUnique (M.Step x) := by
    rintro a b c ⟨h, d, g, μ, t, p, q, r⟩ ⟨_, d', g', μ', t', p', q', r'⟩
    obtain ⟨u, rfl, rfl, rfl⟩ := det _ h _ _ _ _ _ _ _ _ _ _ t t'
    exact Cfg.ext u (p.trans p'.symm) (q.trans q'.symm) (r.trans r'.symm)
  rcases ReflTransGen.total_of_right_unique uniq hc he with h | h
  · exact h
  · rcases ReflTransGen.cases_head h with rfl | ⟨b, s, _⟩
    · exact .refl
    · exact absurd stop s.1

end TM
end Arche.Lessons.Complexity.Machine
