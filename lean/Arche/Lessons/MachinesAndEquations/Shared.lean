import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Tactic

/-! Definitions shared by the certificates on machines, rewriting and tiles. -/
namespace Arche.Lessons.MachinesAndEquations.Shared

variable {A B : Type*}

/-- A correspondence problem: a finite list of pairs of words. -/
abbrev Tiles (A : Type*) := List (List A × List A)

def upper (P : Tiles A) (s : List (Fin P.length)) : List A := (s.map fun i => (P.get i).1).flatten
def lower (P : Tiles A) (s : List (Fin P.length)) : List A := (s.map fun i => (P.get i).2).flatten

/-- logic.diagonal.post. A solution is a nonempty sequence of indices with equal rows. -/
def Solvable (P : Tiles A) : Prop := ∃ s, s ≠ [] ∧ upper P s = lower P s

/-- The two rows of a sequence of tiles. -/
abbrev top (t : Tiles A) : List A := (t.map Prod.fst).flatten
abbrev bot (t : Tiles A) : List A := (t.map Prod.snd).flatten

/-- Every sequence of members of a list comes from a sequence of indices. -/
lemma indices {X : Type*} (P t : List X) (h : ∀ p ∈ t, p ∈ P) :
    ∃ s : List (Fin P.length), s.map P.get = t := by
  induction t with
  | nil => exact ⟨[], rfl⟩
  | cons p t ih =>
    obtain ⟨s, rfl⟩ := ih fun q hq => h q (by simp [hq])
    obtain ⟨i, hi⟩ := List.get_of_mem (h p (by simp))
    exact ⟨i :: s, by simp [← hi]⟩

lemma solvable_iff {P : Tiles A} :
    Solvable P ↔ ∃ t : Tiles A, t ≠ [] ∧ (∀ p ∈ t, p ∈ P) ∧ top t = bot t := by
  constructor
  · rintro ⟨s, hs, e⟩
    refine ⟨s.map P.get, by simpa using hs, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact List.get_mem _ _
    · simpa [top, bot, upper, lower, Function.comp_def] using e
  · rintro ⟨t, ht, m, e⟩
    obtain ⟨s, rfl⟩ := indices P t m
    refine ⟨s, by simpa using ht, ?_⟩
    simpa [top, bot, upper, lower, Function.comp_def] using e

/-- The example of logic.diagonal.post, with the solution 2, 1, 1, 3. -/
example : Solvable [([1], [1,1,1]), ([1,0,1,1,1], [1,0]), ([1,0], [0])] :=
  ⟨[1, 0, 0, 2], by simp, by decide⟩

/-- logic.diagonal.rewriting. One step replaces `u` by `v` in `pur`. -/
def Step (R : Tiles A) (w z : List A) : Prop :=
  ∃ u v p r, (u, v) ∈ R ∧ w = p ++ u ++ r ∧ z = p ++ v ++ r

/-- `w ⇒ z`: finitely many steps, possibly none. -/
def Reach (R : Tiles A) : List A → List A → Prop := Relation.ReflTransGen (Step R)

lemma Step.mk {R : Tiles A} {u v : List A} (h : (u, v) ∈ R) (p r : List A) :
    Step R (p ++ u ++ r) (p ++ v ++ r) := ⟨u, v, p, r, h, rfl, rfl⟩

lemma Step.context {R : Tiles A} {w z : List A} (h : Step R w z) (p r : List A) :
    Step R (p ++ w ++ r) (p ++ z ++ r) := by
  obtain ⟨u, v, q, s, m, rfl, rfl⟩ := h
  exact ⟨u, v, p ++ q, s ++ r, m, by simp, by simp⟩

lemma Reach.context {R : Tiles A} {w z : List A} (h : Reach R w z) (p r : List A) :
    Reach R (p ++ w ++ r) (p ++ z ++ r) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (s.context p r)

/-- A decision procedure for `q` gives one for `p` along a computable translation. -/
lemma pull {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop}
    (f : α → β) (hf : Computable f) (h : ∀ a, p a ↔ q (f a)) (d : ComputablePred q) :
    ComputablePred p := ComputablePred.computable_of_manyOneReducible ⟨f, hf, h⟩ d

/-- logic.diagonal.register-machine. The two forms of a line that is not the last one:
`R_j + 1 → a` and `R_j - 1 → a ∣ b`. -/
inductive Line
  | inc (j a : ℕ)
  | dec (j a b : ℕ)

/-- The lines before the last one, with the numbers `0, …, l - 1`. The last line, which says
stop, has the number `prog.length`. -/
abbrev Prog := List Line

/-- The program uses only the registers `0, …, k - 1`, it only names existing lines, and in
`R_j - 1 → a ∣ b` the lines `a` and `b` are different. -/
def Machine (k : ℕ) (prog : Prog) : Prop := ∀ i ∈ prog, match i with
  | .inc j a => j < k ∧ a ≤ prog.length
  | .dec j a b => j < k ∧ a ≤ prog.length ∧ b ≤ prog.length ∧ a ≠ b

/-- One step from a line and the contents of the registers. In the last line nothing happens. -/
def next (prog : Prog) (c : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  match prog[c.1]? with
  | none => c
  | some (.inc j a) => (a, Function.update c.2 j (c.2 j + 1))
  | some (.dec j a b) => if c.2 j = 0 then (b, c.2) else (a, Function.update c.2 j (c.2 j - 1))

/-- The run that begins in the first line, at the time `t`. -/
def run (prog : Prog) (s : ℕ → ℕ) (t : ℕ) : ℕ × (ℕ → ℕ) := (next prog)^[t] (0, s)

/-- The last line is reached. -/
def Stops (prog : Prog) (s : ℕ → ℕ) : Prop := ∃ t, (run prog s t).1 = prog.length

/-- The arguments in the first registers and `0` in the others. -/
def init {n : ℕ} (x : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then x ⟨i, h⟩ else 0

/-- The machine computes the partial function `f`: it stops exactly if `f x` is defined, and then
the register after those of the arguments contains `f x`. -/
def Computes (k : ℕ) (prog : Prog) {n : ℕ} (f : (Fin n → ℕ) →. ℕ) : Prop :=
  Machine k prog ∧ n + 1 ≤ k ∧ ∀ x, (Stops prog (init x) ↔ (f x).Dom) ∧
    ∀ t, (run prog (init x) t).1 = prog.length → (run prog (init x) t).2 n ∈ f x

end Arche.Lessons.MachinesAndEquations.Shared
