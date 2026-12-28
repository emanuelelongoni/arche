import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

namespace Arche.Lessons.Next.N13Memory.NoDouble

open scoped Computability

inductive Letter | a | b
  deriving DecidableEq, Fintype

open Letter

/-- The words in which `aa` does not occur. -/
def L : Language Letter := {w | ¬ [a, a] <:+: w}

/-- No two neighbours are both `a`. -/
lemma mem_iff (w : List Letter) : w ∈ L ↔ w.IsChain (fun x y => ¬ (x = a ∧ y = a)) := by
  change ¬ [a, a] <:+: w ↔ _
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.infix_cons_iff, not_or, ih]
    cases w with
    | nil => simp
    | cons y w =>
      rw [List.isChain_cons_cons]
      simp [List.cons_prefix_cons, eq_comm]

/-- What `aa` can do in a word that is put together from two. -/
lemma append_iff (u v : List Letter) :
    u ++ v ∈ L ↔ u ∈ L ∧ v ∈ L ∧ ¬ (u.getLast? = some a ∧ v.head? = some a) := by
  simp only [mem_iff, List.isChain_append, Option.mem_def]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h ⟨p, q⟩
    exact h a p a q ⟨rfl, rfl⟩
  · rintro h x p y q ⟨rfl, rfl⟩
    exact h ⟨p, q⟩

lemma nil_mem : [] ∈ L := by simp [mem_iff]
lemma single (x : Letter) : [x] ∈ L := by simp [mem_iff]

/-- The words of `L` that do not begin with `a`. -/
def afterA : Language Letter := {w | w ∈ L ∧ w.head? ≠ some a}

lemma future_other {u : List Letter} (h : u ∈ L) (e : u.getLast? ≠ some a) :
    L.leftQuotient u = L := by
  apply Language.ext
  intro v
  rw [Language.mem_leftQuotient, append_iff]
  tauto

lemma future_a {u : List Letter} (h : u ∈ L) (e : u.getLast? = some a) :
    L.leftQuotient u = afterA := by
  apply Language.ext
  intro v
  rw [Language.mem_leftQuotient, append_iff]
  change _ ↔ v ∈ L ∧ v.head? ≠ some a
  tauto

lemma future_lost {u : List Letter} (h : u ∉ L) : L.leftQuotient u = 0 := by
  apply Language.ext
  intro v
  rw [Language.mem_leftQuotient, append_iff]
  exact iff_of_false (fun g => h g.1) (Language.notMem_zero v)

/-- Step 1. The three futures. -/
lemma futures : Set.range L.leftQuotient = {L, afterA, 0} := by
  ext K
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    by_cases h : u ∈ L
    · by_cases e : u.getLast? = some a
      · exact .inr (.inl (future_a h e))
      · exact .inl (future_other h e)
    · exact .inr (.inr (future_lost h))
  · rintro (rfl | rfl | rfl)
    · exact ⟨[], rfl⟩
    · exact ⟨[a], future_a (single a) rfl⟩
    · exact ⟨[a, a], future_lost fun h => h (List.infix_refl _)⟩

/-- They are different: `a` is only in the first, and `ε` is in the second. -/
lemma three : (Set.range L.leftQuotient).ncard = 3 := by
  have a1 : [a] ∉ afterA := fun h => h.2 rfl
  have e2 : [] ∈ afterA := ⟨nil_mem, by simp⟩
  have h12 : L ≠ afterA := fun h => a1 (h ▸ single a)
  have h13 : L ≠ 0 := fun h => Language.notMem_zero _ (h ▸ single a)
  have h23 : afterA ≠ 0 := fun h => Language.notMem_zero _ (h ▸ e2)
  rw [futures, Set.ncard_eq_three]
  exact ⟨_, _, _, h12, h13, h23, rfl⟩

inductive State | nothing | justA | lost
  deriving DecidableEq, Fintype

/-- The automaton: `b` leads from the first two to the first, `a` from the first to the
second and from there to the third, which is never left. -/
def machine : DFA Letter State where
  start := .nothing
  step
    | .nothing, a => .justA
    | .nothing, b => .nothing
    | .justA, a => .lost
    | .justA, b => .nothing
    | .lost, _ => .lost
  accept := {.nothing, .justA}

lemma machine_state (w : List Letter) :
    (w ∈ L ∧ w.getLast? ≠ some a ∧ machine.eval w = .nothing) ∨
    (w ∈ L ∧ w.getLast? = some a ∧ machine.eval w = .justA) ∨
    (w ∉ L ∧ machine.eval w = .lost) := by
  induction w using List.reverseRecOn with
  | nil => exact .inl ⟨nil_mem, by simp, rfl⟩
  | append_singleton w x ih =>
    rw [DFA.eval_append_singleton, append_iff]
    rcases ih with ⟨h, l, e⟩ | ⟨h, l, e⟩ | ⟨h, e⟩ <;> rw [e] <;> cases x <;>
      simp [*, single, machine]

lemma machine_accepts : machine.accepts = L := by
  apply Language.ext
  intro w
  rw [DFA.mem_accepts]
  rcases machine_state w with ⟨h, _, e⟩ | ⟨h, _, e⟩ | ⟨h, e⟩ <;> rw [e] <;>
    simp [h, machine]

/-- The language that consists of the word with the one letter `x`. -/
def letter (x : Letter) : Language Letter := {[x]}

/-- The pieces `b` and `ab`. -/
def pieces : Language Letter := letter b + letter a * letter b

lemma mem_pieces (w : List Letter) : w ∈ pieces ↔ w = [b] ∨ w = [a, b] := by
  rw [pieces, Language.mem_add, Language.mem_mul]
  change w = [b] ∨ (∃ u, u = [a] ∧ ∃ v, v = [b] ∧ u ++ v = w) ↔ _
  simp [eq_comm]

lemma mem_end (w : List Letter) : w ∈ letter a + 1 ↔ w = [a] ∨ w = [] := by
  rw [Language.mem_add, Language.mem_one]
  rfl

/-- Step 2. -/
lemma expression : L = pieces∗ * (letter a + 1) := by
  apply Language.ext
  intro w
  rw [Language.mem_mul]
  constructor
  · -- every `a` except one at the end is followed by a `b`
    have more (p : List Letter) (hp : p ∈ pieces) (w : List Letter)
        (h : ∃ u ∈ pieces∗, ∃ v ∈ letter a + 1, u ++ v = w) :
        ∃ u ∈ pieces∗, ∃ v ∈ letter a + 1, u ++ v = p ++ w := by
      obtain ⟨u, hu, v, hv, rfl⟩ := h
      obtain ⟨l, rfl, hl⟩ := Language.mem_kstar.mp hu
      exact ⟨p ++ l.flatten, Language.mem_kstar.mpr ⟨p :: l, rfl, by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp
        · exact hl y hy⟩, v, hv, by simp⟩
    intro h
    induction n : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      subst n
      match w, h with
      | [], _ => exact ⟨[], Language.nil_mem_kstar _, [], (mem_end _).mpr (.inr rfl), rfl⟩
      | [a], _ => exact ⟨[], Language.nil_mem_kstar _, [a], (mem_end _).mpr (.inl rfl), rfl⟩
      | b :: w, h =>
        exact more [b] ((mem_pieces _).mpr (.inl rfl)) w
          (ih _ (by simp) w ((append_iff [b] w).mp h).2.1 rfl)
      | a :: b :: w, h =>
        exact more [a, b] ((mem_pieces _).mpr (.inr rfl)) w
          (ih _ (by simp) w ((append_iff [a, b] w).mp h).2.1 rfl)
      | a :: a :: w, h => exact (h ⟨[], w, rfl⟩).elim
  · -- a product of pieces contains no `aa` and does not end with `a`
    rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨l, rfl, hl⟩ := Language.mem_kstar.mp hu
    have good : l.flatten ∈ L ∧ l.flatten.getLast? ≠ some a := by
      clear hu
      induction l with
      | nil => exact ⟨nil_mem, by simp⟩
      | cons p l ih =>
        obtain ⟨i, j⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        have hp : p ∈ L ∧ p.getLast? = some b := by
          rcases (mem_pieces p).mp (hl p List.mem_cons_self) with rfl | rfl
          · exact ⟨single b, rfl⟩
          · exact ⟨by simp [mem_iff], rfl⟩
        rw [List.flatten_cons, append_iff, List.getLast?_append, hp.2]
        refine ⟨⟨hp.1, i, by simp⟩, ?_⟩
        cases e : l.flatten.getLast? with
        | none => simp
        | some x => rw [e] at j; simpa using j
    rw [append_iff]
    refine ⟨good.1, ?_, fun h => good.2 h.1⟩
    rcases (mem_end v).mp hv with rfl | rfl
    · exact single a
    · exact nil_mem

/-- The words of length `n` in `L`, and their number. -/
def words (n : ℕ) : Set (List Letter) := {w | w.length = n ∧ w ∈ L}
noncomputable def c (n : ℕ) : ℕ := (words n).ncard

lemma words_finite (n : ℕ) : (words n).Finite :=
  (List.finite_length_eq Letter n).subset fun _ h => h.1

/-- A word of length `n + 2` in `L` ends with `b` or with `ba`. -/
lemma words_split (n : ℕ) :
    words (n + 2) = (· ++ [b]) '' words (n + 1) ∪ (· ++ [b, a]) '' words n := by
  ext w
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨u, y, rfl⟩ : ∃ u y, w = u ++ [y] :=
      ⟨_, _, (List.dropLast_append_getLast (l := w) (by rintro rfl; simp at l)).symm⟩
    simp only [List.length_append, List.length_singleton] at l
    cases y with
    | b => exact .inl ⟨u, ⟨by omega, ((append_iff _ _).mp h).1⟩, rfl⟩
    | a =>
      obtain ⟨v, x, rfl⟩ : ∃ v x, u = v ++ [x] :=
        ⟨_, _, (List.dropLast_append_getLast (l := u) (by rintro rfl; simp at l)).symm⟩
      simp only [List.length_append, List.length_singleton] at l
      have g := (append_iff _ _).mp h
      cases x with
      | a => exact (g.2.2 (by simp)).elim
      | b => exact .inr ⟨v, ⟨by omega, ((append_iff _ _).mp g.1).1⟩, by simp⟩
  · rintro (⟨u, ⟨l, h⟩, rfl⟩ | ⟨u, ⟨l, h⟩, rfl⟩)
    · exact ⟨by simp [l], (append_iff _ _).mpr ⟨h, single b, by simp⟩⟩
    · exact ⟨by simp [l], (append_iff _ _).mpr ⟨h, by simp [mem_iff], by simp⟩⟩

/-- Step 3. -/
lemma recurrence (n : ℕ) : c (n + 2) = c (n + 1) + c n := by
  have disjoint : Disjoint ((· ++ [b]) '' words (n + 1)) ((· ++ [b, a]) '' words n) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, e⟩
    have := congrArg List.getLast? e
    simp at this
  rw [c, words_split, Set.ncard_union_eq disjoint ((words_finite _).image _)
    ((words_finite _).image _), Set.ncard_image_of_injective _ (List.append_left_injective _),
    Set.ncard_image_of_injective _ (List.append_left_injective _)]
  rfl

lemma c_zero : c 0 = 1 := by
  have : words 0 = {[]} := by
    ext w
    simp only [words, Set.mem_ofPred_eq, List.length_eq_zero_iff, Set.mem_singleton_iff]
    exact ⟨And.left, fun h => ⟨h, h ▸ nil_mem⟩⟩
  rw [c, this, Set.ncard_singleton]

lemma c_one : c 1 = 2 := by
  have : words 1 = {[a], [b]} := by
    ext w
    simp only [words, Set.mem_ofPred_eq, List.length_eq_one_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, rfl⟩, -⟩
      cases x <;> simp
    · rintro (rfl | rfl) <;> exact ⟨⟨_, rfl⟩, single _⟩
  rw [c, this, Set.ncard_pair (by simp)]

/-- x.logic.finite.no-double.solution. (a) There are three futures, the automaton
`machine` with three states accepts `L`, and no automaton for `L` has fewer states.
(b) The expression. (c) The recurrence and the numbers up to `c 10 = 144`. -/
theorem solution :
    ((Set.range L.leftQuotient).ncard = 3 ∧
      machine.accepts = L ∧ Fintype.card State = 3 ∧
      ∀ (Q : Type) [Fintype Q] (M : DFA Letter Q), M.accepts = L → 3 ≤ Fintype.card Q) ∧
    L = (letter b + letter a * letter b)∗ * (letter a + 1) ∧
    (c 0 = 1 ∧ c 1 = 2 ∧ (∀ n, c (n + 2) = c (n + 1) + c n) ∧
      (List.range 11).map c = [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144] ∧ c 10 = 144) := by
  have numbers : (List.range 11).map c = [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144] := by
    simp [List.range_succ, recurrence, c_zero, c_one]
  refine ⟨⟨three, machine_accepts, rfl, ?_⟩, expression,
    c_zero, c_one, recurrence, numbers, by simp [recurrence, c_zero, c_one]⟩
  intro Q _ M h
  have choose (K : Set.range L.leftQuotient) : ∃ q, M.acceptsFrom q = K := by
    obtain ⟨_, u, rfl⟩ := K
    exact ⟨M.eval u, by
      change _ = L.leftQuotient u
      rw [← h, Language.leftQuotient_accepts_apply]⟩
  choose f hf using choose
  have inj : Function.Injective f := fun x y e => Subtype.ext (by rw [← hf, ← hf, e])
  have := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_coe_set_eq, three, Nat.card_eq_fintype_card] at this

end Arche.Lessons.Next.N13Memory.NoDouble
