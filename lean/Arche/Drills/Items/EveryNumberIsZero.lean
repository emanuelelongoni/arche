import Arche.Lessons.First.W1Sentences.Rules
import Arche.Lessons.First.W1Sentences.Symmetry
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.EveryNumberIsZero

/-!
Certificates for the drills of
`library/drills/dev.logic.sentences.rules.every-number-is-zero.yaml`.

`Derivable Γ φ` is the line `Γ ⊢ φ` of the text, with exactly the rules of `logic.sentences.rules`. It
and the formulas are those of the certificates of the atoms, in `Arche.Lessons.First.W1Sentences`. The
variables `x, y` of the drills are the numbers `0, 1`. "Without assumptions" is `Γ = ∅`.
-/

open Arche.Lessons.First.W1Sentences Syntax Rules Symmetry
open scoped Classical

universe u v w w'

/-- The condition of the rule for proving "every": `x` is not free in any assumption. -/
def Arbitrary {L : Language.{u, v}} (x : ℕ) (Γ : Finset (Formula L)) : Prop :=
  ∀ γ ∈ Γ, x ∉ γ.free

/-! ### Which assumptions are open? -/

/-- The language of the integers with `+` and `·`. -/
abbrev Num : Language := Op True False

/-- `2 · t`, written `t + t`. -/
def dbl (t : Term Num) : Term Num := plus t t

/-- `t · t`. -/
def square (t : Term Num) : Term Num := times trivial t t

/-- "`t` is even": `∃ k, t = 2 · k`, where `k` is the variable `1`. -/
def even (t : Term Num) : Formula Num := .ex 1 (.eq t (dbl (.var 1)))

/-- "`x` is even", or "`n` is even": the variable is `0`. -/
def E : Formula Num := even (.var 0)

/-- `n = 2 · k`. -/
def named : Formula Num := .eq (.var 0) (dbl (.var 1))

/-- The rule of calculation that line 3 uses: `(2k) · (2k) = 2 · 2k²` for every `k`. -/
def law : Formula Num :=
  .all 1 (.eq (square (dbl (.var 1))) (dbl (dbl (square (.var 1)))))

/-- The six lines, each with its open assumptions. The sentence `law` is known all the time. -/
noncomputable def book : Fin 6 → Finset (Formula Num) × Formula Num := ![
  ({E, law}, E),
  ({E, law}, .ex 1 named),
  ({named, E, law}, .eq (square (.var 0)) (dbl (dbl (square (.var 1))))),
  ({E, law}, even (square (.var 0))),
  ({law}, E.imp (even (square (.var 0)))),
  ({law}, .all 0 (E.imp (even (square (.var 0)))))]

theorem subst_dbl (x : ℕ) (r t : Term Num) : Term.subst x r (dbl t) = dbl (Term.subst x r t) := by
  simp only [dbl, plus, Term.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem subst_square (x : ℕ) (r t : Term Num) :
    Term.subst x r (square t) = square (Term.subst x r t) := by
  simp only [square, times, Term.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem vars_dbl (t : Term Num) : (dbl t).vars = t.vars := by simp [dbl, vars_plus]
theorem vars_square (t : Term Num) : (square t).vars = t.vars := by simp [square, vars_times]

theorem free_E : E.free = {0} := by
  ext z
  simp only [E, even, Formula.free, vars_dbl, Term.vars, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff]
  grind

theorem free_law : law.free = ∅ := by
  simp [law, Formula.free, vars_dbl, vars_square, Term.vars]

/-- `t` is even, in the integers. -/
theorem holds_even (a : ℕ → ℤ) (t : Term Num) (ht : 1 ∉ t.vars) :
    (even t).Holds (opStr True False ℤ) a ↔ Even (t.value (opStr True False ℤ) a) := by
  have h : ∀ k : ℤ, t.value (opStr True False ℤ) (Function.update a 1 k) =
      t.value (opStr True False ℤ) a := fun k =>
    Semantics.value_congr _ t fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx ht) _ _
  simp only [even, Formula.Holds, h, dbl, value_plus, Term.value, Function.update_self, Even]

theorem holds_E (a : ℕ → ℤ) : E.Holds (opStr True False ℤ) a ↔ Even (a 0) :=
  holds_even a _ (by simp [Term.vars])

theorem holds_law (a : ℕ → ℤ) : law.Holds (opStr True False ℤ) a := by
  intro k
  simp only [Formula.Holds, dbl, square, value_plus, value_times, Term.value, Function.update_self]
  ring

/-- Line 3. -/
theorem line_three : Derivable (book 2).1 (book 2).2 := by
  change Derivable {named, E, law} (.eq (square (.var 0)) (dbl (dbl (square (.var 1)))))
  have h1 : Derivable {named, E, law}
      (.eq (square (dbl (.var 1))) (dbl (dbl (square (.var 1))))) := by
    have h : Derivable {named, E, law} law := .assumption (by simp)
    have k := Derivable.all_elim (t := .var 1)
      (φ := .eq (square (dbl (.var 1))) (dbl (dbl (square (.var 1))))) trivial h
    simpa only [Formula.subst, subst_dbl, subst_square, Term.subst, ite_true] using k
  -- from `n = 2k` to `2k = n`
  have h2 : Derivable {named, E, law} (.eq (dbl (.var 1)) (.var 0)) := by
    have h : Derivable {named, E, law} (.eq (.var 0) (dbl (.var 1))) :=
      .assumption (by simp [named])
    have k := Derivable.eq_elim (φ := .eq (.var 2) (.var 0)) (x := 2) trivial trivial h
      (by simpa [Formula.subst, Term.subst] using Derivable.eq_refl)
    simpa [Formula.subst, Term.subst] using k
  have k := Derivable.eq_elim (φ := .eq (square (.var 2)) (dbl (dbl (square (.var 1))))) (x := 2)
    trivial trivial h2 (by simpa [Formula.subst, subst_dbl, subst_square, Term.subst] using h1)
  simpa [Formula.subst, subst_dbl, subst_square, Term.subst] using k

/-- Line 4: `2k²` is the example, and the name `k` disappears. -/
theorem line_four : Derivable (book 3).1 (book 3).2 := by
  change Derivable {E, law} (even (square (.var 0)))
  have h : Derivable {named, E, law} (even (square (.var 0))) := by
    have h3 : Derivable {named, E, law}
        (.eq (square (.var 0)) (dbl (dbl (square (.var 1))))) := line_three
    refine .ex_intro (t := dbl (square (.var 1))) trivial ?_
    simpa [Formula.subst, subst_dbl, subst_square, Term.subst] using h3
  refine .ex_elim (x := 1) (φ := named) ?_ ?_ (.assumption (by simp [E, even, named])) h
  · simp [free_E, free_law]
  · simp [even, Formula.free]

/-- Drill `dev.logic.sentences.rules.every-number-is-zero/what-is-still-assumed`. The proof is written
as six lines `Γ ⊢ φ` in the language of `+` and `·`, with one rule of calculation as a known sentence.
Every line is derivable. Among the lines 6, 4, 3 and 5 of the options, "`n` is even" is one of the open
assumptions exactly in the options 1 and 2, that is, in the lines 4 and 3. It is needed there: without it
these two lines cannot be derived. It is free in `n`, so that the step to "every" is not allowed
before line 5, and it is allowed after it. In the integers the formulas say what the words say. -/
theorem what_is_still_assumed :
    (∀ i, Derivable (book i).1 (book i).2) ∧
    (∀ j : Fin 4, E ∈ (book (![5, 3, 2, 4] j)).1 ↔ j = 1 ∨ j = 2) ∧
    (¬ Derivable {law} (book 2).2 ∧ ¬ Derivable {law} (book 3).2) ∧
    (¬ Arbitrary 0 (book 3).1 ∧ Arbitrary 0 (book 4).1) ∧
    (∀ a : ℕ → ℤ, law.Holds (opStr True False ℤ) a ∧
      (E.Holds (opStr True False ℤ) a ↔ Even (a 0)) ∧
      ((book 3).2.Holds (opStr True False ℤ) a ↔ Even (a 0 ^ 2))) ∧
    (∀ n k : ℤ, n = 2 * k → n ^ 2 = 2 * (2 * k ^ 2)) ∧ ∀ n : ℤ, Even n → Even (n ^ 2) := by
  have l5 : Derivable (book 4).1 (book 4).2 := .imp_intro line_four
  have arb : Arbitrary 0 (book 4).1 := by
    simp [Arbitrary, book, free_law]
  have sq : ∀ a : ℕ → ℤ, (book 3).2.Holds (opStr True False ℤ) a ↔ Even (a 0 ^ 2) := fun a => by
    rw [pow_two]
    exact holds_even a (square (.var 0)) (by simp [vars_square, Term.vars])
  have known : ∀ a : ℕ → ℤ, ∀ γ ∈ ({law} : Finset (Formula Num)),
      γ.Holds (opStr True False ℤ) a := fun a γ hγ =>
    Finset.mem_singleton.1 hγ ▸ holds_law a
  have ne1 : E ≠ law := by simp [E, even, law]
  have ne2 : E ≠ named := by simp [E, even, named]
  refine ⟨fun i => ?_, fun j => ?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨?_, arb⟩,
    fun a => ⟨holds_law a, holds_E a, sq a⟩, ?_, ?_⟩
  · fin_cases i
    · exact .assumption (by simp [book])
    · exact .assumption (by simp [book, E, even, named])
    · exact line_three
    · exact line_four
    · exact l5
    · exact .all_intro arb l5
  · fin_cases j <;> simp [book, ne1]
  · have h1 := correct_of_derivable h ℤ (opStr True False ℤ) (fun _ => 1) (known _)
    have h2 : (1 : ℤ) * 1 = (1 * 1 + 1 * 1) + (1 * 1 + 1 * 1) := h1
    norm_num at h2
  · have h1 := (sq _).1 (correct_of_derivable h ℤ (opStr True False ℤ) (fun _ => 1) (known _))
    revert h1
    decide
  · intro h
    exact h E (by simp [book]) (by simp [free_E])
  · rintro n k rfl
    ring
  · exact fun n h => h.pow_of_ne_zero two_ne_zero

/-- The four rules that the options of the next drill name. -/
inductive Rule
  | giveExample
  | contradiction
  | callIt
  | twoCases

/-- One step by one of these rules: the earlier lines that it uses, and the new line. -/
inductive Step {L : Language.{u, v}} : Rule → List (Finset (Formula L) × Formula L) →
    Finset (Formula L) × Formula L → Prop
  | giveExample {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {t : Term L} :
      φ.FreeFor x t → Step .giveExample [(Γ, φ.subst x t)] (Γ, .ex x φ)
  | contradiction {Γ : Finset (Formula L)} {φ : Formula L} :
      Step .contradiction [(insert φ.not Γ, .bot)] (Γ, φ)
  | callIt {Γ : Finset (Formula L)} {φ χ : Formula L} {x : ℕ} :
      Arbitrary x Γ → x ∉ χ.free → Step .callIt [(Γ, .ex x φ), (insert φ Γ, χ)] (Γ, χ)
  | twoCases {Γ : Finset (Formula L)} {φ ψ χ : Formula L} :
      Step .twoCases [(Γ, φ.or ψ), (insert φ Γ, χ), (insert ψ Γ, χ)] (Γ, χ)

/-- The steps are steps of derivations. -/
theorem Step.derivable {L : Language.{u, v}} {r : Rule} {l : List (Finset (Formula L) × Formula L)}
    {c : Finset (Formula L) × Formula L} (h : Step r l c) (hl : ∀ p ∈ l, Derivable p.1 p.2) :
    Derivable c.1 c.2 := by
  cases h with
  | giveExample ht =>
    have k := List.forall_mem_singleton.1 hl
    exact .ex_intro ht k
  | contradiction =>
    have k := List.forall_mem_singleton.1 hl
    exact .contradiction k
  | callIt h1 h2 =>
    obtain ⟨k1, k2⟩ := List.forall_mem_cons.1 hl
    have k2 := List.forall_mem_singleton.1 k2
    exact .ex_elim h1 h2 k1 k2
  | twoCases =>
    obtain ⟨k1, k2⟩ := List.forall_mem_cons.1 hl
    obtain ⟨k2, k3⟩ := List.forall_mem_cons.1 k2
    have k3 := List.forall_mem_singleton.1 k3
    exact .cases k1 k2 k3

theorem subst_eq_bot {L : Language.{u, v}} {x : ℕ} {t : Term L} {φ : Formula L}
    (h : φ.subst x t = .bot) : φ = .bot := by
  cases φ with
  | bot => rfl
  | all y φ | ex y φ => simp only [Formula.subst] at h; split at h <;> cases h
  | _ => cases h

/-- Drill `dev.logic.sentences.rules.every-number-is-zero/which-rule-is-it`. The earlier line is
"from the denial of `∃ x φ` one gets something impossible", the new line is `∃ x φ`. In every language,
for every `φ` that is not itself `⊥`, this is a step by contradiction and by none of the other three
rules, and it is allowed. The last part refutes the belief that a proof of "some" gives an example:
`∃ x (P(x) → ∀ y P(y))` is derivable without assumptions, and for no term `t` is `P(t) → ∀ y P(y)`. -/
theorem which_rule_is_it :
    (∀ (L : Language.{u, v}) (Γ : Finset (Formula L)) (φ : Formula L) (x : ℕ), φ ≠ .bot →
      ∀ r, Step r [(insert (Formula.ex x φ).not Γ, .bot)] (Γ, .ex x φ) ↔ r = .contradiction) ∧
    (∀ (L : Language.{u, v}) (Γ : Finset (Formula L)) (φ : Formula L) (x : ℕ),
      Derivable (insert (Formula.ex x φ).not Γ) .bot → Derivable Γ (.ex x φ)) ∧
    Derivable ∅ (Formula.ex 0 ((P 0).imp (.all 1 (P 1)))) ∧
    ∀ t : Term pqLanguage, ((P 0).imp (.all 1 (P 1))).FreeFor 0 t ∧
      ¬ Derivable ∅ (((P 0).imp (.all 1 (P 1))).subst 0 t) := by
  refine ⟨fun L Γ φ x hφ r => ⟨fun h => ?_, ?_⟩, fun L Γ φ x h => .contradiction h, step_four,
    fun t => ?_⟩
  · generalize hl : [(insert (Formula.ex x φ).not Γ, (Formula.bot : Formula L))] = l at h
    generalize hc : (Γ, Formula.ex x φ) = c at h
    cases h with
    | giveExample ht =>
      simp only [Prod.mk.injEq, Formula.ex.injEq] at hc
      obtain ⟨-, -, rfl⟩ := hc
      simp only [List.cons.injEq, Prod.mk.injEq] at hl
      exact absurd (subst_eq_bot hl.1.2.symm) hφ
    | contradiction => rfl
    | callIt _ _ => simp at hl
    | twoCases => simp at hl
  · rintro rfl
    exact .contradiction
  · have hf : ((P 0).imp (.all 1 (P 1))).FreeFor 0 t := by
      refine ⟨trivial, fun h => ?_⟩
      simp [P, Formula.free, Term.vars] at h
    refine ⟨hf, fun h => ?_⟩
    have h1 := correct_of_derivable h (Fin 2) evenOdd (fun _ => 0) (by simp)
    rw [Semantics.substitution evenOdd _ 0 t hf] at h1
    have ht : t.value evenOdd (fun _ => 0) = 0 := by
      cases t with
      | var y => rfl
      | app f _ => exact f.elim
    rw [ht] at h1
    have h2 : (1 : Fin 2) = 0 := h1 rfl 1
    exact absurd h2 (by decide)

/-! ### Is it still arbitrary? -/

/-- Signs for the numbers `0, 1, 2, …`, and `+`. -/
inductive AddFn : ℕ → Type
  | num : ℕ → AddFn 0
  | add : AddFn 2

/-- The language with these signs and `<`. -/
def Lin : Language where
  Fn := AddFn
  Rel := OrdRel

/-- The integers as a structure for this language. -/
def linInt : Str Lin ℤ where
  fn
    | .num c => fun _ => c
    | .add => fun m => m 0 + m 1
  rel | .lt => {m | m 0 < m 1}

def numT (c : ℕ) : Term Lin := .app (AddFn.num c) Fin.elim0
def addT (s t : Term Lin) : Term Lin := .app AddFn.add ![s, t]

/-- `x < c`, `y = 0` and `x + y = x`. -/
def below (c : ℕ) : Formula Lin := .rel OrdRel.lt ![.var 0, numT c]
def yZero : Formula Lin := .eq (.var 1) (numT 0)
def sumSame : Formula Lin := .eq (addT (.var 0) (.var 1)) (.var 0)

/-- Two facts about numbers: whatever is `< 1` is `< 2`, and `x + 0 = x`. -/
def fact1 : Formula Lin := .all 0 ((below 1).imp (below 2))
def fact2 : Formula Lin := .all 0 (.eq (addT (.var 0) (numT 0)) (.var 0))

/-- `R(x, x)`. -/
def Rxx : Formula rLanguage := .rel (k := 2) ⟨rfl⟩ ![.var 0, .var 0]

theorem subst_num (x : ℕ) (r : Term Lin) (c : ℕ) : Term.subst x r (numT c) = numT c := by
  simp only [numT, Term.subst]
  congr 1
  exact funext fun i => i.elim0

theorem subst_add (x : ℕ) (r s t : Term Lin) :
    Term.subst x r (addT s t) = addT (Term.subst x r s) (Term.subst x r t) := by
  simp only [addT, Term.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem vars_num (c : ℕ) : (numT c).vars = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h.choose.elim0

theorem below_self (c : ℕ) : (below c).subst 0 (.var 0) = below c := by
  simp only [below, Formula.subst]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact subst_num _ _ _

theorem free_below (c : ℕ) : (below c).free = {0} := by
  ext z
  simp [below, Formula.free, Fin.exists_fin_two, vars_num, Term.vars]

theorem holds_below (a : ℕ → ℤ) (c : ℕ) : (below c).Holds linInt a ↔ a 0 < c := Iff.rfl

/-- Drill `dev.logic.sentences.rules.every-number-is-zero/may-one-generalise`. The condition of the
rule, that `x` is not free in an assumption, fails for the options 0 and 2 and holds for 1 and 3. Then:
the four lines on the left can be derived, the first two from the assumption together with a known fact
about numbers without free variables; the condition allows the step for every line; so the two lines on
the right in the options 1 and 3 are derivable. The other two are not: the one in option 0 from no set of
sentences that are true in the integers, together with `x < 1`, and the one in option 2 not from
`R(x, y)`. -/
theorem may_one_generalise :
    (¬ Arbitrary 0 {below 1} ∧ Arbitrary 0 {yZero} ∧ ¬ Arbitrary 0 {Rxy} ∧
      Arbitrary 0 {.all 0 Rxx}) ∧
    (Derivable {below 1, fact1} (below 2) ∧ Derivable {yZero, fact2} sumSame ∧
      Derivable {Rxy} Rxy ∧ Derivable {.all 0 Rxx} Rxx) ∧
    (∀ (L : Language.{u, v}) (Γ : Finset (Formula L)) (φ : Formula L) (x : ℕ),
      Arbitrary x Γ → Derivable Γ φ → Derivable Γ (.all x φ)) ∧
    (Derivable {yZero, fact2} (.all 0 sumSame) ∧ Derivable {.all 0 Rxx} (.all 0 Rxx)) ∧
    (∀ T : Finset (Formula Lin), (∀ γ ∈ T, γ.free = ∅ ∧ ∀ a, γ.Holds linInt a) →
      ¬ Derivable (insert (below 1) T) (.all 0 (below 2))) ∧
    ¬ Derivable {Rxy} (.all 0 Rxy) ∧
    ((fact1.free = ∅ ∧ ∀ a, fact1.Holds linInt a) ∧ fact2.free = ∅ ∧ ∀ a, fact2.Holds linInt a) := by
  have hy : yZero.free = {1} := by simp [yZero, Formula.free, vars_num, Term.vars]
  have f1 : fact1.free = ∅ := by simp [fact1, Formula.free, free_below]
  have f2 : fact2.free = ∅ := by
    ext z
    simp [fact2, Formula.free, addT, Term.vars, Fin.exists_fin_two, vars_num]
  have l1 : Derivable {below 1, fact1} (below 2) := by
    have h : Derivable {below 1, fact1} fact1 := .assumption (by simp)
    have k := Derivable.all_elim (t := .var 0) (φ := (below 1).imp (below 2)) ⟨trivial, trivial⟩ h
    simp only [Formula.subst, below_self] at k
    exact .imp_elim k (.assumption (by simp))
  have l2 : Derivable {yZero, fact2} sumSame := by
    have h : Derivable {yZero, fact2} fact2 := .assumption (by simp)
    have k := Derivable.all_elim (t := .var 0) (φ := .eq (addT (.var 0) (numT 0)) (.var 0))
      trivial h
    simp only [Formula.subst, subst_add, subst_num, Term.subst, ite_true] at k
    have e : Derivable {yZero, fact2} (.eq (.var 1) (numT 0)) := .assumption (by simp [yZero])
    have e' : Derivable {yZero, fact2} (.eq (numT 0) (.var 1)) := by
      have h := Derivable.eq_elim (φ := .eq (.var 2) (.var 1)) (x := 2) trivial trivial e
        (by simpa [Formula.subst, Term.subst] using Derivable.eq_refl)
      simpa [Formula.subst, Term.subst] using h
    have h := Derivable.eq_elim (φ := .eq (addT (.var 0) (.var 2)) (.var 0)) (x := 2) trivial
      trivial e' (by simpa [Formula.subst, subst_add, Term.subst] using k)
    simpa [Formula.subst, subst_add, Term.subst, sumSame] using h
  have l4 : Derivable {.all 0 Rxx} Rxx := by
    have h : Derivable {.all 0 Rxx} (.all 0 Rxx) := .assumption (by simp)
    have k := Derivable.all_elim (t := .var 0) (φ := Rxx) trivial h
    have e : Rxx.subst 0 (.var 0) = Rxx := by
      simp only [Rxx, Formula.subst]
      congr 1
      funext i
      fin_cases i <;> rfl
    rwa [e] at k
  have a4 : Arbitrary 0 {Formula.all 0 Rxx} := by simp [Arbitrary, Formula.free]
  refine ⟨⟨fun h => h _ (Finset.mem_singleton_self _) (by simp [free_below]),
    by simp [Arbitrary, hy], fun h => h _ (Finset.mem_singleton_self _) ⟨0, rfl⟩, a4⟩,
    ⟨l1, l2, .assumption (by simp), l4⟩, fun L Γ φ x => .all_intro,
    ⟨.all_intro (by simp [hy, f2]) l2, .all_intro a4 l4⟩, fun T hT h => ?_, fun h => ?_,
    ⟨f1, fun a m => ?_⟩, f2, fun a m => ?_⟩
  · have h1 := correct_of_derivable h ℤ linInt (fun _ => 0) fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact (holds_below _ _).2 (by norm_num)
      · exact (hT γ hγ).2 _
    have h2 := (holds_below _ _).1 (h1 2)
    simp at h2
  · have h1 := correct_of_derivable h ℕ greater (fun z => if z = 0 then 1 else 0) fun γ hγ => by
      rw [Finset.mem_singleton.1 hγ]
      exact Nat.zero_lt_one
    have h2 : (0 : ℕ) < 0 := h1 0
    exact absurd h2 (lt_irrefl _)
  · intro h
    have h1 : m < ((1 : ℕ) : ℤ) := by simpa using (holds_below _ _).1 h
    refine (holds_below _ _).2 ?_
    simp only [Function.update_self]
    push_cast at h1 ⊢
    omega
  · change m + ((0 : ℕ) : ℤ) = m
    simp

/-- Drill `dev.logic.sentences.rules.every-number-is-zero/where-is-the-fault`. Line 1 is derivable even
without assumptions, and there is an even integer. Line 2: from "there is one" one may go on under the
assumption "`x` is even", as long as `x` is free neither in the other assumptions nor in what is kept.
Line 3 is derivable under this assumption. Line 4 is not allowed: `x` is free in the assumption, the line
is not derivable by any other way, and the claim is false in the integers and so not derivable. -/
theorem where_is_the_fault :
    (Derivable ∅ (.ex 0 E) ∧ ∃ n : ℤ, Even n) ∧
    (∀ (Γ : Finset (Formula Num)) (χ : Formula Num), Arbitrary 0 Γ → 0 ∉ χ.free →
      Derivable Γ (.ex 0 E) → Derivable (insert E Γ) χ → Derivable Γ χ) ∧
    Derivable {E} E ∧
    (¬ Arbitrary 0 {E} ∧ ¬ Derivable {E} (.all 0 E) ∧ ¬ Derivable ∅ (.all 0 E) ∧
      ¬ ∀ n : ℤ, Even n) ∧
    ∀ a : ℕ → ℤ, E.Holds (opStr True False ℤ) a ↔ Even (a 0) := by
  have no : ¬ ∀ n : ℤ, Even n := fun h => absurd (h 1) (by decide)
  have claim : ∀ a, ¬ (Formula.all 0 E).Holds (opStr True False ℤ) a := fun a h =>
    no fun n => by simpa using (holds_E _).1 (h n)
  refine ⟨⟨?_, 0, Even.zero⟩, fun Γ χ h1 h2 h3 h4 => .ex_elim h1 h2 h3 h4, .assumption (by simp),
    ⟨fun h => h E (Finset.mem_singleton_self _) (by simp [free_E]), fun h => ?_, fun h => ?_, no⟩,
    holds_E⟩
  · -- the example is `z + z`
    refine .ex_intro (t := dbl (.var 2)) (fun _ => ⟨by simp [vars_dbl, Term.vars], trivial⟩) ?_
    have h : Derivable ∅ (Formula.ex 1 (.eq (dbl (.var 2)) (dbl (.var 1)))) :=
      .ex_intro (t := .var 2) trivial
        (by simpa [Formula.subst, subst_dbl, Term.subst] using Derivable.eq_refl)
    simpa [E, even, Formula.subst, subst_dbl, Term.subst] using h
  · refine claim _ (correct_of_derivable h ℤ (opStr True False ℤ) (fun _ => 0) fun γ hγ => ?_)
    rw [Finset.mem_singleton.1 hγ, holds_E]
    exact Even.zero
  · exact claim _ (correct_of_derivable h ℤ (opStr True False ℤ) (fun _ => 0) (by simp))

/-! ### A derivation or a world -/

/-- The four sentences of the next drill, in its order. -/
def shared : Fin 4 → Formula pqLanguage := ![
  (Formula.ex 0 ((P 0).imp (Q 0))).imp ((Formula.ex 0 (P 0)).imp (.ex 0 (Q 0))),
  (Formula.ex 0 ((P 0).and (Q 0))).imp ((Formula.ex 0 (P 0)).and (.ex 0 (Q 0))),
  ((Formula.all 0 (P 0)).imp (.all 0 (Q 0))).imp (.all 0 ((P 0).imp (Q 0))),
  (Formula.all 0 ((P 0).and (Q 0))).imp ((Formula.all 0 (P 0)).and (.all 0 (Q 0)))]

/-- The elements `0` and `1`, with `P` true only for `0` and `Q` for none. -/
def onlyP : Str pqLanguage (Fin 2) where
  fn f := f.elim
  rel R := match R with
    | .P => {v | v 0 = 0}
    | .Q => ∅

theorem pq_self : (P 0).subst 0 (.var 0) = P 0 ∧ (Q 0).subst 0 (.var 0) = Q 0 := by
  constructor <;> simp only [P, Q, Formula.subst] <;> congr 1 <;> funext i <;>
    rw [Subsingleton.elim i 0] <;> rfl

/-- Drill `dev.logic.sentences.rules.every-number-is-zero/which-can-be-derived`. Without assumptions
exactly the options 1 and 3 are derivable. All four are sentences, and the options 0 and 2 are false in
the structure `onlyP` with the elements `0` and `1`, where `P` is true only for `0` and `Q` for none.
The last two parts are the reasons of the explanation. In option 0 the element `1` has `P → Q`, because
it does not have `P`; some element has `P`, and none has `Q`. In option 2 not all have `P`, so that
`∀ x P(x) → ∀ x Q(x)` is true, and `0` does not have `P → Q`. -/
theorem which_can_be_derived :
    (∀ i, Derivable ∅ (shared i) ↔ i = 1 ∨ i = 3) ∧
    (∀ i, (shared i).free = ∅) ∧
    (∀ a : ℕ → Fin 2, ¬ (shared 0).Holds onlyP a ∧ ¬ (shared 2).Holds onlyP a) ∧
    (∀ a : ℕ → Fin 2, ((P 0).Holds onlyP a ↔ a 0 = 0) ∧ ¬ (Q 0).Holds onlyP a) ∧
    (∀ a : ℕ → Fin 2, (a 0 = 1 → ¬ (P 0).Holds onlyP a ∧ ((P 0).imp (Q 0)).Holds onlyP a) ∧
      (Formula.ex 0 (P 0)).Holds onlyP a ∧ ¬ (Formula.ex 0 (Q 0)).Holds onlyP a) ∧
    ∀ a : ℕ → Fin 2, ¬ (Formula.all 0 (P 0)).Holds onlyP a ∧
      ((Formula.all 0 (P 0)).imp (.all 0 (Q 0))).Holds onlyP a ∧
      (a 0 = 0 → ¬ ((P 0).imp (Q 0)).Holds onlyP a) := by
  have d1 : Derivable ∅ (shared 1) := by
    refine .imp_intro (.ex_elim (x := 0) (φ := (P 0).and (Q 0)) (by simp [Formula.free])
      (by simp [Formula.free]) (.assumption (by simp)) ?_)
    have h : Derivable (insert ((P 0).and (Q 0)) (insert (.ex 0 ((P 0).and (Q 0))) ∅))
        ((P 0).and (Q 0)) := .assumption (by simp)
    exact .and_intro
      (.ex_intro (t := .var 0) trivial (by rw [pq_self.1]; exact .and_left h))
      (.ex_intro (t := .var 0) trivial (by rw [pq_self.2]; exact .and_right h))
  have d3 : Derivable ∅ (shared 3) := by
    refine .imp_intro ?_
    have h : Derivable (insert (.all 0 ((P 0).and (Q 0))) ∅) (.all 0 ((P 0).and (Q 0))) :=
      .assumption (by simp)
    have k := Derivable.all_elim (t := .var 0) (φ := (P 0).and (Q 0)) ⟨trivial, trivial⟩ h
    simp only [Formula.subst, pq_self.1, pq_self.2] at k
    exact .and_intro (.all_intro (by simp [Formula.free]) (.and_left k))
      (.all_intro (by simp [Formula.free]) (.and_right k))
  have hP : ∀ a : ℕ → Fin 2, (P 0).Holds onlyP a ↔ a 0 = 0 := fun _ => Iff.rfl
  have hQ : ∀ a : ℕ → Fin 2, ¬ (Q 0).Holds onlyP a := fun _ h => h
  have one : ∀ a : ℕ → Fin 2, a 0 = 1 → ¬ (P 0).Holds onlyP a := fun a h k =>
    absurd (h.symm.trans ((hP a).1 k)) (by decide)
  have some : ∀ a : ℕ → Fin 2, (Formula.ex 0 (P 0)).Holds onlyP a := fun a =>
    ⟨0, (hP _).2 (Function.update_self _ _ _)⟩
  have none : ∀ a : ℕ → Fin 2, ¬ (Formula.ex 0 (Q 0)).Holds onlyP a := fun a ⟨_, h⟩ => hQ _ h
  have notAll : ∀ a : ℕ → Fin 2, ¬ (Formula.all 0 (P 0)).Holds onlyP a := fun a h =>
    one _ (Function.update_self _ _ _) (h 1)
  have no : ∀ a : ℕ → Fin 2, ¬ (shared 0).Holds onlyP a ∧ ¬ (shared 2).Holds onlyP a := fun a =>
    ⟨fun h => none a (h ⟨1, fun k => absurd k (one _ (Function.update_self _ _ _))⟩ (some a)),
      fun h => hQ _ (h (fun k => absurd k (notAll a)) 0 ((hP _).2 (Function.update_self _ _ _)))⟩
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, fun i => ?_, no, fun a => ⟨hP a, hQ a⟩,
    fun a => ⟨fun h => ⟨one a h, fun k => absurd k (one a h)⟩, some a, none a⟩,
    fun a => ⟨notAll a, fun k => absurd k (notAll a), fun h k => hQ a (k ((hP a).2 h))⟩⟩
  · have h1 := correct_of_derivable h (Fin 2) onlyP (fun _ => 0) (by simp)
    fin_cases i
    · exact absurd h1 (no _).1
    · exact Or.inl rfl
    · exact absurd h1 (no _).2
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact d1
    · exact d3
  · fin_cases i <;> simp [shared, P, Q, Formula.free, Term.vars]

/-- "Not every element is twice something": `¬ ∀ x ∃ y, y + y = x`. -/
def notAllDoubled : Formula (Op False False) :=
  .not (.all 0 (.ex 1 (.eq (plus (.var 1) (.var 1)) (.var 0))))

theorem holds_notAllDoubled (R : Type) [Ring R] (a : ℕ → R) :
    notAllDoubled.Holds (opStr False False R) a ↔ ¬ ∀ x : R, ∃ y, y + y = x := by
  simp [notAllDoubled, Formula.not, Formula.Holds, value_plus, Term.value]

/-- Drill `dev.logic.sentences.rules.every-number-is-zero/what-a-world-shows`. The first part is for
every language and any two structures, so also for the integers and the clock with five hours, whatever
signs one takes: if `φ` is true in one and false in the other, neither `φ` nor `¬ φ` is derivable without
assumptions, so that option 2 is false. Option 3 does not follow: with `+`, the sentence "not every
element is twice something" is true in the integers, false in the clock with five hours, and true in the
clock with two hours, which is a finite structure. The last part is the reason: what is derivable
without assumptions is true in every structure. -/
theorem what_a_world_shows :
    (∀ (L : Language.{u, v}) (M : Type w) (N : Type w') [Nonempty M] [Nonempty N] (S : Str L M)
      (T : Str L N) (φ : Formula L), φ.free = ∅ → (∀ a, φ.Holds S a) → (∀ b, ¬ φ.Holds T b) →
        ¬ Derivable ∅ φ ∧ ¬ Derivable ∅ φ.not ∧ ¬ (Derivable ∅ φ ∨ Derivable ∅ φ.not)) ∧
    (notAllDoubled.free = ∅ ∧
      (∀ a, notAllDoubled.Holds (opStr False False ℤ) a) ∧
      (∀ a, ¬ notAllDoubled.Holds (opStr False False (ZMod 5)) a) ∧
      (∀ a, notAllDoubled.Holds (opStr False False (ZMod 2)) a) ∧ Finite (ZMod 2)) ∧
    ∀ (L : Language.{u, v}) (φ : Formula L), φ.free = ∅ → Derivable ∅ φ →
      ∀ (M : Type w) [Nonempty M] (S : Str L M) (a : ℕ → M), φ.Holds S a := by
  refine ⟨fun L M N _ _ S T φ _ hS hT => ?_, ⟨?_, fun a => ?_, fun a => ?_, fun a => ?_,
    inferInstance⟩, fun L => (soundness L).2.1⟩
  · have h1 : ¬ Derivable ∅ φ := fun h =>
      hT (fun _ => Classical.arbitrary N) (correct_of_derivable h N T _ (by simp))
    have h2 : ¬ Derivable ∅ φ.not := fun h =>
      correct_of_derivable h M S (fun _ => Classical.arbitrary M) (by simp) (hS _)
    exact ⟨h1, h2, fun h => h.elim h1 h2⟩
  · ext z
    simp only [notAllDoubled, Formula.not, Formula.free, vars_plus, Term.vars, Set.mem_sdiff,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    grind
  · rw [holds_notAllDoubled]
    intro h
    obtain ⟨y, hy⟩ := h 1
    omega
  · rw [holds_notAllDoubled, Classical.not_not]
    decide
  · rw [holds_notAllDoubled]
    decide

end Arche.Drills.Items.EveryNumberIsZero
