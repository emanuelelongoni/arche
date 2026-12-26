import Arche.Lessons.MachinesAndEquations.Rewriting
import Arche.Lessons.Next.N8Truth.Lists
import Mathlib.Computability.Primrec.List

/-!
# No machine finds out what follows

Certificate for `logic.self.church.proof`.

The language has one constant, `m` function symbols with one place and one relation symbol with two
places. The formulas are those of `First.W1Sentences.Syntax`. To speak of algorithms they are written as
words over `ℕ × ℕ` in postfix order (`word`), and the words that come from a formula can be
recognised by a primitive recursive test. This gives the numbering of formulas (`Primcodable (Fm m)`)
in which all constructions on formulas are computable: what is computed along the construction
of a formula by a primitive recursive rule is primitive recursive (`primrec_fold`).
-/

namespace Arche.Lessons.Next.N8Self.Church

open Arche.Lessons.First.W1Sentences Syntax
open Arche.Lessons.Next.N8Truth.Lists
open Primrec

/-! ### The language -/

/-- One constant and `m` function symbols with one place. -/
inductive Fn (m : ℕ) : ℕ → Type
  | c : Fn m 0
  | f : Fin m → Fn m 1

/-- One relation symbol with two places. -/
inductive Rel : ℕ → Type
  | E : Rel 2

abbrev lang (m : ℕ) : Syntax.Language.{0, 0} := ⟨Fn m, Rel⟩
abbrev Tm (m : ℕ) := Term (lang m)
abbrev Fm (m : ℕ) := Formula (lang m)

variable {m : ℕ}

def cst : Tm m := .app (L := lang m) (k := 0) Fn.c Fin.elim0
def app (i : Fin m) (t : Tm m) : Tm m := .app (L := lang m) (k := 1) (Fn.f i) fun _ => t
def E (s t : Tm m) : Fm m := .rel (L := lang m) (k := 2) Rel.E ![s, t]

theorem term_ind {P : Tm m → Prop} (var : ∀ n, P (.var n)) (c : P cst)
    (f : ∀ i t, P t → P (app i t)) : ∀ t, P t
  | .var n => var n
  | .app (k := _) .c t => by
      have : t = Fin.elim0 := Subsingleton.elim _ _
      subst this; exact c
  | .app (k := _) (.f i) t => by
      have : t = fun _ => t 0 := funext fun j => by rw [Subsingleton.elim j 0]
      rw [this]; exact f i _ (term_ind var c f (t 0))

theorem formula_ind {P : Fm m → Prop} (bot : P .bot) (eq : ∀ s t, P (.eq s t))
    (rel : ∀ s t, P (E s t)) (and : ∀ φ ψ, P φ → P ψ → P (.and φ ψ))
    (or : ∀ φ ψ, P φ → P ψ → P (.or φ ψ)) (imp : ∀ φ ψ, P φ → P ψ → P (.imp φ ψ))
    (all : ∀ x φ, P φ → P (.all x φ)) (ex : ∀ x φ, P φ → P (.ex x φ)) (φ : Fm m) : P φ := by
  induction φ with
  | bot => exact bot
  | eq s t => exact eq s t
  | rel R t =>
    cases R
    have : t = ![t 0, t 1] := by funext j; fin_cases j <;> rfl
    rw [this]; exact rel _ _
  | and φ ψ h k => exact and φ ψ h k
  | or φ ψ h k => exact or φ ψ h k
  | imp φ ψ h k => exact imp φ ψ h k
  | all x φ h => exact all x φ h
  | ex x φ h => exact ex x φ h

/-! ### Computing along the construction -/

/-- A letter `(k, n)`: `k` is the kind of symbol, `n` the number of the variable or function symbol. -/
abbrev Tok := ℕ × ℕ

section fold
variable {σ : Type}

/-- The value of a term, if `op` gives the value from the values of the parts, the last part first. -/
def foldT (op : Tok → List σ → σ) : Tm m → σ
  | .var n => op (0, n) []
  | .app (k := _) .c _ => op (1, 0) []
  | .app (k := _) (.f i) t => op (2, i) [foldT op (t 0)]

def fold (op : Tok → List σ → σ) : Fm m → σ
  | .bot => op (5, 0) []
  | .eq s t => op (4, 0) [foldT op t, foldT op s]
  | .rel (k := _) .E t => op (3, 0) [foldT op (t 1), foldT op (t 0)]
  | .and φ ψ => op (6, 0) [fold op ψ, fold op φ]
  | .or φ ψ => op (7, 0) [fold op ψ, fold op φ]
  | .imp φ ψ => op (8, 0) [fold op ψ, fold op φ]
  | .all x φ => op (9, x) [fold op φ]
  | .ex x φ => op (10, x) [fold op φ]

/-- The kinds of the parts for each kind of symbol; `true` stands for a term, `false` for a formula. -/
def parts : List (List Bool) :=
  [[], [], [true], [true, true], [true, true], [], [false, false], [false, false], [false, false],
    [false], [false]]

/-- Read one letter: take the values of its parts from the stack and put its value there. -/
def step (op : Tok → List σ → σ) (s : List σ) (t : Tok) : List σ :=
  op t (s.take (parts.getD t.1 []).length) :: s.drop (parts.getD t.1 []).length

def run (op : Tok → List σ → σ) (w : List Tok) (s : List σ) : List σ := w.foldl (step op) s

theorem run_append (op : Tok → List σ → σ) (v w : List Tok) (s : List σ) :
    run op (v ++ w) s = run op w (run op v s) := List.foldl_append ..

/-- The postfix word: first the words of the parts, then the symbol. -/
def wordOp (t : Tok) (l : List (List Tok)) : List Tok := l.reverse.flatten ++ [t]
def wordT : Tm m → List Tok := foldT wordOp
def word : Fm m → List Tok := fold wordOp

theorem run_wordT (op : Tok → List σ → σ) (t : Tm m) : ∀ s, run op (wordT t) s = foldT op t :: s := by
  induction t using term_ind with
  | var n => intro s; simp [wordT, foldT, wordOp, run, step, parts]
  | c => intro s; simp [wordT, cst, foldT, wordOp, run, step, parts]
  | f i t h =>
    intro s
    have : wordT (app i t) = wordT t ++ [(2, i.val)] := by simp [wordT, app, foldT, wordOp]
    rw [this, run_append, h]
    simp [run, step, parts, app, foldT]

theorem run_word (op : Tok → List σ → σ) (φ : Fm m) : ∀ s, run op (word φ) s = fold op φ :: s := by
  have two : ∀ (u v : List Tok) (x y : σ) (k n : ℕ) (s : List σ),
      (∀ s, run op u s = x :: s) → (∀ s, run op v s = y :: s) → (parts.getD k []).length = 2 →
      run op (u ++ (v ++ [(k, n)])) s = op (k, n) [y, x] :: s := by
    intro u v x y k n s hu hv hk
    rw [run_append, run_append, hu, hv]
    change op (k, n) (List.take (parts.getD k []).length _) :: List.drop (parts.getD k []).length _ = _
    rw [hk]; rfl
  have one : ∀ (u : List Tok) (x : σ) (k n : ℕ) (s : List σ),
      (∀ s, run op u s = x :: s) → (parts.getD k []).length = 1 →
      run op (u ++ [(k, n)]) s = op (k, n) [x] :: s := by
    intro u x k n s hu hk
    rw [run_append, hu]
    change op (k, n) (List.take (parts.getD k []).length _) :: List.drop (parts.getD k []).length _ = _
    rw [hk]; rfl
  induction φ using formula_ind with
  | bot => intro s; simp [word, fold, wordOp, run, step, parts]
  | eq a b =>
    intro s
    simpa [word, fold, wordOp, wordT] using
      two _ _ _ _ 4 0 s (run_wordT op a) (run_wordT op b) rfl
  | rel a b =>
    intro s
    simpa [word, fold, wordOp, wordT, E] using
      two _ _ _ _ 3 0 s (run_wordT op a) (run_wordT op b) rfl
  | and a b h k => intro s; simpa [word, fold, wordOp] using two _ _ _ _ 6 0 s h k rfl
  | or a b h k => intro s; simpa [word, fold, wordOp] using two _ _ _ _ 7 0 s h k rfl
  | imp a b h k => intro s; simpa [word, fold, wordOp] using two _ _ _ _ 8 0 s h k rfl
  | all x a h => intro s; simpa [word, fold, wordOp] using one _ _ 9 x s h rfl
  | ex x a h => intro s; simpa [word, fold, wordOp] using one _ _ 10 x s h rfl

end fold

/-! ### The numbering -/

/-- The number that belongs to a letter is allowed: any for a variable or a quantifier, less than `m`
for a function symbol, and `0` for the other symbols. -/
def Allowed (m : ℕ) (t : Tok) : Prop :=
  t.1 = 0 ∨ t.1 = 9 ∨ t.1 = 10 ∨ (t.1 = 2 ∧ t.2 < m) ∨ (t.1 < 11 ∧ t.1 ≠ 2 ∧ t.2 = 0)

instance : DecidablePred (Allowed m) := fun _ => by unfold Allowed; infer_instance

/-- The kind of what a word describes, or `none` if it describes nothing. -/
def kindOp (m : ℕ) (t : Tok) (l : List (Option Bool)) : Option Bool :=
  if Allowed m t ∧ l = (parts.getD t.1 []).map some then some (decide (t.1 < 3)) else none

/-- A term or a formula. -/
def value : Tm m ⊕ Fm m → List Tok := Sum.elim wordT word
def kind : Tm m ⊕ Fm m → Option Bool := Sum.elim (fun _ => some true) fun _ => some false

theorem kind_true {v : Tm m ⊕ Fm m} (h : kind v = some true) : ∃ t, v = .inl t := by
  rcases v with t | φ
  · exact ⟨t, rfl⟩
  · simp [kind] at h
theorem kind_false {v : Tm m ⊕ Fm m} (h : kind v = some false) : ∃ t, v = .inr t := by
  rcases v with t | φ
  · simp [kind] at h
  · exact ⟨φ, rfl⟩

/-- One letter with fitting parts gives a term or a formula. -/
theorem build (t : Tok) (ht : Allowed m t) (vs : List (Tm m ⊕ Fm m))
    (h : vs.map kind = (parts.getD t.1 []).map some) :
    ∃ v : Tm m ⊕ Fm m, kind v = some (decide (t.1 < 3)) ∧
      value v = (vs.reverse.map value).flatten ++ [t] := by
  obtain ⟨k, n⟩ := t
  have hk : k < 11 := by unfold Allowed at ht; simp only at ht; omega
  have two : ∀ {b}, vs.map kind = [some b, some b] → ∃ x y, vs = [x, y] ∧
      kind x = some b ∧ kind y = some b := by
    intro b h
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (by simpa using congrArg List.length h)
    exact ⟨x, y, rfl, by simpa using h⟩
  have one : ∀ {b}, vs.map kind = [some b] → ∃ x, vs = [x] ∧ kind x = some b := by
    intro b h
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length h)
    exact ⟨x, rfl, by simpa using h⟩
  interval_cases k <;> simp only [parts, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
    List.map_nil] at h <;> simp only [Allowed] at ht
  · obtain rfl := List.map_eq_nil_iff.mp h
    exact ⟨.inl (.var n), rfl, rfl⟩
  · obtain rfl := List.map_eq_nil_iff.mp h
    obtain rfl : n = 0 := by omega
    exact ⟨.inl cst, rfl, rfl⟩
  · obtain ⟨x, rfl, hx⟩ := one h
    obtain ⟨t, rfl⟩ := kind_true hx
    exact ⟨.inl (app ⟨n, by omega⟩ t), rfl, by simp [value, wordT, app, foldT, wordOp]⟩
  · obtain ⟨x, y, rfl, hx, hy⟩ := two h
    obtain ⟨t, rfl⟩ := kind_true hx
    obtain ⟨s, rfl⟩ := kind_true hy
    obtain rfl : n = 0 := by omega
    exact ⟨.inr (E s t), rfl, by simp [value, wordT, E, word, fold, wordOp]⟩
  · obtain ⟨x, y, rfl, hx, hy⟩ := two h
    obtain ⟨t, rfl⟩ := kind_true hx
    obtain ⟨s, rfl⟩ := kind_true hy
    obtain rfl : n = 0 := by omega
    exact ⟨.inr (.eq s t), rfl, by simp [value, wordT, word, fold, wordOp]⟩
  · obtain rfl := List.map_eq_nil_iff.mp h
    obtain rfl : n = 0 := by omega
    exact ⟨.inr .bot, rfl, rfl⟩
  · obtain ⟨x, y, rfl, hx, hy⟩ := two h
    obtain ⟨t, rfl⟩ := kind_false hx
    obtain ⟨s, rfl⟩ := kind_false hy
    obtain rfl : n = 0 := by omega
    exact ⟨.inr (.and s t), rfl, by simp [value, word, fold, wordOp]⟩
  · obtain ⟨x, y, rfl, hx, hy⟩ := two h
    obtain ⟨t, rfl⟩ := kind_false hx
    obtain ⟨s, rfl⟩ := kind_false hy
    obtain rfl : n = 0 := by omega
    exact ⟨.inr (.or s t), rfl, by simp [value, word, fold, wordOp]⟩
  · obtain ⟨x, y, rfl, hx, hy⟩ := two h
    obtain ⟨t, rfl⟩ := kind_false hx
    obtain ⟨s, rfl⟩ := kind_false hy
    obtain rfl : n = 0 := by omega
    exact ⟨.inr (.imp s t), rfl, by simp [value, word, fold, wordOp]⟩
  · obtain ⟨x, rfl, hx⟩ := one h
    obtain ⟨t, rfl⟩ := kind_false hx
    exact ⟨.inr (.all n t), rfl, by simp [value, word, fold, wordOp]⟩
  · obtain ⟨x, rfl, hx⟩ := one h
    obtain ⟨t, rfl⟩ := kind_false hx
    exact ⟨.inr (.ex n t), rfl, by simp [value, word, fold, wordOp]⟩

/-- A word on which the test does not fail is composed of words of terms and formulas. -/
theorem parse (w : List Tok) : ∀ ks : List Bool, run (kindOp m) w [] = ks.map some →
    ∃ vs : List (Tm m ⊕ Fm m), vs.map kind = ks.map some ∧ w = (vs.reverse.map value).flatten := by
  induction w using List.reverseRecOn with
  | nil =>
    intro ks h
    have : ks = [] := List.map_eq_nil_iff.mp h.symm
    exact ⟨[], by simp [this], rfl⟩
  | append_singleton w t ih =>
    intro ks h
    rw [run_append] at h
    set s := run (kindOp m) w [] with hs
    set n := (parts.getD t.1 []).length with hn
    change kindOp m t (s.take n) :: s.drop n = _ at h
    cases ks with
    | nil => simp at h
    | cons b ks =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      unfold kindOp at h1
      split_ifs at h1 with hc
      obtain ⟨vs, hv, rfl⟩ := ih (parts.getD t.1 [] ++ ks) (by
        rw [List.map_append, ← hc.2, ← h2, List.take_append_drop])
      rw [List.map_append] at hv
      obtain ⟨v1, v2, rfl, e1, e2⟩ := List.map_eq_append_iff.mp hv
      obtain ⟨v, k1, k2⟩ := build t hc.1 v1 e1
      exact ⟨v :: v2, by simp [k1, e2, ← h1], by simp [k2]⟩

theorem allowed_app (i : Fin m) : Allowed m (2, i.val) := by simp [Allowed]

theorem kindT (t : Tm m) : foldT (kindOp m) t = some true := by
  induction t using term_ind with
  | var n => simp [foldT, kindOp, Allowed, parts]
  | c => simp [foldT, cst, kindOp, Allowed, parts]
  | f i t h => simp [foldT, app, kindOp, allowed_app, parts, h]

theorem kindF (φ : Fm m) : fold (kindOp m) φ = some false := by
  induction φ using formula_ind <;> simp_all [fold, E, kindT, kindOp, Allowed, parts]

/-- The words of formulas, and the words of terms. -/
def IsWord (m : ℕ) (b : Bool) (w : List Tok) : Prop := run (kindOp m) w [] = [some b]

instance (b : Bool) : DecidablePred (IsWord m b) := fun _ => by unfold IsWord; infer_instance

theorem word_injective : Function.Injective (word (m := m)) := by
  -- the word is read again by the rule that builds the formula
  let op : Tok → List (Tm m ⊕ Fm m) → Tm m ⊕ Fm m := fun t l => match t, l with
    | (0, n), _ => .inl (.var n)
    | (2, i), [.inl t] => if h : i < m then .inl (app ⟨i, h⟩ t) else .inl cst
    | (3, _), [.inl t, .inl s] => .inr (E s t)
    | (4, _), [.inl t, .inl s] => .inr (.eq s t)
    | (5, _), _ => .inr .bot
    | (6, _), [.inr t, .inr s] => .inr (.and s t)
    | (7, _), [.inr t, .inr s] => .inr (.or s t)
    | (8, _), [.inr t, .inr s] => .inr (.imp s t)
    | (9, x), [.inr t] => .inr (.all x t)
    | (10, x), [.inr t] => .inr (.ex x t)
    | _, _ => .inl cst
  have hT : ∀ t : Tm m, foldT op t = .inl t := fun t => by
    induction t using term_ind with
    | var n => rfl
    | c => rfl
    | f i t h =>
      change op (2, i.val) [foldT op t] = _
      rw [h]; simp [op]
  have hF : ∀ φ : Fm m, fold op φ = .inr φ := fun φ => by
    induction φ using formula_ind <;> simp_all [fold, E, op]
  intro φ ψ h
  have h1 := run_word op φ []
  rw [h, run_word, hF, hF] at h1
  simpa using h1.symm

theorem wordT_injective : Function.Injective (wordT (m := m)) := by
  intro s t h
  have := word_injective (m := m) (a₁ := .eq s s) (a₂ := .eq t t) (by
    simp only [word, fold, wordT] at h ⊢; rw [h])
  injection this

noncomputable def equivF : Fm m ≃ {w // IsWord m false w} :=
  Equiv.ofBijective (fun φ => ⟨word φ, by rw [IsWord, run_word, kindF]⟩)
    ⟨fun _ _ h => word_injective (congrArg Subtype.val h), fun ⟨w, hw⟩ => by
      obtain ⟨vs, hv, rfl⟩ := parse w [false] hw
      obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := List.length_eq_one_iff.mp (by simpa using congrArg List.length hv)
      obtain ⟨φ, rfl⟩ := kind_false (by simpa using hv)
      exact ⟨φ, Subtype.ext (by simp [value])⟩⟩

noncomputable def equivT : Tm m ≃ {w // IsWord m true w} :=
  Equiv.ofBijective (fun t => ⟨wordT t, by rw [IsWord, run_wordT, kindT]⟩)
    ⟨fun _ _ h => wordT_injective (congrArg Subtype.val h), fun ⟨w, hw⟩ => by
      obtain ⟨vs, hv, rfl⟩ := parse w [true] hw
      obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := List.length_eq_one_iff.mp (by simpa using congrArg List.length hv)
      obtain ⟨φ, rfl⟩ := kind_true (by simpa using hv)
      exact ⟨φ, Subtype.ext (by simp [value])⟩⟩

theorem primrec_run {α σ : Type} [Primcodable α] [Primcodable σ] {op : α → Tok → List σ → σ}
    (h : Primrec fun p : α × Tok × List σ => op p.1 p.2.1 p.2.2) {f : α → List Tok} (hf : Primrec f) :
    Primrec fun a => run (op a) (f a) [] := by
  have hs : Primrec fun q : α × (List σ × Tok) => q.2.1 := Primrec.fst.comp Primrec.snd
  have ht : Primrec fun q : α × (List σ × Tok) => q.2.2 := Primrec.snd.comp Primrec.snd
  have hn : Primrec fun q : α × (List σ × Tok) => (parts.getD q.2.2.1 []).length :=
    list_length.comp ((list_getD []).comp (Primrec.const parts) (Primrec.fst.comp ht))
  have hstep : Primrec₂ fun (a : α) (q : List σ × Tok) => step (op a) q.1 q.2 :=
    list_cons.comp (h.comp (Primrec.fst.pair (ht.pair (list_take.comp hn hs))))
      (list_drop.comp hn hs)
  exact list_foldl hf (Primrec.const []) hstep

theorem primrec_kindOp : Primrec fun p : Unit × Tok × List (Option Bool) => kindOp m p.2.1 p.2.2 := by
  have h1 : Primrec fun p : Unit × Tok × List (Option Bool) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have h2 : Primrec fun p : Unit × Tok × List (Option Bool) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have e : ∀ n, PrimrecPred fun p : Unit × Tok × List (Option Bool) => p.2.1.1 = n :=
    fun n => Primrec.eq.comp h1 (Primrec.const n)
  have hA : PrimrecPred fun p : Unit × Tok × List (Option Bool) => Allowed m p.2.1 :=
    (e 0).or ((e 9).or ((e 10).or (((e 2).and (nat_lt.comp h2 (Primrec.const m))).or
      ((nat_lt.comp h1 (Primrec.const 11)).and
        ((e 2).not.and (Primrec.eq.comp h2 (Primrec.const 0)))))))
  exact Primrec.ite (hA.and (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
      (list_map ((list_getD []).comp (Primrec.const parts) h1) (option_some.comp Primrec.snd).to₂)))
    (option_some.comp (nat_lt.comp h1 (Primrec.const 3)).decide) (Primrec.const none)

theorem primrec_isWord (b : Bool) : PrimrecPred (IsWord m b) :=
  Primrec.eq.comp ((primrec_run (op := fun _ : Unit × List Tok => kindOp m)
    (primrec_kindOp.comp ((Primrec.const ()).pair Primrec.snd)) Primrec.snd).comp
      ((Primrec.const ()).pair Primrec.id)) (Primrec.const _)

/-- The numbering of formulas and of terms: the number of the postfix word. -/
noncomputable instance : Primcodable {w // IsWord m false w} := Primcodable.subtype (primrec_isWord _)
noncomputable instance : Primcodable {w // IsWord m true w} := Primcodable.subtype (primrec_isWord _)
noncomputable instance : Primcodable (Fm m) := Primcodable.ofEquiv _ equivF
noncomputable instance : Primcodable (Tm m) := Primcodable.ofEquiv _ equivT

section
variable {α σ : Type} [Primcodable α] [Primcodable σ]

theorem word_iff {f : α → Fm m} : (Primrec fun a => word (f a)) ↔ Primrec f := by
  rw [← Primrec.of_equiv_iff equivF, ← Primrec.subtypeVal_iff (hp := primrec_isWord false)]; rfl
theorem wordT_iff {f : α → Tm m} : (Primrec fun a => wordT (f a)) ↔ Primrec f := by
  rw [← Primrec.of_equiv_iff equivT, ← Primrec.subtypeVal_iff (hp := primrec_isWord true)]; rfl

/-- What is computed along the construction of a formula is primitive recursive. -/
theorem primrec_fold {op : α → Tok → List σ → σ}
    (h : Primrec fun p : α × Tok × List σ => op p.1 p.2.1 p.2.2) {f : α → Fm m} (hf : Primrec f) :
    Primrec fun a => fold (op a) (f a) :=
  Primrec.option_some_iff.mp ((list_head?.comp (primrec_run h (word_iff.mpr hf))).of_eq fun a => by
    rw [run_word]; rfl)
theorem primrec_foldT {op : α → Tok → List σ → σ}
    (h : Primrec fun p : α × Tok × List σ => op p.1 p.2.1 p.2.2) {f : α → Tm m} (hf : Primrec f) :
    Primrec fun a => foldT (op a) (f a) :=
  Primrec.option_some_iff.mp ((list_head?.comp (primrec_run h (wordT_iff.mpr hf))).of_eq fun a => by
    rw [run_wordT]; rfl)

variable {f g : α → Fm m} {s t : α → Tm m} {x : α → ℕ}

private theorem two (k : ℕ) {u v : α → List Tok} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => wordOp (k, 0) [v a, u a] :=
  (list_append.comp (list_append.comp hu hv) (Primrec.const [(k, 0)])).of_eq fun a => by simp [wordOp]
private theorem one (k : ℕ) {u : α → List Tok} (hu : Primrec u) (hx : Primrec x) :
    Primrec fun a => wordOp (k, x a) [u a] :=
  (list_append.comp hu (list_cons.comp ((Primrec.const k).pair hx) (Primrec.const []))).of_eq
    fun a => by simp [wordOp]

theorem p_and (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).and (g a) :=
  word_iff.mp (two 6 (word_iff.mpr hf) (word_iff.mpr hg))
theorem p_or (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).or (g a) :=
  word_iff.mp (two 7 (word_iff.mpr hf) (word_iff.mpr hg))
theorem p_imp (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a).imp (g a) :=
  word_iff.mp (two 8 (word_iff.mpr hf) (word_iff.mpr hg))
theorem p_eq (hs : Primrec s) (ht : Primrec t) : Primrec fun a => Formula.eq (s a) (t a) :=
  word_iff.mp (two 4 (wordT_iff.mpr hs) (wordT_iff.mpr ht))
theorem p_E (hs : Primrec s) (ht : Primrec t) : Primrec fun a => E (s a) (t a) :=
  word_iff.mp (two 3 (wordT_iff.mpr hs) (wordT_iff.mpr ht))
theorem p_all (hx : Primrec x) (hf : Primrec f) : Primrec fun a => Formula.all (x a) (f a) :=
  word_iff.mp (one 9 (word_iff.mpr hf) hx)
theorem p_ex (hx : Primrec x) (hf : Primrec f) : Primrec fun a => Formula.ex (x a) (f a) :=
  word_iff.mp (one 10 (word_iff.mpr hf) hx)
theorem p_app {i : α → Fin m} (hi : Primrec i) (ht : Primrec t) : Primrec fun a => app (i a) (t a) :=
  wordT_iff.mp (one 2 (wordT_iff.mpr ht) (Primrec.fin_val.comp hi))
end

/-! ### Sentences -/

/-- The list of the free variables. -/
def freeOp (t : Tok) (l : List (List ℕ)) : List ℕ :=
  if t.1 = 0 then [t.2] else if 8 < t.1 then l.flatten.filter (· ≠ t.2) else l.flatten

theorem mem_varsT (t : Tm m) (x : ℕ) : x ∈ foldT freeOp t ↔ x ∈ t.vars := by
  induction t using term_ind with
  | var n => simp [foldT, freeOp, Term.vars]
  | c => simp [foldT, freeOp, Term.vars, cst]
  | f i t h => simp [foldT, freeOp, Term.vars, app, h]

theorem mem_free (φ : Fm m) (x : ℕ) : x ∈ fold freeOp φ ↔ x ∈ φ.free := by
  induction φ using formula_ind <;>
    simp_all [fold, freeOp, Formula.free, E, mem_varsT, Fin.exists_fin_two, or_comm, and_comm]

theorem primrec_freeOp {α : Type} [Primcodable α] :
    Primrec fun p : α × Tok × List (List ℕ) => freeOp p.2.1 p.2.2 := by
  have h1 : Primrec fun p : α × Tok × List (List ℕ) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have h2 : Primrec fun p : α × Tok × List (List ℕ) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have h3 : Primrec fun p : α × Tok × List (List ℕ) => p.2.2.flatten :=
    list_flatten.comp (Primrec.snd.comp Primrec.snd)
  have hR : PrimrecRel fun a b : ℕ => a ≠ b := PrimrecPred.not Primrec.eq
  exact Primrec.ite (Primrec.eq.comp h1 (Primrec.const 0))
    (list_cons.comp h2 (Primrec.const []))
    (Primrec.ite (nat_lt.comp (Primrec.const 8) h1) (hR.listFilter.comp h3 h2) h3)

noncomputable instance : DecidablePred (IsSentence : Fm m → Prop) := Classical.decPred _

theorem primrec_isSentence : PrimrecPred (IsSentence : Fm m → Prop) :=
  (Primrec.eq.comp (primrec_fold (α := Fm m) (op := fun _ => freeOp) primrec_freeOp Primrec.id)
    (Primrec.const [])).of_eq fun φ => by
      simp [IsSentence, List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem, mem_free]

/-- The sentences of the language, with their numbers. -/
abbrev Sentence (m : ℕ) := {φ : Fm m // IsSentence φ}

noncomputable instance : Primcodable (Sentence m) := Primcodable.subtype primrec_isSentence

/-- True in all structures. The underlying sets are nonempty types of the lowest universe. -/
def Valid (φ : Fm m) : Prop := ∀ (M : Type) [Nonempty M] (S : Str (lang m) M), True' S φ

/-! ### Step 1: words are towers of functions -/

section words
open MachinesAndEquations.Shared
variable {A : Type} (e : A ≃ Fin m)

/-- `w(s) = f_{a₁}(f_{a₂}(⋯ f_{aₙ}(s) ⋯))`; the letter `a` has the symbol with number `e a`. -/
def tower (w : List A) (s : Tm m) : Tm m := w.foldr (fun a s => app (e a) s) s

/-- `φ ∧ (φ₁ ∧ (φ₂ ∧ ⋯))`. -/
def conj : Fm m → List (Fm m) → Fm m
  | φ, [] => φ
  | φ, ψ :: l => .and φ (conj ψ l)

theorem conj_holds {M : Type} (S : Str (lang m) M) (a : ℕ → M) (φ : Fm m) (l : List (Fm m)) :
    (conj φ l).Holds S a ↔ φ.Holds S a ∧ ∀ ψ ∈ l, ψ.Holds S a := by
  induction l generalizing φ with
  | nil => simp [conj]
  | cons ψ l h => simp [conj, Formula.Holds, h]

theorem conj_sentence (φ : Fm m) (l : List (Fm m)) (h : IsSentence φ) (k : ∀ ψ ∈ l, IsSentence ψ) :
    IsSentence (conj φ l) := by
  induction l generalizing φ with
  | nil => exact h
  | cons ψ l ih =>
    have := ih ψ (k ψ (by simp)) fun χ hχ => k χ (by simp [hχ])
    simp only [IsSentence] at h this ⊢
    simp [conj, Formula.free, h, this]

def reflexive : Fm m := .all 0 (E (.var 0) (.var 0))
def transitive : Fm m :=
  .all 0 (.all 1 (.all 2 (((E (.var 0) (.var 1)).and (E (.var 1) (.var 2))).imp
    (E (.var 0) (.var 2)))))
def letter (i : Fin m) : Fm m :=
  .all 0 (.all 1 ((E (.var 0) (.var 1)).imp (E (app i (.var 0)) (app i (.var 1)))))
def rule (r : List A × List A) : Fm m := .all 0 (E (tower e r.1 (.var 0)) (tower e r.2 (.var 0)))

/-- The sentence `α`. -/
def alpha (R : Tiles A) : Fm m :=
  conj reflexive (transitive :: ((List.finRange m).map letter ++ R.map (rule e)))

/-- The sentence `α → E(w(c), z(c))`. -/
def claim (R : Tiles A) (w z : List A) : Fm m :=
  (alpha e R).imp (E (tower e w cst) (tower e z cst))

theorem vars_tower (w : List A) (s : Tm m) : (tower e w s).vars = s.vars := by
  induction w with
  | nil => rfl
  | cons a w h => rw [← h]; ext x; simp [tower, app, Term.vars]

theorem free_E (s t : Tm m) : (E s t).free = s.vars ∪ t.vars := by
  ext x; simp [E, Formula.free, Fin.exists_fin_two]

theorem claim_sentence (R : Tiles A) (w z : List A) : IsSentence (claim e R w z) := by
  have hc : (cst : Tm m).vars = ∅ := by ext x; simp [cst, Term.vars]
  have ha : IsSentence (alpha e R) := by
    refine conj_sentence _ _ ?_ fun ψ hψ => ?_
    · simp [IsSentence, reflexive, Formula.free, free_E, Term.vars]
    · simp only [List.mem_cons, List.mem_append, List.mem_map] at hψ
      rcases hψ with rfl | ⟨i, -, rfl⟩ | ⟨r, -, rfl⟩
      · ext x; simp [transitive, Formula.free, free_E, Term.vars]
      · ext x; simp [letter, Formula.free, free_E, Term.vars, app]
      · simp [IsSentence, rule, Formula.free, free_E, Term.vars, vars_tower]
  simp only [IsSentence] at ha ⊢
  simp [claim, Formula.free, ha, free_E, vars_tower, hc]

/-- The sentence can be computed from `w`. -/
theorem claim_primrec [Primcodable A] [Finite A] (R : Tiles A) (z : List A) :
    Primrec fun w : List A => claim e R w z :=
  p_imp (Primrec.const _) (p_E (list_foldr Primrec.id (Primrec.const _)
    (p_app ((Primrec.dom_finite e).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂) (Primrec.const _))

/-! ### What `α` says in a structure -/

variable {M : Type} (S : Str (lang m) M)

/-- The relation and the functions of a structure. -/
def Rl (x y : M) : Prop := ![x, y] ∈ S.rel Rel.E
def fn (i : Fin m) (x : M) : M := S.fn (Fn.f i) fun _ => x

theorem holds_E (a : ℕ → M) (s t : Tm m) :
    (E s t).Holds S a ↔ Rl S (s.value S a) (t.value S a) := by
  have : (fun i => ((![s, t] : Fin 2 → Tm m) i).value S a) = ![s.value S a, t.value S a] := by
    funext i; fin_cases i <;> rfl
  change (fun i => ((![s, t] : Fin 2 → Tm m) i).value S a) ∈ _ ↔ _
  rw [this]; rfl

theorem value_tower (a : ℕ → M) (w : List A) (s : Tm m) :
    (tower e w s).value S a = w.foldr (fun b x => fn S (e b) x) (s.value S a) := by
  induction w with
  | nil => rfl
  | cons b w h => rw [List.foldr_cons, ← h]; rfl

theorem alpha_holds (R : Tiles A) (a : ℕ → M) : (alpha e R).Holds S a ↔
    (∀ x, Rl S x x) ∧ (∀ x y z, Rl S x y ∧ Rl S y z → Rl S x z) ∧
    (∀ i x y, Rl S x y → Rl S (fn S i x) (fn S i y)) ∧
    ∀ r ∈ R, ∀ x, Rl S (r.1.foldr (fun b x => fn S (e b) x) x)
      (r.2.foldr (fun b x => fn S (e b) x) x) := by
  have hv : ∀ (i : Fin m) (t : Tm m) (a : ℕ → M), (app i t).value S a = fn S i (t.value S a) :=
    fun _ _ _ => rfl
  simp only [alpha, conj_holds, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
    true_and, or_imp, forall_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff, forall_apply_eq_imp_iff₂]
  simp [reflexive, transitive, letter, rule, Formula.Holds, holds_E, value_tower, hv, Term.value]

/-- **Step 2.** If `w ⇒ z`, then `α → E(w(c), z(c))` is true in all structures. -/
theorem step_two {R : Tiles A} {w z : List A} (h : Reach R w z) : Valid (claim e R w z) := by
  intro M _ S a hα
  obtain ⟨h1, h2, h3, h4⟩ := (alpha_holds e S R a).1 hα
  rw [holds_E, value_tower, value_tower]
  induction h with
  | refl => exact h1 _
  | tail h' s ih =>
    refine h2 _ _ _ ⟨ih, ?_⟩
    clear ih h'
    obtain ⟨u, v, p, r, hr, rfl, rfl⟩ := s
    rw [List.append_assoc, List.append_assoc, List.foldr_append, List.foldr_append (l := p)]
    -- the letters of `p`, from the last to the first
    induction p with
    | nil => rw [List.foldr_append, List.foldr_append]; exact h4 _ hr _
    | cons b p ih => exact h3 _ _ _ ih

/-- The structure of Step 3: all words, `c` is the empty word, `f_a` writes `a` in front, and `E(x, y)`
means that `y` can be reached from `x`. -/
def words (R : Tiles A) : Str (lang m) (List A) where
  fn {_} g x := match g, x with
    | .c, _ => []
    | .f i, x => e.symm i :: x 0
  rel {_} r := match r with
    | .E => {x | Reach R (x 0) (x 1)}

/-- **Step 3.** If `α → E(w(c), z(c))` is true in all structures, then `w ⇒ z`. -/
theorem step_three {R : Tiles A} {w z : List A} (h : Valid (claim e R w z)) : Reach R w z := by
  have hR : ∀ x y, Rl (words e R) x y ↔ Reach R x y := fun _ _ => Iff.rfl
  have hw : ∀ w s : List A, w.foldr (fun b x => fn (words e R) (e b) x) s = w ++ s := by
    intro w s
    induction w with
    | nil => rfl
    | cons b w ih => rw [List.foldr_cons, ih]; simp [fn, words]
  have hα : (alpha e R).Holds (words e R) fun _ => [] := by
    refine (alpha_holds e (words e R) R _).2 ⟨fun x => .refl, fun x y z k => k.1.trans k.2,
      fun i x y k => ?_, fun r hr x => ?_⟩
    · rw [hR] at k ⊢
      simpa [fn, words] using k.context [e.symm i] []
    · rw [hR, hw, hw]
      exact .single (by simpa using Step.mk (R := R) (u := r.1) (v := r.2) hr [] x)
  have := h (List A) (words e R) (fun _ => []) hα
  rw [holds_E, value_tower, value_tower, hR, hw, hw] at this
  simpa [cst, Term.value, words] using this

end words

/-- Certifies `logic.self.church.proof`. For some number `m`, in the language with one constant, `m`
function symbols with one place and one relation symbol with two places, no algorithm decides for every
sentence whether it is true in all structures. -/
theorem church : ∃ m : ℕ, ¬ ComputablePred fun φ : Sentence m => Valid φ.1 := by
  obtain ⟨A, hA, _, R, z, -, -, h⟩ := MachinesAndEquations.Rewriting.cert
  refine ⟨Fintype.card A, fun d => h ?_⟩
  let e := Fintype.equivFin A
  -- Step 4: decide `w ⇒ z` by means of the sentence
  have hc : Primrec fun w : List A => (⟨claim e R w z, claim_sentence e R w z⟩ : Sentence _) :=
    (Primrec.subtypeVal_iff (hp := primrec_isSentence)).mp (claim_primrec e R z)
  have h1 : ComputablePred fun w : List A => MachinesAndEquations.Shared.Reach R w z :=
    MachinesAndEquations.Shared.pull _ hc.to_comp (fun w => ⟨step_two e, step_three e⟩) d
  have h2 : ComputablePred fun w : List A => w ≠ [] :=
    (Primrec.eq.comp Primrec.id (Primrec.const [])).not.computablePred
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  exact ⟨inferInstance, (Primrec.and.to_comp.comp h2 h1).of_eq fun w => by simp⟩

end Arche.Lessons.Next.N8Self.Church
