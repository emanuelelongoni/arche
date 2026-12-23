import Arche.Lessons.Degrees.Jump

/-! # Finite beginnings defeat one program after the other (logic.degrees.incomparable.proof) -/

noncomputable section
open Encodable
open scoped Classical
namespace Arche.Lessons.Degrees.Incomparable
open Shared Oracle Jump

/-- A finite sequence as a list, and the state of the construction: beginnings of `A` and `B`. -/
abbrev Word := List Bool

/-- The `n`-th finite sequence. -/
def word (n : ℕ) : Word := (decode n).getD []

lemma primrec_word : Primrec word := Primrec.option_getD.comp Primrec.decode (.const _)

lemma word_encode (ρ : Word) : word (encode ρ) = ρ := by simp [word]

/-! ### Step 1: one step -/

/-- The question for `p = (e, x, τ)`: is there `τ* ⊇ τ` for which `φ_e^{τ*}(x)` is defined? -/
def Ask (p : ℕ × ℕ × Word) : Prop := ∃ n, (phiFin p.1 (p.2.2 ++ word n) p.2.1).isSome

lemma primrec_try : Primrec₂ fun (p : ℕ × ℕ × Word) n => phiFin p.1 (p.2.2 ++ word n) p.2.1 :=
  primrec_phiFin.comp ((Primrec.fst.comp .fst).pair
    ((Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
      (primrec_word.comp .snd)).pair (Primrec.fst.comp (Primrec.snd.comp .fst))))

/-- This is a question on a listable set, so `∅'` answers it. -/
lemma computableIn_ask : ComputableIn {(jump ∅).oracle} fun p => decide (Ask p) := by
  let q (m : ℕ) : ℕ × ℕ × Word := (decode m).getD (0, 0, [])
  have hq : Primrec q := Primrec.option_getD.comp Primrec.decode (.const _)
  have hl : Listable {m | Ask (q m)} ∅ :=
    listable_search (primrec_try.comp (hq.comp .fst) .snd).computableIn
  refine RecursiveIn.of_eq ((red_iff_computableIn.1 (red_jump_of_listable hl)).comp
    Primrec.encode.computableIn) fun p => ?_
  have hp : q (encode p) = p := by simp only [q, encodek, Option.getD_some]
  simp only [chi, Set.mem_ofPred_eq, hp]

lemma exists_search (p : ℕ × ℕ × Word) :
    ∃ n, ¬ Ask p ∨ (phiFin p.1 (p.2.2 ++ word n) p.2.1).isSome := by
  by_cases h : Ask p
  · exact h.imp fun _ => Or.inr
  · exact ⟨0, .inl h⟩

/-- If the answer is yes, search for such `τ* = τρ`; `found p` is this `ρ`. -/
def found (p : ℕ × ℕ × Word) : Word := word (Nat.find (exists_search p))

lemma computableIn_found : ComputableIn {(jump ∅).oracle} found := by
  have hor : Primrec₂ fun a b : Bool => !a || b := Primrec.or.comp (Primrec.not.comp .fst) .snd
  have h : ComputableIn₂ {(jump ∅).oracle} fun (p : ℕ × ℕ × Word) n =>
      decide (¬ Ask p ∨ (phiFin p.1 (p.2.2 ++ word n) p.2.1).isSome) :=
    RecursiveIn.of_eq (hor.computableIn.comp ((computableIn_ask.comp .fst).pair
      (Primrec.option_isSome.comp primrec_try).computableIn)) fun p => by simp
  exact primrec_word.computableIn.comp (ComputableIn.find h exists_search)

/-- The new beginnings `σ*, τ*`. With `x = |σ|`: if `φ_e^{τρ}(x) = y`, then `σ` is followed by `1` if
`y = 0` and by `0` otherwise, and `τ* = τρ`. If there is no value, `σ` is followed by `0` and `τ* = τ`. -/
def extend (σ τ ρ : Word) (y : Option ℕ) : Word × Word :=
  (σ ++ [decide (y = some 0)], if y.isSome then τ ++ ρ else τ)

/-- The new beginnings for `q = ((e, σ, τ), ρ)`. -/
def attempt (q : (ℕ × Word × Word) × Word) : Word × Word :=
  extend q.1.2.1 q.1.2.2 q.2 (phiFin q.1.1 (q.1.2.2 ++ q.2) q.1.2.1.length)

lemma primrec_attempt : Primrec attempt := by
  have hσ : Primrec fun q : (ℕ × Word × Word) × Word => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .fst)
  have hτ : Primrec fun q : (ℕ × Word × Word) × Word => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp .fst)
  have hτρ : Primrec fun q : (ℕ × Word × Word) × Word => q.1.2.2 ++ q.2 :=
    Primrec.list_append.comp hτ .snd
  have h1 : Primrec fun q : (ℕ × Word × Word) × Word =>
      phiFin q.1.1 (q.1.2.2 ++ q.2) q.1.2.1.length :=
    primrec_phiFin.comp ((Primrec.fst.comp .fst).pair (hτρ.pair (Primrec.list_length.comp hσ)))
  have h2 := Primrec.list_concat.comp hσ (Primrec.eq.decide.comp h1 (.const (some 0)))
  have h3 := Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp h1) (.const true)) hτρ hτ
  exact h2.pair h3

/-- One step against the `e`-th program. -/
def step (e : ℕ) (s : Word × Word) : Word × Word := attempt ((e, s), found (e, s.1.length, s.2))

/-- It can be done with the oracle `∅'`. -/
lemma computableIn_step : ComputableIn₂ {(jump ∅).oracle} step := by
  have h3 : Primrec fun q : ℕ × Word × Word => (q.1, q.2.1.length, q.2.2) :=
    Primrec.fst.pair ((Primrec.list_length.comp (Primrec.fst.comp .snd)).pair
      (Primrec.snd.comp .snd))
  have h4 : ComputableIn {(jump ∅).oracle} fun q : ℕ × Word × Word =>
      found (q.1, q.2.1.length, q.2.2) := computableIn_found.comp h3.computableIn
  exact primrec_attempt.computableIn.comp (ComputableIn.id.pair h4)

lemma prefix_step (e : ℕ) (s : Word × Word) : s.1 <+: (step e s).1 ∧ s.2 <+: (step e s).2 := by
  refine ⟨List.prefix_append _ _, ?_⟩
  simp only [step, attempt, extend]
  split_ifs
  exacts [List.prefix_append _ _, List.prefix_refl _]

lemma length_step (e : ℕ) (s : Word × Word) : (step e s).1.length = s.1.length + 1 := by
  simp [step, attempt, extend]

lemma Begins.of_prefix {σ τ : Word} {A : Set ℕ} (h : σ <+: τ) (hτ : Begins τ A) : Begins σ A := by
  obtain ⟨ρ, rfl⟩ := h
  intro z b hz
  exact hτ z b (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1, hz])

/-- If no extension of `τ` gives a value at `x`, then `φ_e^B(x)` is not defined for any `B` that begins
with `τ`. -/
lemma not_dom_of_not_ask {e x : ℕ} {τ : Word} {B : Set ℕ} (h : ¬ Ask (e, x, τ)) (hB : Begins τ B) :
    ¬ (phi B e x).Dom := by
  intro hd
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hd
  obtain ⟨n, hn⟩ := exists_start hy
  obtain ⟨ρ, hρ⟩ := start_prefix B (le_max_right n τ.length)
  rw [← hB.eq_start] at hρ
  refine h ⟨encode ρ, ?_⟩
  simp only [word_encode, hρ, phiFin_mono (start_prefix B (le_max_left n τ.length)) hn,
    Option.isSome_some]

/-- `χ_A ≠ φ_e^B` for all `A, B` whose functions begin with `σ*` and `τ*`. -/
theorem step_defeats {e : ℕ} {s : Word × Word} {A B : Set ℕ} (hA : Begins (step e s).1 A)
    (hB : Begins (step e s).2 B) : phi B e ≠ A.oracle := by
  intro heq
  have hx := congrFun heq s.1.length
  rw [Set.oracle_apply, indicator_eq] at hx
  set p : ℕ × ℕ × Word := (e, s.1.length, s.2) with hp
  cases hy : phiFin e (s.2 ++ found p) s.1.length with
  | none =>
    have hno : ¬ Ask p := (Nat.find_spec (exists_search p)).resolve_right (by
      change ¬ (phiFin e (s.2 ++ found p) s.1.length).isSome = true
      simp [hy])
    refine not_dom_of_not_ask hno (Begins.of_prefix (prefix_step e s).2 hB) ?_
    rw [hx]; trivial
  | some y =>
    have hτ : (step e s).2 = s.2 ++ found p := by simp [step, attempt, extend, ← hp, hy]
    have hmem := mem_phi_of_begins (hτ ▸ hB) hy
    have hbit := hA s.1.length (decide (y = 0)) (by simp [step, attempt, extend, ← hp, hy])
    rw [hx, Part.mem_some_iff, ← hbit] at hmem
    by_cases h0 : y = 0 <;> simp [h0] at hmem

/-! ### Step 2: the two sets -/

/-- The step `n = 2e` is against `χ_A = φ_e^B`, the step `2e + 1`, with exchanged roles, against
`χ_B = φ_e^A`. -/
def next (n : ℕ) (s : Word × Word) : Word × Word :=
  if n % 2 = 0 then step (n / 2) s else (step (n / 2) s.swap).swap

/-- The beginnings of `A` and `B` after `n` steps. -/
def stage (n : ℕ) : Word × Word := n.rec ([], []) next

lemma stage_succ (n : ℕ) : stage (n + 1) = next n (stage n) := rfl

lemma stage_even (e : ℕ) : stage (2 * e + 1) = step e (stage (2 * e)) := by
  simp [stage_succ, next]

lemma stage_odd (e : ℕ) : stage (2 * e + 2) = (step e (stage (2 * e + 1)).swap).swap := by
  rw [stage_succ, next, ite_eq_right (by omega), show (2 * e + 1) / 2 = e by omega]

attribute [local irreducible] step in
lemma computableIn_next : ComputableIn₂ {(jump ∅).oracle} next := by
  have hswap : Primrec (Prod.swap : Word × Word → Word × Word) := Primrec.snd.pair .fst
  have hif : Primrec fun q : ℕ × (Word × Word) × (Word × Word) =>
      if q.1 % 2 = 0 then q.2.1 else q.2.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 0))
      (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  have hhalf : ComputableIn {(jump ∅).oracle} fun q : ℕ × (Word × Word) => q.1 / 2 :=
    (Primrec.nat_div.comp .fst (.const 2)).computableIn
  have hs : ComputableIn {(jump ∅).oracle} fun q : ℕ × (Word × Word) => q.2.swap :=
    hswap.computableIn.comp .snd
  have h1 : ComputableIn {(jump ∅).oracle} fun q : ℕ × (Word × Word) => step (q.1 / 2) q.2 :=
    computableIn_step.comp (hhalf.pair .snd)
  have h2 : ComputableIn {(jump ∅).oracle} fun q : ℕ × (Word × Word) => step (q.1 / 2) q.2.swap :=
    computableIn_step.comp (hhalf.pair hs)
  have h3 := ComputableIn.fst.pair (h1.pair (hswap.computableIn.comp h2))
  exact RecursiveIn.of_eq (hif.computableIn.comp h3) fun q => by simp only [next]

/-- The whole construction is computable from `∅'`. -/
lemma computableIn_stage : ComputableIn {(jump ∅).oracle} stage := by
  have h : ComputableIn₂ {(jump ∅).oracle} fun (_ : ℕ) (q : ℕ × (Word × Word)) => next q.1 q.2 :=
    computableIn_next.comp .snd
  exact ComputableIn.nat_rec .id (.const ([], [])) h

lemma prefix_succ (n : ℕ) : (stage n).1 <+: (stage (n + 1)).1 ∧ (stage n).2 <+: (stage (n + 1)).2 := by
  rw [stage_succ, next]
  split_ifs
  · exact prefix_step _ _
  · exact ⟨(prefix_step _ (stage n).swap).2, (prefix_step _ (stage n).swap).1⟩

/-- Each of the sequences becomes longer infinitely often. -/
lemma le_length (n : ℕ) : n ≤ (stage (2 * n)).1.length ∧ n ≤ (stage (2 * n)).2.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := (prefix_succ (2 * n + 1)).1.length_le
    have h2 := (prefix_succ (2 * n)).2.length_le
    have h3 := length_step n (stage (2 * n))
    have h4 := length_step n (stage (2 * n + 1)).swap
    rw [← stage_even] at h3
    have h5 : (stage (2 * n + 2)).2.length = (stage (2 * n + 1)).2.length + 1 := by
      rw [stage_odd]; exact h4
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]
    change _ ≤ (stage (2 * n + 2)).1.length at h1
    omega

/-- The set whose function begins with all members of a sequence of beginnings. -/
def limit (s : ℕ → Word) : Set ℕ := {z | ∃ n, (s n)[z]? = some true}

section limit
variable {s : ℕ → Word} (hs : ∀ n, s n <+: s (n + 1)) (hl : ∀ n, n ≤ (s (2 * n)).length)
include hs

lemma begins_limit (n : ℕ) : Begins (s n) (limit s) := by
  have hmono {m n : ℕ} (h : m ≤ n) : s m <+: s n := by
    induction h with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hs _)
  have huniq {m n z : ℕ} {b c : Bool} (hb : (s m)[z]? = some b) (hc : (s n)[z]? = some c) : b = c := by
    have key {m k : ℕ} {b : Bool} (h : m ≤ k) (hb : (s m)[z]? = some b) : (s k)[z]? = some b := by
      obtain ⟨ρ, hρ⟩ := hmono h
      rw [← hρ, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1, hb]
    exact Option.some.inj ((key (le_max_left m n) hb).symm.trans (key (le_max_right m n) hc))
  intro z b hb
  refine Bool.eq_iff_iff.2 (Iff.trans ⟨fun h => ⟨n, h ▸ hb⟩, ?_⟩ chi_iff.symm)
  rintro ⟨m, hm⟩
  exact huniq hb hm

include hl in
lemma red_limit {O : Set ℕ} (hc : ComputableIn {O.oracle} s) : limit s ≤ₜ O := by
  have h2 : Primrec fun z : ℕ => 2 * (z + 1) := Primrec.nat_mul.comp (.const 2) .succ
  have hget : Primrec₂ fun (σ : Word) (z : ℕ) => (σ[z]?).getD false :=
    Primrec.option_getD.comp Primrec.list_getElem? (.const _)
  refine red_iff_computableIn.2 (RecursiveIn.of_eq (hget.computableIn.comp
    ((hc.comp h2.computableIn).pair .id)) fun z => congrArg Part.some ?_)
  have hz : z < (s (2 * (z + 1))).length := hl (z + 1)
  change ((s (2 * (z + 1)))[z]?).getD false = _
  rw [← begins_limit hs (2 * (z + 1)) z _ (List.getElem?_eq_getElem hz),
    List.getElem?_eq_getElem hz, Option.getD_some]
end limit

/-- The two sets. -/
def setA : Set ℕ := limit fun n => (stage n).1
@[inherit_doc setA] def setB : Set ℕ := limit fun n => (stage n).2

theorem red_setA : setA ≤ₜ jump ∅ := red_limit (fun n => (prefix_succ n).1)
  (fun n => (le_length n).1) (ComputableIn.fst.comp computableIn_stage)

theorem red_setB : setB ≤ₜ jump ∅ := red_limit (fun n => (prefix_succ n).2)
  (fun n => (le_length n).2) (ComputableIn.snd.comp computableIn_stage)

lemma begins_setA (n : ℕ) : Begins (stage n).1 setA := begins_limit (fun n => (prefix_succ n).1) n
lemma begins_setB (n : ℕ) : Begins (stage n).2 setB := begins_limit (fun n => (prefix_succ n).2) n

theorem not_red_setA : ¬ setA ≤ₜ setB := fun ⟨e, he⟩ =>
  step_defeats (stage_even e ▸ begins_setA (2 * e + 1)) (stage_even e ▸ begins_setB (2 * e + 1)) he

theorem not_red_setB : ¬ setB ≤ₜ setA := fun ⟨e, he⟩ => by
  have hA := begins_setA (2 * e + 2)
  have hB := begins_setB (2 * e + 2)
  rw [stage_odd] at hA hB
  exact step_defeats hB hA he

/-! ### Step 3: strictly between -/

lemma empty_red (A : Set ℕ) : ∅ ≤ₜ A :=
  red_iff_computableIn.2 (RecursiveIn.of_eq (ComputableIn.const false) fun z => by simp [chi])

/-- logic.degrees.incomparable.proof. There are `A, B ≤_T ∅'` with `A ≰_T B` and `B ≰_T A`. In
particular `∅ <_T A <_T ∅'`. -/
theorem incomparable : ∃ A B : Set ℕ, (A ≤ₜ jump ∅ ∧ B ≤ₜ jump ∅) ∧ (¬ A ≤ₜ B ∧ ¬ B ≤ₜ A) ∧
    (∅ ≤ₜ A ∧ ¬ A ≤ₜ ∅) ∧ (A ≤ₜ jump ∅ ∧ ¬ jump ∅ ≤ₜ A) :=
  ⟨setA, setB, ⟨red_setA, red_setB⟩, ⟨not_red_setA, not_red_setB⟩,
    ⟨empty_red _, fun h => not_red_setA (red_trans h (empty_red _))⟩,
    red_setA, fun h => not_red_setB (red_trans red_setB h)⟩

end Arche.Lessons.Degrees.Incomparable
