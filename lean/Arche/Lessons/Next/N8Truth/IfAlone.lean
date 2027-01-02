import Arche.Lessons.TruthInStructures.Completeness
import Mathlib.Tactic

/-!
# The axioms about "if" do not give every law about "if"

Formulas are those of `logic.models.completeness`: variables, `neg` and `imp`. A derivation is a list
of lines, and the newest line stands first.
-/

namespace Arche.Lessons.Next.N8Truth.IfAlone

open Arche.Lessons.TruthInStructures.Completeness F

/-- The formulas `A → (B → A)`. -/
def AxK : Set F := {x | ∃ a b, x = imp a (imp b a)}

/-- The formulas `(A → (B → C)) → ((A → B) → (A → C))`. -/
def AxS : Set F := {x | ∃ a b c, x = imp (imp a (imp b c)) (imp (imp a b) (imp a c))}

/-- The formulas `(¬A → ¬B) → (B → A)`. -/
def AxC : Set F := {x | ∃ a b, x = imp (imp (neg a) (neg b)) (imp b a)}

/-- A derivation from `Ax`, the newest line first: each line belongs to `Ax`, or it is `C` for two
earlier lines `B` and `B → C`. -/
def IsDerivation (Ax : Set F) : List F → Prop
  | [] => True
  | c :: l => (c ∈ Ax ∨ ∃ b ∈ l, imp b c ∈ l) ∧ IsDerivation Ax l

/-- `a` can be derived from `Ax`: it is a line of a derivation. -/
def Derivable (Ax : Set F) (a : F) : Prop := ∃ l, IsDerivation Ax l ∧ a ∈ l

/-- What holds for the axioms and is respected by the rule holds for every line. -/
theorem line_by_line {Ax : Set F} {G : F → Prop} (hAx : ∀ a ∈ Ax, G a)
    (hrule : ∀ b c, G b → G (imp b c) → G c) {l : List F} (hl : IsDerivation Ax l) :
    ∀ a ∈ l, G a := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have ih := ih hl.2
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases hl.1 with h | ⟨b, hb, hbc⟩
      · exact hAx _ h
      · exact hrule b _ (ih b hb) (ih _ hbc)
    · exact ih a ha

/-- Two derivations, one after the other, are a derivation. -/
theorem IsDerivation.append {Ax : Set F} {l m : List F} (hl : IsDerivation Ax l)
    (hm : IsDerivation Ax m) : IsDerivation Ax (l ++ m) := by
  induction l with
  | nil => exact hm
  | cons c l ih =>
    refine ⟨hl.1.imp id ?_, ih hl.2⟩
    rintro ⟨b, hb, hbc⟩
    exact ⟨b, List.mem_append_left _ hb, List.mem_append_left _ hbc⟩

theorem Derivable.ax {Ax : Set F} {a : F} (h : a ∈ Ax) : Derivable Ax a :=
  ⟨[a], ⟨Or.inl h, trivial⟩, List.mem_singleton_self a⟩

theorem Derivable.rule {Ax : Set F} {b c : F} (hbc : Derivable Ax (imp b c))
    (hb : Derivable Ax b) : Derivable Ax c := by
  obtain ⟨l, hl, h1⟩ := hbc
  obtain ⟨m, hm, h2⟩ := hb
  exact ⟨c :: (l ++ m), ⟨Or.inr ⟨b, List.mem_append_right _ h2, List.mem_append_left _ h1⟩,
    hl.append hm⟩, List.mem_cons_self⟩

/-- A formula that is true for all truth values of its variables. -/
def Tautology (a : F) : Prop := ∀ v : ℕ → Prop, val v a

/-- Only `→` occurs in the formula. -/
def OnlyIf : F → Prop
  | p _ => True
  | neg _ => False
  | imp a b => OnlyIf a ∧ OnlyIf b

/-- `((p → q) → p) → p`. -/
def law : F := imp (imp (imp (p 0) (p 1)) (p 0)) (p 0)

/-- If `p` is true, the formula is true; if `p` is false, `p → q` is true and `(p → q) → p` false. -/
theorem law_tautology : Tautology law := by
  intro v
  by_cases hp : v 0
  · exact fun _ => hp
  · have h1 : val v (imp (p 0) (p 1)) := fun h => absurd h hp
    have h2 : ¬ val v (imp (imp (p 0) (p 1)) (p 0)) := fun h => hp (h h1)
    exact fun h => absurd h h2

/-! ### The values `0 < 1 < 2` -/

/-- The value of `a → b`: it is `2` if `a ≤ b`, and `b` otherwise. -/
def arrow (a b : Fin 3) : Fin 3 := if a ≤ b then 2 else b

/-- The value of a formula for given values of the variables. The value of `¬ a` plays no part; it is
set to `0`. -/
def value (v : ℕ → Fin 3) : F → Fin 3
  | p n => v n
  | neg _ => 0
  | imp a b => arrow (value v a) (value v b)

/-- The value of `X → Y` is the largest `z` such that the smaller one of `z` and `x` is at most `y`. -/
theorem arrow_isGreatest (x y : Fin 3) : IsGreatest {z | min z x ≤ y} (arrow x y) := by
  unfold arrow
  split_ifs with h
  · exact ⟨(min_le_right _ _).trans h, fun z _ => Fin.le_last z⟩
  · refine ⟨(min_le_left y x : min y x ≤ y), fun z hz => ?_⟩
    exact (min_le_iff.mp hz).resolve_right h

theorem le_arrow {x y z : Fin 3} : z ≤ arrow x y ↔ min z x ≤ y :=
  ⟨fun h => (min_le_min_right x h).trans (arrow_isGreatest x y).1, fun h => (arrow_isGreatest x y).2 h⟩

theorem arrow_eq_two {x y : Fin 3} (h : x ≤ y) : arrow x y = 2 := ite_eq_left h

/-- The formulas (1): the value of `B → A` is at least that of `A`. -/
theorem first_axiom (a b : Fin 3) : arrow a (arrow b a) = 2 :=
  arrow_eq_two (le_arrow.mpr (min_le_left a b))

/-- The formulas (2): `min(x, y, a) ≤ c`. -/
theorem second_axiom (a b c : Fin 3) : arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c)) = 2 := by
  have key : min (min (arrow a (arrow b c)) (arrow a b)) a ≤ c := by
    have h1 : min (min (arrow a (arrow b c)) (arrow a b)) a ≤ arrow b c :=
      (min_le_min_right a (min_le_left _ _)).trans (arrow_isGreatest a (arrow b c)).1
    have h2 : min (min (arrow a (arrow b c)) (arrow a b)) a ≤ b :=
      (min_le_min_right a (min_le_right _ _)).trans (arrow_isGreatest a b).1
    exact (le_min le_rfl h2).trans (le_arrow.mp h1)
  exact arrow_eq_two (le_arrow.mpr (le_arrow.mpr key))

/-- `2 → c` has the value `2` only for `c = 2`. -/
theorem two_arrow {c : Fin 3} (h : arrow 2 c = 2) : c = 2 := by
  unfold arrow at h
  split_ifs at h with h2
  · exact le_antisymm (Fin.le_last c) h2
  · exact h

/-- Everything that can be derived from (1) and (2) has always the value `2`. -/
theorem always_two {a : F} (h : Derivable (AxK ∪ AxS) a) (v : ℕ → Fin 3) : value v a = 2 := by
  obtain ⟨l, hl, ha⟩ := h
  refine line_by_line (G := fun a => value v a = 2) ?_ ?_ hl a ha
  · rintro _ (⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩)
    · exact first_axiom _ _
    · exact second_axiom _ _ _
  · intro b c hb hbc
    refine two_arrow ?_
    rw [← hb]
    exact hbc.trans hb.symm

theorem not_derivable : ¬ Derivable (AxK ∪ AxS) law := fun h =>
  absurd (always_two h fun n => if n = 0 then 1 else 0) (by decide)

/-- Step 2: with the third axiom every tautology can be derived, by completeness. -/
theorem with_not {a : F} (h : Tautology a) : Derivable (AxK ∪ AxS ∪ AxC) a := by
  have d : D ∅ a := maximalSets.mpr fun v _ => h v
  induction d with
  | hyp m => exact m.elim
  | k a b => exact .ax (Or.inl (Or.inl ⟨a, b, rfl⟩))
  | s a b c => exact .ax (Or.inl (Or.inr ⟨a, b, c, rfl⟩))
  | contra a b => exact .ax (Or.inr ⟨a, b, rfl⟩)
  | mp x y hx hy => exact .rule (hx fun v => sound x v (by simp)) (hy fun v => sound y v (by simp))

/-- If no line speaks of "not", the third axiom is not used. -/
theorem drop_third {l : List F} (hl : IsDerivation (AxK ∪ AxS ∪ AxC) l) (h : ∀ x ∈ l, OnlyIf x) :
    IsDerivation (AxK ∪ AxS) l := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    refine ⟨hl.1.imp ?_ id, ih hl.2 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    rintro (h1 | ⟨a, b, rfl⟩)
    · exact h1
    · exact (h _ List.mem_cons_self).1.1.elim

/-- **logic.truth.false-if-alone.witness.** The claim is false. In `((p → q) → p) → p` only `→` occurs,
and it is a tautology; for the values `0 < 1 < 2` everything that can be derived from (1) and (2) always
has the value `2`, where `arrow x y` is the largest `z` with `min z x ≤ y`; but this formula has the value
`1` for `p = 1` and `q = 0`, where its parts have the values `0` and `2`. With the third axiom every
tautology can be derived, and each derivation of this one has a line in which `¬` occurs. -/
theorem if_alone :
    (¬ ∀ a : F, Tautology a → OnlyIf a → Derivable (AxK ∪ AxS) a) ∧
    (Tautology law ∧ OnlyIf law ∧ ¬ Derivable (AxK ∪ AxS) law) ∧
    (∀ x y : Fin 3, IsGreatest {z | min z x ≤ y} (arrow x y)) ∧
    (∀ a, Derivable (AxK ∪ AxS) a → ∀ v, value v a = 2) ∧
    (∀ v : ℕ → Fin 3, v 0 = 1 → v 1 = 0 → value v (imp (p 0) (p 1)) = 0 ∧
      value v (imp (imp (p 0) (p 1)) (p 0)) = 2 ∧ value v law = 1) ∧
    (∀ a, Tautology a → Derivable (AxK ∪ AxS ∪ AxC) a) ∧
    (∀ l, IsDerivation (AxK ∪ AxS ∪ AxC) l → law ∈ l → ∃ x ∈ l, ¬ OnlyIf x) := by
  have honly : OnlyIf law := ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩
  refine ⟨fun h => not_derivable (h law law_tautology honly), ⟨law_tautology, honly, not_derivable⟩,
    arrow_isGreatest, fun a h v => always_two h v, fun v h0 h1 => ?_, fun a h => with_not h,
    fun l hl hlaw => ?_⟩
  · simp only [law, value, h0, h1]
    decide
  · by_contra hno
    push Not at hno
    exact not_derivable ⟨l, drop_third hl hno, hlaw⟩

end Arche.Lessons.Next.N8Truth.IfAlone
