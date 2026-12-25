import Arche.Lessons.First.W1Sentences.Rules

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.logic.sentences.rules.every-number-is-zero`, stated in the sections
"Every line has two halves" and "A proof, checked line by line".

A line is a pair `(Γ, φ)`. A derivation is, as in the reading, a finite list of lines, each of which comes
from earlier ones by a rule. The rules are those of the atom `logic.sentences.rules`, here with names, so
that the last column of the table can be stated. `derivable_iff` shows that this agrees with `Derivable`,
the definition in the certificates of the atoms.
-/

namespace Arche.Developments.EveryNumberIsZero.Claim1

open Arche.Lessons.First.W1Sentences.Syntax Arche.Lessons.First.W1Sentences.Rules
open scoped Classical

universe u v

/-- A line `Γ ⊢ φ`: on the left what is assumed, on the right what is claimed. -/
abbrev Line (L : Language.{u, v}) := Finset (Formula L) × Formula L

/-- The names of the rules. -/
inductive Name
  | assumed | proveAnd | useAndLeft | useAndRight | proveOrLeft | proveOrRight | useOr | proveIf | useIf
  | byContradiction | proveEvery | useEvery | proveSome | useSome | equalToItself | equalForEqual

/-- `Rule r ps c`: the line `c` comes from the lines `ps` by the rule with the name `r`. All conditions on
the letters are part of the rule. -/
inductive Rule {L : Language.{u, v}} : Name → List (Line L) → Line L → Prop
  | assumed {Γ : Finset (Formula L)} {φ : Formula L} : φ ∈ Γ → Rule .assumed [] (Γ, φ)
  | proveAnd {Γ : Finset (Formula L)} {φ ψ : Formula L} :
      Rule .proveAnd [(Γ, φ), (Γ, ψ)] (Γ, φ.and ψ)
  | useAndLeft {Γ : Finset (Formula L)} {φ ψ : Formula L} : Rule .useAndLeft [(Γ, φ.and ψ)] (Γ, φ)
  | useAndRight {Γ : Finset (Formula L)} {φ ψ : Formula L} : Rule .useAndRight [(Γ, φ.and ψ)] (Γ, ψ)
  | proveOrLeft {Γ : Finset (Formula L)} {φ ψ : Formula L} : Rule .proveOrLeft [(Γ, φ)] (Γ, φ.or ψ)
  | proveOrRight {Γ : Finset (Formula L)} {φ ψ : Formula L} : Rule .proveOrRight [(Γ, φ)] (Γ, ψ.or φ)
  | useOr {Γ : Finset (Formula L)} {φ ψ χ : Formula L} :
      Rule .useOr [(Γ, φ.or ψ), (insert φ Γ, χ), (insert ψ Γ, χ)] (Γ, χ)
  | proveIf {Γ : Finset (Formula L)} {φ ψ : Formula L} : Rule .proveIf [(insert φ Γ, ψ)] (Γ, φ.imp ψ)
  | useIf {Γ : Finset (Formula L)} {φ ψ : Formula L} : Rule .useIf [(Γ, φ.imp ψ), (Γ, φ)] (Γ, ψ)
  | byContradiction {Γ : Finset (Formula L)} {φ : Formula L} :
      Rule .byContradiction [(insert φ.not Γ, .bot)] (Γ, φ)
  | proveEvery {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} : (∀ γ ∈ Γ, x ∉ γ.free) →
      Rule .proveEvery [(Γ, φ)] (Γ, .all x φ)
  | useEvery {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {t : Term L} : φ.FreeFor x t →
      Rule .useEvery [(Γ, .all x φ)] (Γ, φ.subst x t)
  | proveSome {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {t : Term L} : φ.FreeFor x t →
      Rule .proveSome [(Γ, φ.subst x t)] (Γ, .ex x φ)
  | useSome {Γ : Finset (Formula L)} {φ χ : Formula L} {x : ℕ} : (∀ γ ∈ Γ, x ∉ γ.free) → x ∉ χ.free →
      Rule .useSome [(Γ, .ex x φ), (insert φ Γ, χ)] (Γ, χ)
  | equalToItself {Γ : Finset (Formula L)} {t : Term L} : Rule .equalToItself [] (Γ, .eq t t)
  | equalForEqual {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {s t : Term L} :
      φ.FreeFor x s → φ.FreeFor x t →
      Rule .equalForEqual [(Γ, .eq s t), (Γ, φ.subst x s)] (Γ, φ.subst x t)

/-- A proof: a finite list of lines, each of which comes from earlier ones by a rule. -/
def IsDerivation {L : Language.{u, v}} (ls : List (Line L)) : Prop :=
  ∀ (before : List (Line L)) (c : Line L) (after : List (Line L)), ls = before ++ c :: after →
    ∃ (r : Name) (ps : List (Line L)), (∀ p ∈ ps, p ∈ before) ∧ Rule r ps c

section
variable {L : Language.{u, v}}

theorem isDerivation_nil : IsDerivation ([] : List (Line L)) := by
  intro b c a h
  simp at h

/-- A derivation may be continued by one more step. -/
theorem IsDerivation.snoc {ls ps : List (Line L)} {c : Line L} {r : Name} (h : IsDerivation ls)
    (hp : ∀ p ∈ ps, p ∈ ls) (hr : Rule r ps c) : IsDerivation (ls ++ [c]) := by
  intro b d a e
  rcases List.eq_nil_or_concat a with rfl | ⟨a', z, rfl⟩
  · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
    obtain rfl : c = d := by simpa using e2
    exact ⟨r, ps, hp, hr⟩
  · have e' : ls ++ [c] = (b ++ d :: a') ++ [z] := by simpa using e
    exact h b d a' (List.append_inj' e' rfl).1

/-- Two derivations, one after the other, are a derivation. -/
theorem IsDerivation.append {l₁ l₂ : List (Line L)} (h₁ : IsDerivation l₁) (h₂ : IsDerivation l₂) :
    IsDerivation (l₁ ++ l₂) := by
  induction l₂ using List.reverseRecOn with
  | nil => simpa using h₁
  | append_singleton l c ih =>
    have hl : IsDerivation l := fun b d a e => h₂ b d (a ++ [c]) (by simp [e])
    obtain ⟨r, ps, hp, hr⟩ := h₂ l c [] rfl
    rw [← List.append_assoc]
    exact (ih hl).snoc (fun p k => List.mem_append_right _ (hp p k)) hr

/-- One step of a derivation, for `Derivable`. -/
theorem derivable_of_rule {r : Name} {ps : List (Line L)} {c : Line L} (hr : Rule r ps c)
    (h : ∀ p ∈ ps, Derivable p.1 p.2) : Derivable c.1 c.2 := by
  cases hr with
  | assumed k => exact .assumption k
  | @proveAnd Γ φ ψ => exact .and_intro (h (Γ, φ) (by simp)) (h (Γ, ψ) (by simp))
  | useAndLeft => exact .and_left (h _ (List.mem_singleton_self _))
  | useAndRight => exact .and_right (h _ (List.mem_singleton_self _))
  | proveOrLeft => exact .or_left (h _ (List.mem_singleton_self _))
  | proveOrRight => exact .or_right (h _ (List.mem_singleton_self _))
  | @useOr Γ φ ψ χ =>
    exact .cases (h (Γ, φ.or ψ) (by simp)) (h (insert φ Γ, χ) (by simp)) (h (insert ψ Γ, χ) (by simp))
  | proveIf => exact .imp_intro (h _ (List.mem_singleton_self _))
  | @useIf Γ φ ψ => exact .imp_elim (h (Γ, φ.imp ψ) (by simp)) (h (Γ, φ) (by simp))
  | byContradiction => exact .contradiction (h _ (List.mem_singleton_self _))
  | proveEvery k => exact .all_intro k (h _ (List.mem_singleton_self _))
  | useEvery k => exact .all_elim k (h _ (List.mem_singleton_self _))
  | proveSome k => exact .ex_intro k (h _ (List.mem_singleton_self _))
  | @useSome Γ φ χ x k k' =>
    exact .ex_elim k k' (h (Γ, .ex x φ) (by simp)) (h (insert φ Γ, χ) (by simp))
  | equalToItself => exact .eq_refl
  | @equalForEqual Γ φ x s t k k' =>
    exact .eq_elim k k' (h (Γ, .eq s t) (by simp)) (h (Γ, φ.subst x s) (by simp))

/-- What every rule respects holds for every line of a derivation: strong induction on the number of the
line. -/
theorem IsDerivation.all_lines {P : Line L → Prop} (hP : ∀ r ps c, Rule r ps c → (∀ p ∈ ps, P p) → P c)
    {ls : List (Line L)} (h : IsDerivation ls) : ∀ c ∈ ls, P c := by
  have key : ∀ (n : ℕ) (b : List (Line L)) (c : Line L) (a : List (Line L)), b.length = n →
      ls = b ++ c :: a → P c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b c a hn e
      obtain ⟨r, ps, hp, hr⟩ := h b c a e
      refine hP r ps c hr fun p k => ?_
      obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem (hp p k)
      exact ih b₁.length (by simp [← hn]) b₁ p (b₂ ++ c :: a) rfl (by simp [e])
  intro c hc
  obtain ⟨b, a, e⟩ := List.append_of_mem hc
  exact key _ b c a rfl e

/-- One step from lines that stand in derivations gives a derivation with the new line at the end. -/
theorem extend {r : Name} {ps : List (Line L)} {c : Line L} (hr : Rule r ps c)
    (h : ∀ p ∈ ps, ∃ ls, IsDerivation ls ∧ p ∈ ls) : ∃ ls, IsDerivation (ls ++ [c]) := by
  have all : ∀ qs : List (Line L), (∀ p ∈ qs, ∃ ls, IsDerivation ls ∧ p ∈ ls) →
      ∃ ls, IsDerivation ls ∧ ∀ p ∈ qs, p ∈ ls := by
    intro qs
    induction qs with
    | nil => exact fun _ => ⟨[], isDerivation_nil, by simp⟩
    | cons q qs ih =>
      intro k
      obtain ⟨l₁, d₁, m₁⟩ := k q (by simp)
      obtain ⟨l₂, d₂, m₂⟩ := ih fun p hp => k p (by simp [hp])
      refine ⟨l₁ ++ l₂, d₁.append d₂, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact List.mem_append_left _ m₁
      · exact List.mem_append_right _ (m₂ p hp)
  obtain ⟨ls, d, m⟩ := all ps h
  exact ⟨ls, d.snoc m hr⟩

/-- `Γ ⊢ φ` is derivable exactly if it is the last line of a derivation. -/
theorem derivable_iff (Γ : Finset (Formula L)) (φ : Formula L) :
    Derivable Γ φ ↔ ∃ ls : List (Line L), IsDerivation (ls ++ [(Γ, φ)]) := by
  constructor
  · intro h
    have use : ∀ {q : Line L}, (∃ ls, IsDerivation (ls ++ [q])) → ∃ ls, IsDerivation ls ∧ q ∈ ls :=
      fun ⟨ls, d⟩ => ⟨_, d, by simp⟩
    induction h with
    | assumption h => exact extend (.assumed h) (by simp)
    | and_intro _ _ h k => exact extend .proveAnd (by simpa using ⟨use h, use k⟩)
    | and_left _ h => exact extend .useAndLeft (by simpa using use h)
    | and_right _ h => exact extend .useAndRight (by simpa using use h)
    | or_left _ h => exact extend .proveOrLeft (by simpa using use h)
    | or_right _ h => exact extend .proveOrRight (by simpa using use h)
    | cases _ _ _ h h₁ h₂ => exact extend .useOr (by simpa using ⟨use h, use h₁, use h₂⟩)
    | imp_intro _ h => exact extend .proveIf (by simpa using use h)
    | imp_elim _ _ h k => exact extend .useIf (by simpa using ⟨use h, use k⟩)
    | contradiction _ h => exact extend .byContradiction (by simpa using use h)
    | all_intro hx _ h => exact extend (.proveEvery hx) (by simpa using use h)
    | all_elim ht _ h => exact extend (.useEvery ht) (by simpa using use h)
    | ex_intro ht _ h => exact extend (.proveSome ht) (by simpa using use h)
    | ex_elim hx hχ _ _ h k => exact extend (.useSome hx hχ) (by simpa using ⟨use h, use k⟩)
    | eq_refl => exact extend .equalToItself (by simp)
    | eq_elim hs ht _ _ h k => exact extend (.equalForEqual hs ht) (by simpa using ⟨use h, use k⟩)
  · rintro ⟨ls, d⟩
    exact d.all_lines (P := fun p => Derivable p.1 p.2) (fun _ _ _ hr h => derivable_of_rule hr h)
      (Γ, φ) (by simp)

end

/-- `∀ y R(x,y)`; `x` and `y` are the variables number `0` and `1`. -/
def α : Formula rLanguage := .all 1 Rxy

/-- `Γ` consists of the one formula `∃ x ∀ y R(x,y)`. -/
noncomputable def Γ : Finset (Formula rLanguage) := {exAll}

/-- The six lines of the table. -/
noncomputable def line1 : Line rLanguage := (insert α Γ, .all 1 Rxy)
noncomputable def line2 : Line rLanguage := (insert α Γ, Rxy)
noncomputable def line3 : Line rLanguage := (insert α Γ, .ex 0 Rxy)
noncomputable def line4 : Line rLanguage := (insert α Γ, .all 1 (.ex 0 Rxy))
noncomputable def line5 : Line rLanguage := (Γ, .ex 0 (.all 1 Rxy))
noncomputable def line6 : Line rLanguage := (Γ, .all 1 (.ex 0 Rxy))

/-- Putting a variable in its own place changes nothing in `R(x,y)`. -/
theorem subst_self (z : ℕ) : Rxy.subst z (.var z) = Rxy := by
  simp only [Rxy, Formula.subst]
  congr 1
  funext i
  fin_cases i <;> simp [Term.subst] <;> intro h <;> rw [h]

/-- The claim `m1`. -/
theorem certificate :
    -- each line comes by the rule named in the last column from the lines named there
    (Rule .assumed [] line1 ∧ Rule .useEvery [line1] line2 ∧ Rule .proveSome [line2] line3 ∧
      Rule .proveEvery [line3] line4 ∧ Rule .assumed [] line5 ∧ Rule .useSome [line5, line4] line6) ∧
    -- the conditions of the lines 2, 3, 4 and 6
    (Rxy.FreeFor 1 (.var 1) ∧ Rxy.FreeFor 0 (.var 0) ∧ (∀ γ ∈ insert α Γ, 1 ∉ γ.free) ∧
      (∀ γ ∈ Γ, 0 ∉ γ.free) ∧ 0 ∉ allEx.free) ∧
    -- so the six lines are a derivation
    IsDerivation [line1, line2, line3, line4, line5, line6] ∧
    -- and `∀ y ∃ x R(x,y)` is derivable from `∃ x ∀ y R(x,y)`
    Derivable {exAll} allEx := by
  have c4 : ∀ γ ∈ insert α Γ, 1 ∉ γ.free := by simp [α, Γ, exAll, Formula.free]
  have c6 : ∀ γ ∈ Γ, 0 ∉ γ.free := by simp [Γ, exAll, Formula.free]
  have c6' : 0 ∉ allEx.free := by simp [allEx, Formula.free]
  have r1 : Rule .assumed [] line1 := .assumed (by simp [α])
  have r2 : Rule .useEvery [line1] line2 := by
    have h := Rule.useEvery (Γ := insert α Γ) (φ := Rxy) (x := 1) (t := .var 1) trivial
    rwa [subst_self] at h
  have r3 : Rule .proveSome [line2] line3 := by
    have h := Rule.proveSome (Γ := insert α Γ) (φ := Rxy) (x := 0) (t := .var 0) trivial
    rwa [subst_self] at h
  have r4 : Rule .proveEvery [line3] line4 := .proveEvery c4
  have r5 : Rule .assumed [] line5 := .assumed (by simp [Γ, exAll])
  have r6 : Rule .useSome [line5, line4] line6 := .useSome c6 c6'
  have d : IsDerivation [line1, line2, line3, line4, line5, line6] :=
    ((((((isDerivation_nil.snoc (by simp) r1).snoc (by simp) r2).snoc (by simp) r3).snoc
      (by simp) r4).snoc (by simp) r5).snoc (by simp) r6)
  exact ⟨⟨r1, r2, r3, r4, r5, r6⟩, ⟨trivial, trivial, c4, c6, c6'⟩, d,
    (derivable_iff _ _).2 ⟨[line1, line2, line3, line4, line5], d⟩⟩

end Arche.Developments.EveryNumberIsZero.Claim1
