import Arche.Lessons.Modal.Loeb

namespace Arche.Lessons.Astra.ClaimsOneArgument1.Players
open Arche.Lessons.Modal.Loeb

variable {S : Type*} {X : Sentences S} {T : Set S}
local infixr:60 " ⟶ " => P.imp

/-- The internal player equations, with a and b the sentences for
cooperation by this player and its opponent, respectively. -/
def Fair (X : Sentences S) (T : Set S) (a b : S) := X.iff a (X.box b) ∈ T
def Lenient (X : Sentences S) (T : Set S) (a b : S) := X.iff a (X.neg (X.box (X.neg b))) ∈ T

variable (h : Theorems X T) (d : Diagonal X T)

include h in
private lemma contra {a b : S} (p : X.imp a (X.neg b) ∈ T) :
    X.imp b (X.neg a) ∈ T :=
  h.mp p (h.taut ((.var 0 ⟶ .var 1 ⟶ .bot) ⟶ .var 1 ⟶ .var 0 ⟶ .bot)
    (by intro v; simp only [P.val]; tauto) (four4 a b a b))

include h d in
/-- Apply Löb to the conjunction of the two expected actions. -/
private lemma both {a b : S} (p : X.imp (X.box b) a ∈ T) (q : X.imp (X.box a) b ∈ T) :
    a ∈ T ∧ b ∈ T := by
  have l : X.imp (X.and a b) a ∈ T :=
    h.taut (((.var 0 ⟶ .var 1 ⟶ .bot) ⟶ .bot) ⟶ .var 0)
      (by intro v; simp only [P.val]; tauto) (four4 a b a b)
  have r : X.imp (X.and a b) b ∈ T :=
    h.taut (((.var 0 ⟶ .var 1 ⟶ .bot) ⟶ .bot) ⟶ .var 1)
      (by intro v; simp only [P.val]; tauto) (four4 a b a b)
  have join : X.imp a (X.imp b (X.and a b)) ∈ T :=
    h.taut (.var 0 ⟶ .var 1 ⟶ (.var 0 ⟶ .var 1 ⟶ .bot) ⟶ .bot)
      (by intro v; simp only [P.val]; tauto) (four4 a b a b)
  have a' := trans h (boxed h r) p
  have b' := trans h (boxed h l) q
  have together := loeb_rule h d (ap h (trans h a' join) b')
  exact ⟨h.mp together l,h.mp together r⟩

include h d in
/-- A proof that a sentence is unprovable would prove consistency. -/
private lemma no_unprovable (con : X.bot ∉ T) (a : S) : X.neg (X.box a) ∉ T := by
  intro u
  have ex : X.imp X.bot a ∈ T :=
    h.taut (.bot ⟶ .var 0) (by intro v; simp [P.val]) (four4 a a a a)
  exact (loeb h d).2.2 con (trans h (boxed h ex) u)

/-- Outcomes are read by the external proof tests. Fair cooperates when
the opponent's cooperation belongs to T. Lenient refuses when the
opponent's refusal belongs to T. Neither test assumes reflection in T. -/
theorem certificate (X : Sentences S) (T : Set S) (laws : Theorems X T)
    (diag : Diagonal X T) (con : X.bot ∉ T) :
    (∀ a b, Fair X T a b → Fair X T b a → b ∈ T ∧ a ∈ T) ∧
    (∀ a b, Lenient X T a b → Lenient X T b a → X.neg b ∈ T ∧ X.neg a ∈ T) ∧
    (∀ f l, Fair X T f l → Lenient X T l f → l ∉ T ∧ X.neg f ∉ T) := by
  refine ⟨fun a b p q => both laws diag (snd laws q) (snd laws p),
    fun a b p q => both laws diag (contra laws (fst laws q)) (contra laws (fst laws p)), ?_⟩
  intro f l fair lenient
  refine ⟨fun hl => no_unprovable laws diag con (X.neg f) (laws.mp hl (fst laws lenient)), ?_⟩
  intro hn
  exact no_unprovable laws diag con l (trans laws (snd laws fair) hn)

end Arche.Lessons.Astra.ClaimsOneArgument1.Players
