import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Half
universe u v
variable {A : Type u} {B : Type v}

abbrev Shoe (A : Type u) (B : Type v) := (A ⊕ B) × Bool

def flip (x : Shoe A B) : Shoe A B := (x.1, !x.2)

def red (x : Shoe A B) : Prop := x.1.isLeft = true

@[simp] lemma flip_flip (x : Shoe A B) : flip (flip x) = x := by simp [flip]
@[simp] lemma red_flip (x : Shoe A B) : red (flip x) ↔ red x := Iff.rfl

variable (e : A × Bool ≃ B × Bool)

def tie : Shoe A B → Shoe A B
  | (.inl a, i) => (.inr (e (a,i)).1, (e (a,i)).2)
  | (.inr b, i) => (.inl (e.symm (b,i)).1, (e.symm (b,i)).2)

@[simp] lemma twice (x : Shoe A B) : tie e (tie e x) = x := by
  rcases x with ⟨a|b,i⟩ <;> simp [tie]

@[simp] lemma red_tie (x : Shoe A B) : red (tie e x) ↔ ¬ red x := by
  rcases x with ⟨a|b,i⟩ <;> simp [red,tie]

/-- Walk from an outgoing shoe to an outgoing shoe, skipping a balanced block
of people. Its first person points forward, its partner points backward. -/
inductive Skip : Shoe A B → Shoe A B → Prop where
  | nil (x) : Skip x x
  | cons {x y z} (hx : (tie e x).2 = false)
      (inner : Skip (flip (tie e x)) y) (hy : (tie e y).2 = true)
      (rest : Skip (flip (tie e y)) z) : Skip x z

variable {e}

lemma Skip.trans {x y z : Shoe A B} (h : Skip e x y) (g : Skip e y z) : Skip e x z := by
  induction h with
  | nil => exact g
  | cons hx i hy r _ ih => exact .cons hx i hy (ih g)

lemma Skip.reverse {x y : Shoe A B} (h : Skip e x y) : Skip e (tie e y) (tie e x) := by
  induction h with
  | nil => exact .nil _
  | @cons x y z hx i hy r ih jh =>
    apply jh.trans
    apply Skip.cons (y := tie e (flip (tie e x)))
    · rw [twice]; simp [flip,hy]
    · rw [twice,flip_flip]; exact ih
    · rw [twice]; simp [flip,hx]
    · rw [twice,flip_flip]; exact .nil _

lemma Skip.same {x y : Shoe A B} (h : Skip e x y) : red y ↔ red x := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih jh =>
    rw [jh,red_flip,red_tie,ih,red_flip,red_tie]
    exact ⟨fun h => by rcases x with ⟨a|b,i⟩ <;> simp_all [red], fun h f => f h⟩

lemma Skip.unique {x y : Shoe A B} (h : Skip e x y) (hy : (tie e y).2 = true)
    {z : Shoe A B} (g : Skip e x z) (hz : (tie e z).2 = true) : y = z := by
  induction h generalizing z with
  | nil =>
    cases g with
    | nil => rfl
    | cons hx _ _ _ => simp [hx] at hy
  | cons hx i ha r ih jh =>
    cases g with
    | nil => simp [hx] at hz
    | cons _ u hb v =>
      cases ih ha u hb
      exact jh hy v hz


/-- The bracket match of the right shoe of a person is reached by skipping a
balanced block and crossing one final string. -/
def Match (e : A × Bool ≃ B × Bool) (x y : Shoe A B) :=
  Skip e x (tie e y) ∧ y.2 = true

lemma Match.rev {x y : Shoe A B} (h : Match e x y) (hx : x.2 = true) : Match e y x :=
  ⟨by simpa only [twice] using h.1.reverse,hx⟩

lemma Match.unique {x y z : Shoe A B} (h : Match e x y) (g : Match e x z) : y = z := by
  have k := h.1.unique (by rw [twice];exact h.2) g.1 (by rw [twice];exact g.2)
  simpa only [twice] using congrArg (tie e) k

def step (e : A × Bool ≃ B × Bool) (x : Shoe A B) := flip (tie e x)

lemma Skip.length {x y : Shoe A B} (h : Skip e x y) :
    ∃ n : ℕ, (step e)^[n] x = y := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | cons _ _ _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    exact ⟨n + (m+1) + 1,by
      rw [Function.iterate_succ_apply,Function.iterate_add_apply,
        Function.iterate_succ_apply']
      change (step e)^[n] (step e ((step e)^[m] _)) = _
      unfold step at *
      rw [hm,hn]⟩

/-- Successive matches in the same direction. -/
def depth (e : A × Bool ≃ B × Bool) (x : Shoe A B) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ y, Match e x y ∧ depth e (flip y) n

lemma down {x : Shoe A B} {m n : ℕ} (h : depth e x n) (k : m ≤ n) : depth e x m := by
  induction m generalizing n x with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ k)
    | succ n =>
      obtain ⟨y,g,w⟩ := h
      exact ⟨y,g,ih w (Nat.le_of_succ_le_succ k)⟩

lemma closing {x : Shoe A B} (hx : x.2 = true) (n : ℕ) :
    depth e (tie e x) (n+1) ↔ depth e (flip x) n := by
  have m : Match e (tie e x) x := ⟨.nil _,hx⟩
  constructor
  · rintro ⟨y,g,w⟩
    rwa [g.unique m] at w
  · exact fun h => ⟨x,m,h⟩

lemma opening {x : Shoe A B} (hx : x.2 = false) (n : ℕ) :
    depth e (tie e x) (n+1) ↔ depth e (flip x) (n+2) := by
  constructor
  · rintro ⟨z,⟨h,hz⟩,hz'⟩
    generalize he : tie e z = w at h
    cases h with
    | nil =>
      have k := congrArg (tie e) he
      rw [twice,twice] at k
      rw [k,hx] at hz
      contradiction
    | @cons _ y _ _ i hy r =>
      rw [twice] at i
      exact ⟨tie e y, ⟨by rwa [twice],hy⟩,z,⟨by rwa [he],hz⟩,hz'⟩
  · rintro ⟨y,⟨i,hy⟩,z,⟨r,hz⟩,hz'⟩
    exact ⟨z,⟨.cons (by rwa [twice]) (y := tie e y) (by rwa [twice])
      (by rwa [twice]) (by rwa [twice]),hz⟩,hz'⟩

#print axioms Skip.length
#print axioms down
#print axioms opening
#print axioms closing
#print Acc.rec
