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


/-- With no unmatched person in a direction there are arbitrarily many matches. -/
def full (e : A × Bool ≃ B × Bool) (x : Shoe A B) := ∀ n, depth e x n
def paired (e : A × Bool ≃ B × Bool) (x : Shoe A B) := full e x ∧ full e (tie e x)

lemma full_tie (x : Shoe A B) : full e (tie e x) ↔ full e (flip x) := by
  cases h : x.2
  · constructor
    · exact fun f n => down ((opening h n).mp (f _)) (Nat.le_add_right ..)
    · rintro f (_|n)
      · trivial
      · exact (opening h n).mpr (f _)
  · constructor
    · exact fun f n => (closing h n).mp (f _)
    · rintro f (_|n)
      · trivial
      · exact (closing h n).mpr (f _)

lemma flip_full (x : Shoe A B) : full e (tie e (flip x)) ↔ full e x := by
  rw [full_tie,flip_flip]

lemma paired_tie (x : Shoe A B) : paired e (tie e x) ↔ paired e x := by
  unfold paired
  rw [twice,and_comm]

lemma paired_flip (x : Shoe A B) : paired e (flip x) ↔ paired e x := by
  unfold paired
  rw [flip_full,full_tie,and_comm]

lemma Skip.paired_iff {x y : Shoe A B} (h : Skip e x y) : paired e y ↔ paired e x := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih jh =>
    rw [jh,paired_flip,paired_tie,ih,paired_flip,paired_tie]

def wide (e : A × Bool ≃ B × Bool) (x : Shoe A B) (n : ℕ) :=
  depth e x n ∨ depth e (tie e x) n

lemma height {x : Shoe A B} (hx : x.2 = true) (n : ℕ) :
    wide e x (n+1) ↔ wide e (flip x) n := by
  unfold wide
  rw [closing hx]
  cases n with
  | zero => exact ⟨fun _ => .inl trivial,fun _ => .inr trivial⟩
  | succ n =>
    rw [opening (show (flip x).2 = false by simp [flip,hx]), flip_flip, or_comm]

def bottom (e : A × Bool ≃ B × Bool) (x : Shoe A B) (n : ℕ) :=
  wide e x n ∧ ¬wide e x (n+1)

lemma unique_bottom {x : Shoe A B} {n m : ℕ} (h : bottom e x n) (g : bottom e x m) :
    n = m := by
  have aux {i j : ℕ} (hi : bottom e x i) (hj : bottom e x j) : j ≤ i :=
    Nat.le_of_not_gt fun lt => hi.2 (hj.1.imp (fun k => down k lt) (fun k => down k lt))
  exact Nat.le_antisymm (aux g h) (aux h g)

lemma bottom_flip {x : Shoe A B} (hx : x.2 = true) (n : ℕ) :
    bottom e x (n+1) ↔ bottom e (flip x) n := by
  unfold bottom
  rw [height hx,height hx]

section
variable (em : ∀ p : Prop, Decidable p)
include em

lemma has_bottom {x : Shoe A B}
    (left : ¬ full e x) (right : ¬ full e (tie e x)) :
    ∃ n, bottom e x n := by
  let _ := em
  apply Decidable.byContradiction
  intro no
  have all (n : ℕ) : wide e x n := by
    induction n with
    | zero => exact .inl trivial
    | succ n ih => exact Decidable.byContradiction fun w => no ⟨n,ih,w⟩
  apply left
  intro n
  apply Decidable.byContradiction
  intro k
  apply right
  intro m
  rcases all (n+m) with a | a
  · exact (k (down a (Nat.le_add_right ..))).elim
  · exact down a (Nat.le_add_left ..)

end


def even : ℕ → Prop
  | 0 => True
  | n+1 => ¬even n

/-- With one kind of survivor, orient toward that end. With two, orient
from A to B across the bottom gap, transporting by parity to this edge. -/
def out (e : A × Bool ≃ B × Bool) (x : Shoe A B) :=
  full e x ∨ ∃ n, bottom e x n ∧ (red x ↔ even n)

lemma out_bottom {x : Shoe A B} {n : ℕ} (h : bottom e x n) :
    out e x ↔ (red x ↔ even n) := by
  constructor
  · rintro (k | ⟨m,g,p⟩)
    · exact (h.2 (.inl (k _))).elim
    · rwa [unique_bottom h g]
  · exact fun p => .inr ⟨n,h,p⟩

lemma out_false {x : Shoe A B} (l : ¬full e x) (r : full e (tie e x)) : ¬out e x := by
  rintro (h|⟨n,h,_⟩)
  · exact l h
  · exact h.2 (.inr (r _))

variable (em : ∀ p : Prop, Decidable p)
include em

lemma not_iff {p q : Prop} : (¬p ↔ q) ↔ ¬ (p ↔ q) := by
  let _ := em
  cases em p with
  | isTrue h => simp [h]
  | isFalse h => simp [h,Decidable.not_not]

lemma turn {x : Shoe A B} (h : ¬ paired e x) :
    (out e (tie e x) ↔ ¬out e x) ∧ (out e (flip x) ↔ ¬out e x) := by
  let _ := em
  have k := full_tie (e := e) x
  have j := flip_full (e := e) x
  cases em (full e x) with
  | isTrue l =>
    have r : ¬full e (tie e x) := fun r => h ⟨l,r⟩
    have f := out_false (x := tie e x) r (by rwa [twice])
    have g := out_false (x := flip x) (fun a => r (k.mpr a)) (j.mpr l)
    have z : out e x := .inl l
    exact ⟨⟨fun p => (f p).elim,fun a => (a z).elim⟩,⟨fun p => (g p).elim,fun a => (a z).elim⟩⟩
  | isFalse l =>
    cases em (full e (tie e x)) with
    | isTrue r =>
      have z := out_false l r
      exact ⟨⟨fun _ => z,fun _ => .inl r⟩,⟨fun _ => z,fun _ => .inl (k.mp r)⟩⟩
    | isFalse r =>
      obtain ⟨n,g⟩ := has_bottom em l r
      have gt : bottom e (tie e x) n := by
        unfold bottom wide
        rw [twice,or_comm,or_comm (a := depth e (tie e x) (n+1))]
        exact g
      constructor
      · rw [out_bottom gt,red_tie,out_bottom g]
        exact not_iff em
      · cases hx : x.2 with
        | false =>
          have f := (bottom_flip (e := e) (x := flip x) (by simp [flip,hx]) n).mpr
            (by rwa [flip_flip])
          rw [out_bottom f,red_flip,out_bottom g,even,iff_comm (a := red x),
            iff_comm (a := red x)]
          exact not_iff em
        | true =>
          cases n with
          | zero => exact (g.2 ((height hx 0).mpr (.inl trivial))).elim
          | succ n =>
            rw [out_bottom ((bottom_flip hx n).mp g),red_flip,out_bottom g,even]
            have t := not_iff em (p := even n) (q := red x)
            rw [iff_comm (a := ¬even n),iff_comm (a := even n)] at t
            rw [t,Decidable.not_not]


/-- Explicit terminating search, using accessibility directly. -/
def search (p : ℕ → Prop) (hp : ∃ n, p n) : {n // p n} :=
  let R := fun m k : ℕ => m = k+1 ∧ ¬p k
  have acc : Acc R 0 := by
    obtain ⟨n,hn⟩ := hp
    suffices ∀ m k : ℕ, k+m = n → Acc R k from this n 0 (Nat.zero_add n)
    intro m
    induction m with
    | zero =>
      intro k h
      exact .intro _ (fun _ e => (e.2 (by rw [← Nat.add_zero k,h]; exact hn)).elim)
    | succ m ih =>
      intro k h
      refine .intro _ fun a e => ih a ?_
      rw [e.1,Nat.add_right_comm]
      exact h
  Acc.rec (motive := fun _ _ => {n // p n}) (fun k _ ih =>
    @dite _ (p k) (em _) (fun hk => ⟨k,hk⟩) (fun hk => ih (k+1) ⟨rfl,hk⟩)) acc

def seek {x : Shoe A B} (h : paired e x) : {y // Match e x y} :=
  have ok : ∃ n : ℕ, Match e x (tie e ((step e)^[n] x)) := by
    obtain ⟨y,g,_⟩ := h.1 1
    obtain ⟨n,hn⟩ := g.1.length
    exact ⟨n,by rwa [hn,twice]⟩
  let n := search em _ ok
  ⟨_, n.property⟩

def pick (e : A × Bool ≃ B × Bool) (x : Shoe A B) : Shoe A B :=
  @ite _ (red x ↔ out e x) (em _) x (flip x)

lemma pick_spec (x : Shoe A B) (h : ¬paired e x) :
    (pick em e x).1 = x.1 ∧ ¬paired e (pick em e x) ∧
    (red (pick em e x) ↔ out e (pick em e x)) := by
  let _ := em
  unfold pick
  split
  · exact ⟨rfl,h,by assumption⟩
  · rename_i k
    refine ⟨rfl,fun w => h ((paired_flip x).mp w),?_⟩
    rw [red_flip,(turn em h).2,iff_comm,not_iff em,iff_comm (a := out e x)]
    exact k

lemma selected {x : Shoe A B} (h : ¬paired e x) (hx : red x ↔ out e x) :
    pick em e (x.1,true) = x := by
  let _ := em
  unfold pick
  have k : ¬(red (flip x) ↔ out e (flip x)) := by
    rw [red_flip,(turn em h).2,iff_comm,not_iff em,iff_comm (a := out e x)]
    exact fun f => f hx
  rcases x with ⟨a,i⟩
  cases i
  · split
    · rename_i f; exact (k f).elim
    · rfl
  · split
    · rfl
    · rename_i f; exact (f hx).elim


def mate (e : A × Bool ≃ B × Bool) (p : A ⊕ B) : A ⊕ B :=
  @dite _ (paired e (p,true)) (em _)
    (fun h => (seek em h).val.1)
    (fun _ => (tie e (pick em e (p,true))).1)

lemma from_match {p q : A ⊕ B} (h : paired e (p,true)) (g : Match e (p,true) (q,true)) :
    mate em e p = q := by
  unfold mate
  split
  · rename_i k; exact congrArg Prod.fst ((seek em k).property.unique g)
  · rename_i k; exact (k h).elim

lemma mate_spec (p : A ⊕ B) :
    ((mate em e p).isLeft = true ↔ ¬ p.isLeft = true) ∧
      mate em e (mate em e p) = p := by
  let _ := em
  cases em (paired e (p,true)) with
  | isTrue h =>
    obtain ⟨⟨q,j⟩,g⟩ := seek em h
    have ej : j = true := g.2
    subst j
    have hq := (paired_tie _).mp (g.1.paired_iff.mpr h)
    have r := g.1.same
    rw [red_tie] at r
    rw [from_match em h g]
    constructor
    · change red (q,true) ↔ ¬red (p,true)
      rw [← r, Decidable.not_not]
    · exact from_match em hq (g.rev rfl)
  | isFalse h =>
    unfold mate
    rw [dite_eq_right h]
    let x := pick em e (p,true)
    obtain ⟨hp,hx,sx⟩ := pick_spec em (p,true) h
    have hy : ¬ paired e (tie e x) := fun k => hx ((paired_tie _).mp k)
    have sy : red (tie e x) ↔ out e (tie e x) := by
      rw [red_tie,(turn em hx).1]
      exact not_congr sx
    have eq := selected em hy sy
    constructor
    · change red (tie e x) ↔ ¬p.isLeft = true
      rw [red_tie]
      exact not_congr (show red x ↔ p.isLeft = true by unfold red; rw [show x.1 = p from hp])
    · have no : ¬paired e ((tie e x).1,true) := by
        cases q : (tie e x).2
        · have f : ((tie e x).1,true) = flip (tie e x) := by simp [flip,q]
          rw [f,paired_flip]
          exact hy
        · rwa [← q,Prod.mk.eta]
      split
      · rename_i k
        exact (no k).elim
      · change (tie e (pick em e ((tie e x).1,true))).1 = p
        rw [eq,twice]
        exact hp


def forward (e : A × Bool ≃ B × Bool) (a : A) : {b : B // mate em e (.inl a) = .inr b} := by
  cases h : mate em e (.inl a) with
  | inr b => exact ⟨b,rfl⟩
  | inl x =>
    have g := (mate_spec em (e := e) (.inl a)).1
    rw [h] at g
    exact False.elim ((g.mp rfl) rfl)

def backward (e : A × Bool ≃ B × Bool) (b : B) : {a : A // mate em e (.inr b) = .inl a} := by
  cases h : mate em e (.inr b) with
  | inl a => exact ⟨a,rfl⟩
  | inr y =>
    have g := (mate_spec em (e := e) (.inr b)).1
    rw [h] at g
    exact False.elim (Bool.false_ne_true (g.mpr Bool.false_ne_true))

def half (e : A × Bool ≃ B × Bool) : A ≃ B where
  toFun a := (forward em e a).val
  invFun b := (backward em e b).val
  left_inv a := by
    apply Sum.inl.inj (β := B)
    rw [← (backward em e _).property,← (forward em e a).property]
    exact (mate_spec em _).2
  right_inv b := by
    apply Sum.inr.inj (α := A)
    rw [← (forward em e _).property,← (backward em e b).property]
    exact (mate_spec em _).2

/- The sole logical input is informative excluded middle. All searches are on
ℕ along the given strings. No representative of a row or ring is selected. -/
theorem certificate (e : A × Bool ≃ B × Bool) : Nonempty (A ≃ B) := ⟨half em e⟩

end Arche.Lessons.Astra.ClaimsChoice1.Half
