import Mathlib
namespace Arche.Lessons.Lambda.Terms

inductive T where
  | v (i : ℕ)
  | ap (p q : T)
  | lam (p : T)
  deriving DecidableEq
open T

def cons {α : Type} (x : α) (s : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => s i

def up (r : ℕ → ℕ) := cons 0 (Nat.succ ∘ r)
def ren (r : ℕ → ℕ) : T → T
  | v i => v (r i)
  | ap p q => ap (ren r p) (ren r q)
  | lam p => lam (ren (up r) p)

def liftS (s : ℕ → T) := cons (v 0) (ren Nat.succ ∘ s)
def sub (s : ℕ → T) : T → T
  | v i => s i
  | ap p q => ap (sub s p) (sub s q)
  | lam p => lam (sub (liftS s) p)

abbrev inst (p q : T) := sub (cons q v) p

variable (p q : T) (r t : ℕ → ℕ) (s u : ℕ → T)
theorem rr : ren r (ren t p) = ren (r ∘ t) p := by
  induction p generalizing r t with
  | v => rfl
  | ap _ _ a b => simp [ren,a,b]
  | lam _ a =>
    have e : up r ∘ up t = up (r ∘ t) := by funext i; cases i <;> rfl
    simp [ren,a,e]

theorem sr : sub s (ren r p) = sub (s ∘ r) p := by
  induction p generalizing r s with
  | v => rfl
  | ap _ _ a b => simp [ren,sub,a,b]
  | lam _ a =>
    have e : liftS s ∘ up r = liftS (s ∘ r) := by funext i; cases i <;> rfl
    simp [ren,sub,a,e]

theorem rs : ren r (sub s p) = sub (ren r ∘ s) p := by
  induction p generalizing r s with
  | v => rfl
  | ap _ _ a b => simp [ren,sub,a,b]
  | lam _ a =>
    have e : ren (up r) ∘ liftS s = liftS (ren r ∘ s) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change ren _ (ren _ (s i)) = ren _ (ren r (s i))
        rw [rr,rr]; rfl
    simp [ren,sub,a,e]

theorem ss : sub s (sub u p) = sub (sub s ∘ u) p := by
  induction p generalizing s u with
  | v => rfl
  | ap _ _ a b => simp [sub,a,b]
  | lam _ a =>
    have e : sub (liftS s) ∘ liftS u = liftS (sub s ∘ u) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change sub _ (ren _ (u i)) = ren _ (sub s (u i))
        rw [sr,rs]; rfl
    simp [sub,a,e]

@[simp] theorem sid : sub v p = p := by
  have e : liftS v = v := by funext i; cases i <;> rfl
  induction p <;> simp_all [sub]

@[simp] theorem cancel : inst (ren Nat.succ p) q = p := by
  rw [inst,sr]; exact sid p

theorem plug : inst (sub (liftS s) p) q = sub (cons q s) p := by
  rw [inst,ss]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact cancel (s i) q

theorem si : sub s (inst p q) = inst (sub (liftS s) p) (sub s q) := by
  rw [plug,inst,ss]
  congr 1
  funext i; cases i <;> rfl

theorem ri : ren r (inst p q) = inst (ren (up r) p) (ren r q) := by
  unfold inst
  rw [rs,sr]
  congr 1
  funext i; cases i <;> rfl

inductive Step : T → T → Prop
  | beta (p q : T) : Step (ap (lam p) q) (inst p q)
  | left {a b c} : Step a b → Step (ap a c) (ap b c)
  | right {a b c} : Step a b → Step (ap c a) (ap c b)
  | abs {a b} : Step a b → Step (lam a) (lam b)

abbrev Red := Relation.ReflTransGen Step
abbrev EqB := Relation.EqvGen Step
def Normal (a : T) := ∀ ⦃b⦄, ¬ Step a b
def Closed (a : T) := ∀ σ, sub σ a = a

variable {a b c d : T}
theorem beta : EqB (ap (lam p) q) (inst p q) := .rel _ _ (.beta _ _)
theorem mapB (f : T → T) (h : ∀ {x y}, Step x y → Step (f x) (f y))
    (e : EqB a b) : EqB (f a) (f b) := by
  induction e with
  | rel _ _ g => exact .rel _ _ (h g)
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

theorem appB (e : EqB a b) (g : EqB c d) : EqB (ap a c) (ap b d) :=
  .trans _ _ _ (mapB (ap · c) Step.left e) (mapB (ap b) Step.right g)
theorem absB (e : EqB a b) : EqB (lam a) (lam b) := mapB lam Step.abs e

theorem substStep (h : Step a b) : Step (sub s a) (sub s b) := by
  induction h generalizing s with
  | beta => rw [si]; exact .beta _ _
  | left _ i => exact .left (i _)
  | right _ i => exact .right (i _)
  | abs _ i => exact .abs (i _)

theorem varN (i : ℕ) : Normal (v i) := by intro b h; cases h
theorem lamN (h : Normal a) : Normal (lam a) := by
  intro b g; cases g with | abs g => exact h g

-- Church encodings shared by arithmetic and computability.
def it (f x : T) : ℕ → T
  | 0 => x
  | n+1 => ap f (it f x n)
def num (n : ℕ) := lam (lam (it (v 1) (v 0) n))
def power (f : T) (n : ℕ) := lam (it (ren Nat.succ f) (v 0) n)

@[simp] theorem subIt (s f x n) : sub s (it f x n) = it (sub s f) (sub s x) n := by
  induction n <;> simp_all [it,sub]
@[simp] theorem renIt (r f x n) : ren r (it f x n) = it (ren r f) (ren r x) n := by
  induction n <;> simp_all [it,ren]
@[simp] theorem closedNum (n s) : sub s (num n) = num n := by
  simp only [num,sub,subIt]; rfl
@[simp] theorem renNum (n r) : ren r (num n) = num n := by
  simp only [num,ren,renIt]; rfl
theorem normalNum (n) : Normal (num n) := by
  apply lamN; apply lamN
  induction n with
  | zero => exact varN _
  | succ n i =>
    rw [it]
    intro b g
    cases g with
    | left e => cases e
    | right e => exact i e

theorem firstNum (n f) : EqB (ap (num n) f) (power f n) := by
  have g := beta (lam (it (v 1) (v 0) n)) f
  simp only [inst,sub,subIt] at g
  exact g

theorem runPower (f n x) : EqB (ap (power f n) x) (it f x n) := by
  have g := beta (it (ren Nat.succ f) (v 0) n) x
  simp only [inst,subIt,sub,sr,show cons x v ∘ Nat.succ = v from rfl,sid] at g
  exact g

theorem runNum (n f x) : EqB (ap (ap (num n) f) x) (it f x n) :=
  .trans _ _ _ (appB (firstNum n f) (.refl x)) (runPower f n x)

def S := lam (lam (lam (ap (v 1) (ap (ap (v 2) (v 1)) (v 0)))))
def fstT := lam (lam (v 1))
def sndT := lam (lam (v 0))
def pair (a b : T) := lam (ap (ap (v 0) (ren Nat.succ a)) (ren Nat.succ b))
def Z := lam (lam (lam (ap (ap (v 2) (lam (v 1))) (v 1))))

end Arche.Lessons.Lambda.Terms
