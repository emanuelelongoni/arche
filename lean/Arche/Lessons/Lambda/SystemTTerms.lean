import Mathlib

/-! The terms of Gödel's system T with their types as annotations, reduction, and the theorem of
Church and Rosser by parallel steps. Used by SystemTMachine and SystemT. -/

namespace Arche.Lessons.Lambda.SystemTTerms

/-- The simple types over N. -/
inductive Ty where
  | N
  | arr : Ty → Ty → Ty
  deriving DecidableEq
infixr:60 " ⟹ " => Ty.arr

/-- Terms with de Bruijn indices, with the constants 0, s and R_A for each type A. -/
inductive T where
  | v (i : ℕ)
  | ap (p q : T)
  | lam (A : Ty) (p : T)
  | zero | succ
  | recu (A : Ty)
  deriving DecidableEq
open T

def cons {α : Type} (x : α) (s : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => s i

def up (r : ℕ → ℕ) := cons 0 (Nat.succ ∘ r)
def ren (r : ℕ → ℕ) : T → T
  | zero => zero
  | succ => succ
  | recu A => recu A
  | v i => v (r i)
  | ap p q => ap (ren r p) (ren r q)
  | lam A p => lam A (ren (up r) p)

def liftS (s : ℕ → T) := cons (v 0) (ren Nat.succ ∘ s)
def sub (s : ℕ → T) : T → T
  | zero => zero
  | succ => succ
  | recu A => recu A
  | v i => s i
  | ap p q => ap (sub s p) (sub s q)
  | lam A p => lam A (sub (liftS s) p)

abbrev inst (p q : T) := sub (cons q v) p

variable (p q : T) (r t : ℕ → ℕ) (s u : ℕ → T)
theorem rr : ren r (ren t p) = ren (r ∘ t) p := by
  induction p generalizing r t with
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [ren,a,b]
  | lam _ _ a =>
    have e : up r ∘ up t = up (r ∘ t) := by funext i; cases i <;> rfl
    simp [ren,a,e]

theorem sr : sub s (ren r p) = sub (s ∘ r) p := by
  induction p generalizing r s with
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [ren,sub,a,b]
  | lam _ _ a =>
    have e : liftS s ∘ up r = liftS (s ∘ r) := by funext i; cases i <;> rfl
    simp [ren,sub,a,e]

theorem rs : ren r (sub s p) = sub (ren r ∘ s) p := by
  induction p generalizing r s with
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [ren,sub,a,b]
  | lam _ _ a =>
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
  | zero | succ | recu | v => rfl
  | ap _ _ a b => simp [sub,a,b]
  | lam _ _ a =>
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

abbrev R (A : Ty) (m f n : T) := ap (ap (ap (recu A) m) f) n
abbrev S := ap succ
def num : ℕ → T
 | 0 => zero
 | n+1 => S (num n)

inductive Step : T → T → Prop
  | rz (A m f) : Step (R A m f zero) m
  | rsu (A m f n) : Step (R A m f (S n)) (ap (ap f n) (R A m f n))
  | beta (A) (p q : T) : Step (ap (lam A p) q) (inst p q)
  | left {a b c} : Step a b → Step (ap a c) (ap b c)
  | right {a b c} : Step a b → Step (ap c a) (ap c b)
  | abs {A a b} : Step a b → Step (lam A a) (lam A b)

abbrev Red := Relation.ReflTransGen Step
 

inductive Par : T → T → Prop
  | z : Par zero zero
  | s : Par succ succ
  | rc {A} : Par (recu A) (recu A)
  | rz {A a b c d} : Par a b → Par c d → Par (R A a c zero) b
  | rsu {A a b c d e f} : Par a b → Par c d → Par e f →
      Par (R A a c (S e)) (ap (ap d f) (R A b d f))
  | var (i) : Par (v i) (v i)
  | abs {A a b} : Par a b → Par (lam A a) (lam A b)
  | app {a b c d} : Par a b → Par c d → Par (ap a c) (ap b d)
  | root {A a b c d} : Par a b → Par c d → Par (ap (lam A a) c) (inst b d)

variable {a b c d : T}
theorem same (x : T) : Par x x := by
  induction x with
  | zero => exact .z
  | succ => exact .s
  | recu _ => exact .rc
  | v i => exact .var i
  | lam _ _ i => exact .abs i
  | ap _ _ i j => exact .app i j

theorem renameP (h : Par a b) (r : ℕ → ℕ) : Par (ren r a) (ren r b) := by
  induction h generalizing r with
  | var => exact .var _
  | z => exact .z
  | s => exact .s
  | rc => exact .rc
  | rz _ _ i j => exact .rz (i _) (j _)
  | rsu _ _ _ i j k => exact .rsu (i _) (j _) (k _)
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | root _ _ i j => rw [ri]; exact .root (i _) (j _)

theorem subP (h : Par a b) {s t : ℕ → T} (g : ∀ i, Par (s i) (t i)) :
    Par (sub s a) (sub t b) := by
  have lift : ∀ {u w : ℕ → T}, (∀ i, Par (u i) (w i)) → ∀ i, Par (liftS u i) (liftS w i) := by
    intro u w l i
    cases i with
    | zero => exact .var _
    | succ i => exact renameP (l i) Nat.succ
  induction h generalizing s t with
  | var i => exact g i
  | z => exact .z
  | s => exact .s
  | rc => exact .rc
  | rz _ _ i j => exact .rz (i g) (j g)
  | rsu _ _ _ i j k => exact .rsu (i g) (j g) (k g)
  | abs _ i => exact .abs (i (lift g))
  | app _ _ i j => exact .app (i g) (j g)
  | root _ _ i j => rw [si]; exact .root (i (lift g)) (j g)

def dev : T → T
  | zero => zero
  | succ => succ
  | recu A => recu A
  | ap (ap (ap (recu _) m) _) zero => dev m
  | ap (ap (ap (recu A) m) f) (ap succ n) =>
    ap (ap (dev f) (dev n)) (R A (dev m) (dev f) (dev n))
  | v i => v i
  | lam A x => lam A (dev x)
  | ap (lam _ x) y => inst (dev x) (dev y)
  | ap x y => ap (dev x) (dev y)

theorem triangle (h : Par a b) : Par b (dev a) := by
  induction a generalizing b with
  | zero => cases h; exact .z
  | succ => cases h; exact .s
  | recu => cases h; exact .rc
  | v => cases h; exact .var _
  | lam _ _ i => cases h with | abs g => exact .abs (i g)
  | ap x y i j =>
    cases h with
    | app g k =>
      cases x with
      | v | zero | succ | recu => exact .app (i g) (j k)
      | ap l f =>
        cases l with
        | ap r m =>
          cases r with
          | recu =>
            have u := i g
            change Par _ (ap (ap (recu _) (dev m)) (dev f)) at u
            cases g with
            | app g1 g2 =>
              cases g1 with
              | app g0 gm =>
                cases g0
                cases u with
                | app u1 uf =>
                  cases u1 with
                  | app _ um =>
                    cases y with
                    | zero => cases k; exact .rz um uf
                    | ap r n =>
                      cases r with
                      | succ =>
                        have l := j k
                        cases k with
                        | app k1 _ =>
                          cases k1
                          change Par _ (S (dev n)) at l
                          cases l with | app _ un => exact .rsu um uf un
                      | _ => exact .app (.app (.app .rc um) uf) (j k)
                    | _ => exact .app (.app (.app .rc um) uf) (j k)
          | _ => exact .app (i g) (j k)
        | _ => exact .app (i g) (j k)
      | lam =>
        cases g with
        | abs g =>
          have l := i (.abs g)
          rw [dev] at l
          cases l with | abs hz => exact .root hz (j k)
    | rz g k =>
      have u := i (.app (.app .rc g) k)
      cases u with | app l _ => cases l with | app _ um => exact um
    | rsu g k e =>
      have u := i (.app (.app .rc g) k)
      have v' := j (.app .s e)
      cases u with
      | app l uf =>
        cases l with
        | app _ um =>
          cases v' with
          | app _ un => exact .app (.app uf un) (.app (.app (.app .rc um) uf) un)
    | root g k =>
      have l := i (.abs g)
      rw [dev] at l
      cases l with
      | abs hz =>
        rw [dev]
        apply subP hz
        intro n
        cases n with
        | zero => exact j k
        | succ => exact .var _

abbrev Many := Relation.ReflTransGen Par
theorem single (h : Step a b) : Par a b := by
  induction h with
  | rz => exact .rz (same _) (same _)
  | rsu => exact .rsu (same _) (same _) (same _)
  | beta => exact .root (same _) (same _)
  | left _ i => exact .app i (same _)
  | right _ i => exact .app (same _) i
  | abs _ i => exact .abs i

theorem liftRed (f : T → T) (g : ∀ {x y}, Step x y → Step (f x) (f y))
    (h : Red a b) : Red (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ e i => exact .tail i (g e)

theorem expandP (h : Par a b) : Red a b := by
  induction h with
  | z | s | rc | var => exact .refl
  | rz _ _ i j =>
    exact .tail (liftRed (ap · _) Step.left ((liftRed (ap · _) Step.left
      (liftRed (ap (recu _)) Step.right i)).trans (liftRed (ap _) Step.right j))) (.rz ..)
  | rsu _ _ _ i j k =>
    exact .tail ((liftRed (ap · _) Step.left ((liftRed (ap · _) Step.left
      (liftRed (ap (recu _)) Step.right i)).trans (liftRed (ap _) Step.right j))).trans
      (liftRed (ap _) Step.right (liftRed S Step.right k))) (.rsu ..)
  | abs _ i => exact liftRed (lam _) Step.abs i
  | app _ _ i j => exact (liftRed (ap · _) Step.left i).trans (liftRed (ap _) Step.right j)
  | root _ _ i j =>
    exact .tail ((liftRed (ap · _) Step.left (liftRed (lam _) Step.abs i)).trans
      (liftRed (ap _) Step.right j)) (.beta _ _ _)

theorem sequences : Red a b ↔ Many a b := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | tail _ g i => first | exact .tail i (single g) | exact i.trans (expandP g)

theorem strip (h : Many a b) (g : Par a c) : ∃ z, Par b z ∧ Many c z := by
  induction h with
  | refl => exact ⟨_,g,.refl⟩
  | tail _ k i =>
    obtain ⟨_,l,r⟩ := i
    exact ⟨_,triangle k,.tail r (triangle l)⟩

theorem rectangle (h : Many a b) (g : Many a c) : ∃ z, Many b z ∧ Many c z := by
  induction g with
  | refl => exact ⟨_,.refl,h⟩
  | tail _ k i =>
    obtain ⟨_,l,r⟩ := i
    obtain ⟨_,u,w⟩ := strip r k
    exact ⟨_,.tail l u,w⟩

theorem confluent (h : Red a b) (g : Red a c) : ∃ z, Red b z ∧ Red c z := by
  simp only [sequences] at *
  exact rectangle h g

/-- Complete steps overtake every reduction. -/
theorem overtake (h : Many a b) : ∃ j, Many b (dev^[j] a) := by
  induction h with
  | refl => exact ⟨0,.refl⟩
  | tail _ g i =>
    obtain ⟨j,l⟩ := i
    obtain ⟨z,u,w⟩ := strip l g
    exact ⟨j+1,by rw [Function.iterate_succ_apply']; exact .tail w (triangle u)⟩

theorem devRed (x : T) (j : ℕ) : Red x (dev^[j] x) := by
  induction j with
  | zero => exact .refl
  | succ j i => rw [Function.iterate_succ_apply']; exact i.trans (expandP (triangle (same _)))

theorem stopNum (n) {x} (e : Step (num n) x) : False := by
  induction n generalizing x with
  | zero => cases e
  | succ n i =>
    cases e with
    | left h => cases h
    | right h => exact i h

theorem fixedNum (n) {x} (h : Red (num n) x) : num n = x := by
  induction h with
  | refl => rfl
  | tail _ e i => subst_vars; exact (stopNum n e).elim

theorem numInj : Function.Injective num := by
  intro n m h
  induction n generalizing m with
  | zero => cases m <;> simp_all [num,S]
  | succ n i =>
    cases m with
    | zero => cases h
    | succ m => exact congrArg Nat.succ (i (T.ap.inj h).2)

/-- A term can be reduced to at most one number. -/
theorem oneNum {x n m} (h : Red x (num n)) (g : Red x (num m)) : n = m := by
  obtain ⟨_,u,w⟩ := confluent h g
  exact numInj ((fixedNum n u).trans (fixedNum m w).symm)

end Arche.Lessons.Lambda.SystemTTerms
