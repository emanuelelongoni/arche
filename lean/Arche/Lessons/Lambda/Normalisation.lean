import Mathlib
import Arche.Lessons.Lambda.Terms
import Arche.Lessons.Lambda.SimpleTypes
import Arche.Lessons.Lambda.ChurchRosser

namespace Arche.Lessons.Lambda.Normalisation
open Terms Terms.T SimpleTypes ChurchRosser

inductive SN : T → Prop
  | intro {x} : (∀ y, Step x y → SN y) → SN x

def Good : Ty → T → Prop
  | .base _, x => SN x
  | .arr A B, x => ∀ y, Good A y → Good B (ap x y)

def Neutral (x : T) := ∀ p, x ≠ lam p
structure Laws (A : Ty) : Prop where
  finite : ∀ {x}, Good A x → SN x
  stable : ∀ {x y}, Good A x → Step x y → Good A y
  expand : ∀ {x}, Neutral x → (∀ y, Step x y → Good A y) → Good A x

theorem reflectSN (f : T → T) (maps : ∀ {x y}, Step x y → Step (f x) (f y))
    {x} (h : SN (f x)) : SN x := by
  generalize e : f x = z at h
  induction h generalizing x with
  | intro _ i =>
    subst_vars
    exact .intro fun y g => i _ (maps g) rfl

theorem variableGood {A} (l : Laws A) (i) : Good A (v i) :=
  l.expand (fun _ e => by cases e) (fun _ h => by cases h)

theorem laws (A) : Laws A := by
  induction A with
  | base =>
    constructor
    · exact fun h => h
    · intro x y g h
      rw [Good] at g
      cases g with | intro k => exact k y h
    · exact fun _ g => SN.intro g
  | arr A B a b =>
    constructor
    · intro x g
      rw [Good] at g
      exact reflectSN (ap · (v 0)) Step.left (b.finite (g _ (variableGood a 0)))
    · intro x y g h
      rw [Good] at *
      exact fun z k => b.stable (g z k) (.left h)
    · intro x n g
      rw [Good]
      intro y k
      have sy := a.finite k
      induction sy with
      | intro _ i =>
        apply b.expand (fun _ e => by cases e)
        intro z h
        cases h with
        | beta => exact (n _ rfl).elim
        | left e =>
          have l := g _ e
          rw [Good] at l
          exact l _ k
        | right e => exact i _ e (a.stable k e)

theorem abstraction {A B p} (h : ∀ y, Good A y → Good B (inst p y)) :
    Good (.arr A B) (lam p) := by
  have sp := reflectSN (sub (cons (v 0) v)) (substStep _)
    ((laws B).finite (h _ (variableGood (laws A) 0)))
  rw [Good]
  induction sp with
  | intro _ i =>
    intro y k
    have sy := (laws A).finite k
    induction sy with
    | intro _ j =>
      apply (laws B).expand (fun _ e => by cases e)
      intro z e
      cases e with
      | beta => exact h _ k
      | left l =>
        cases l with
        | abs g =>
          exact i _ g (fun w u => (laws B).stable (h w u) (substStep _ g)) _ k
      | right g => exact j _ g ((laws A).stable k g)

theorem fundamental {Γ p A} (h : Has Γ p A) (s : ℕ → T)
    (ok : ∀ i X, Γ[i]? = some X → Good X (s i)) : Good A (sub s p) := by
  induction h generalizing s with
  | var e => exact ok _ _ e
  | app _ _ i j =>
    have g := i s ok
    rw [Good] at g
    exact g _ (j s ok)
  | abs _ i =>
    rw [sub]
    apply abstraction
    intro y k
    rw [plug]
    apply i
    intro n X e
    cases n with
    | zero => simp at e; subst X; exact k
    | succ n => exact ok n X e

theorem terminates {x} (h : SN x) :
    ¬ ∃ f : ℕ → T, f 0 = x ∧ ∀ i, Step (f i) (f (i+1)) := by
  induction h with
  | intro _ i =>
    rintro ⟨f,rfl,g⟩
    exact i _ (g 0) ⟨fun n => f (n+1),rfl,fun n => g (n+1)⟩

theorem reaches {x} (h : SN x) : ∃ y, Red x y ∧ Normal y := by
  induction h with
  | @intro x _ i =>
    by_cases n : Normal x
    · exact ⟨_,.refl,n⟩
    unfold Terms.Normal at n
    push Not at n
    obtain ⟨y,g⟩ := n
    obtain ⟨_,r,m⟩ := i y g
    exact ⟨_,.head g r,m⟩

/-- logic.lambda.normalisation.proof, strong normalisation and a unique normal form. -/
theorem normalisation {Γ p A} (h : Has Γ p A) :
    (¬ ∃ f : ℕ → T, f 0 = p ∧ ∀ i, Step (f i) (f (i+1))) ∧
    ∃! y, Red p y ∧ Normal y := by
  have g := fundamental h v (fun i X _ => variableGood (laws X) i)
  rw [sid] at g
  have s := (laws A).finite g
  obtain ⟨y,r,n⟩ := reaches s
  refine ⟨terminates s,y,⟨r,n⟩,?_⟩
  rintro z ⟨k,m⟩
  obtain ⟨_,u,w⟩ := confluent k r
  exact (stop m u).trans (stop n w).symm
end Arche.Lessons.Lambda.Normalisation
