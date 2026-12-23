import Mathlib
import Arche.Lessons.Lambda.Terms

namespace Arche.Lessons.Lambda.ChurchRosser
open Terms Terms.T

inductive Par : T → T → Prop
  | var (i) : Par (v i) (v i)
  | abs {a b} : Par a b → Par (lam a) (lam b)
  | app {a b c d} : Par a b → Par c d → Par (ap a c) (ap b d)
  | root {a b c d} : Par a b → Par c d → Par (ap (lam a) c) (inst b d)

variable {a b c d : T}
theorem same (x : T) : Par x x := by
  induction x with
  | v i => exact .var i
  | lam _ i => exact .abs i
  | ap _ _ i j => exact .app i j

theorem renameP (h : Par a b) (r : ℕ → ℕ) : Par (ren r a) (ren r b) := by
  induction h generalizing r with
  | var => exact .var _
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
  | abs _ i => exact .abs (i (lift g))
  | app _ _ i j => exact .app (i g) (j g)
  | root _ _ i j => rw [si]; exact .root (i (lift g)) (j g)

def dev : T → T
  | v i => v i
  | lam x => lam (dev x)
  | ap (lam x) y => inst (dev x) (dev y)
  | ap x y => ap (dev x) (dev y)

theorem triangle (h : Par a b) : Par b (dev a) := by
  induction a generalizing b with
  | v => cases h; exact .var _
  | lam _ i => cases h with | abs g => exact .abs (i g)
  | ap x y i j =>
    cases h with
    | app g k =>
      cases x with
      | v => exact .app (i g) (j k)
      | ap => exact .app (i g) (j k)
      | lam =>
        cases g with
        | abs g =>
          have l := i (.abs g)
          rw [dev] at l
          cases l with | abs z => exact .root z (j k)
    | root g k =>
      have l := i (.abs g)
      rw [dev] at l
      cases l with
      | abs z =>
        rw [dev]
        apply subP z
        intro n
        cases n with
        | zero => exact j k
        | succ => exact .var _

abbrev Many := Relation.ReflTransGen Par
theorem single (h : Step a b) : Par a b := by
  induction h with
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
  | var => exact .refl
  | abs _ i => exact liftRed lam Step.abs i
  | app _ _ i j => exact (liftRed (ap · _) Step.left i).trans (liftRed (ap _) Step.right j)
  | root _ _ i j =>
    exact .tail ((liftRed (ap · _) Step.left (liftRed lam Step.abs i)).trans
      (liftRed (ap _) Step.right j)) (.beta _ _)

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

theorem joinB (h : EqB a b) : ∃ z, Red a z ∧ Red b z := by
  induction h with
  | rel _ _ g => exact ⟨_,.single g,.refl⟩
  | refl => exact ⟨_,.refl,.refl⟩
  | symm _ _ _ i => obtain ⟨_,l,r⟩ := i; exact ⟨_,r,l⟩
  | trans _ _ _ _ _ i j =>
    obtain ⟨_,l,r⟩ := i
    obtain ⟨_,u,w⟩ := j
    obtain ⟨_,s,t⟩ := confluent r u
    exact ⟨_,l.trans s,w.trans t⟩

theorem stop (n : Normal a) (h : Red a b) : a = b := by
  induction h with
  | refl => rfl
  | tail _ k i => subst_vars; exact (n k).elim

theorem uniqueB (h : EqB a b) (n : Normal a) (m : Normal b) : a = b := by
  obtain ⟨_,l,r⟩ := joinB h
  exact (stop n l).trans (stop m r).symm

/-- logic.lambda.church-rosser.proof, confluence, joining conversions and uniqueness. -/
theorem churchRosser :
    (∀ x y z, Red x y → Red x z → ∃ w, Red y w ∧ Red z w) ∧
    (∀ x y, EqB x y → ∃ w, Red x w ∧ Red y w) ∧
    (∀ x y z, EqB x y → EqB x z → Normal y → Normal z → y = z) :=
  ⟨fun _ _ _ => confluent, fun _ _ => joinB,
    fun _ _ _ h g => uniqueB (.trans _ _ _ (.symm _ _ h) g)⟩
/-- logic.lambda.church-rosser.proof, the consistency example. -/
theorem distinct : ¬ EqB fstT sndT := by
  intro h
  cases uniqueB h (lamN (lamN (varN 1))) (lamN (lamN (varN 0)))

end Arche.Lessons.Lambda.ChurchRosser
