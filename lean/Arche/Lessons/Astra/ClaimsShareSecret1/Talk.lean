import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsShareSecret1.Talk

variable {A B M Y : Type*}

/-- The public history selects the speaker. That speaker can either
stop or say a sentence, using their own private row. -/
abbrev Rule (A B M : Type*) := List M → (A → Option M) ⊕ (B → Option M)

def nextWord (r : Rule A B M) (a : A) (b : B) (h : List M) :=
  (r h).elim (fun f => f a) (fun f => f b)

def complete (r : Rule A B M) (a : A) (b : B) (h : List M) : List M → Prop
  | [] => nextWord r a b h = none
  | m :: ms => nextWord r a b h = some m ∧ complete r a b (h ++ [m]) ms

lemma rectangle {r : Rule A B M} {a a' : A} {b b' : B} {h t : List M}
    (u : complete r a b h t) (v : complete r a' b' h t) : complete r a b' h t := by
  have step (h : List M) (m : Option M) (ha : nextWord r a b h = m)
      (hb : nextWord r a' b' h = m) : nextWord r a b' h = m := by
    unfold nextWord at *
    cases e : r h <;> simp_all
  induction t generalizing h with
  | nil => exact step h none u v
  | cons m ms ih =>
    rw [complete] at u v ⊢
    exact ⟨step h _ u.1 v.1,ih u.2 v.2⟩

/-- Independence is used at support level: all pairs of possible
private rows are allowed. Agreement is pointwise on completed runs. -/
theorem nothing_from_nothing (r : Rule A B M) (left : A → List M → Y)
    (right : B → List M → Y)
    (agree : ∀ a b t, complete r a b [] t → left a t = right b t) :
    ∀ t a b a' b', complete r a b [] t → complete r a' b' [] t →
      left a t = left a' t ∧ right b t = right b' t := by
  intro t a b a' b' u v
  have cross := agree _ _ _ (rectangle u v)
  exact ⟨cross.trans (agree _ _ _ v).symm,(agree _ _ _ u).symm.trans cross⟩

end Arche.Lessons.Astra.ClaimsShareSecret1.Talk
