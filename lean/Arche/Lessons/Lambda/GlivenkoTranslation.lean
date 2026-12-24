import Mathlib
import Arche.Lessons.Lambda.Kripke

namespace Arche.Lessons.Lambda.GlivenkoTranslation
open Kripke F

def holds (v : ℕ → Prop) : F → Prop
 | p n => v n
 | bot => False
 | conj a b => holds v a ∧ holds v b
 | disj a b => holds v a ∨ holds v b
 | imp a b => holds v a → holds v b


variable {g : Set F} {a b : F}
def em (x) := disj x (neg x)
lemma here : D (insert a g) a := .hyp (Set.mem_insert ..)
lemma wk (d : D g a) : D (insert b g) a := d.weaken (Set.subset_insert ..)

lemma nnem (x) : D g (neg (neg (em x))) := by
 apply D.intro
 have h : D (insert (neg (em x)) g) (neg x) :=
   .intro (.mp (wk here) (.left here))
 exact .mp here (.right h)

lemma discharge (s : Finset F) (d : D (↑s ∪ g) bot)
 (h : ∀ x ∈ s, D g (neg (neg x))) : D g bot := by
 induction s using Finset.induction_on generalizing g with
 | empty => simpa using d
 | @insert x s _ i =>
   rw [Finset.coe_insert,Set.insert_union] at d
   apply i
   · exact .mp ((h x (by simp)).weaken Set.subset_union_right) (.intro d)
   · exact fun y m => h y (by simp [m])

lemma translate (s : Finset F) (d : D ↑s a)
 (h : ∀ x ∈ s, D g (neg (neg x))) : D g (neg (neg a)) := by
 apply D.intro
 apply discharge s
 · exact .mp (here.weaken Set.subset_union_right) (d.weaken Set.subset_union_left)
 · exact fun x m => wk (h x m)

def vars : F → Finset ℕ
 | p n => {n}
 | bot => ∅
 | conj x y | disj x y | imp x y => vars x ∪ vars y

def signedF (v : ℕ → Prop) (x : F) (u : Set F) :=
 (holds v x ∧ D u x) ∨ (¬ holds v x ∧ D u (neg x))

lemma evaluate (v : ℕ → Prop) (x : F)
 (ctx : ∀ i ∈ vars x, signedF v (p i) g) : signedF v x g := by
 induction x with
 | p n => exact ctx n (by simp [vars])
 | bot => exact Or.inr ⟨id,.intro here⟩
 | conj x y i j =>
   rw [vars] at ctx
   rcases i (fun n m => ctx n (Finset.mem_union_left _ m)) with ⟨t,d⟩|⟨t,d⟩
   · rcases j (fun n m => ctx n (Finset.mem_union_right _ m)) with ⟨u,e⟩|⟨u,e⟩
     · exact Or.inl ⟨⟨t,u⟩,.pair d e⟩
     · exact Or.inr ⟨fun h => u h.2,.intro (.mp (wk e) (.snd here))⟩
   · exact Or.inr ⟨fun h => t h.1,.intro (.mp (wk d) (.fst here))⟩
 | disj x y i j =>
   rw [vars] at ctx
   rcases i (fun n m => ctx n (Finset.mem_union_left _ m)) with ⟨t,d⟩|⟨t,d⟩
   · exact Or.inl ⟨Or.inl t,.left d⟩
   rcases j (fun n m => ctx n (Finset.mem_union_right _ m)) with ⟨u,e⟩|⟨u,e⟩
   · exact Or.inl ⟨Or.inr u,.right e⟩
   exact Or.inr ⟨fun h => Or.elim h t u,.intro (.casesOnOr here
     (.mp (wk (wk d)) here) (.mp (wk (wk e)) here))⟩
 | imp x y i j =>
   rw [vars] at ctx
   rcases i (fun n m => ctx n (Finset.mem_union_left _ m)) with ⟨t,d⟩|⟨t,d⟩
   · rcases j (fun n m => ctx n (Finset.mem_union_right _ m)) with ⟨u,e⟩|⟨u,e⟩
     · exact Or.inl ⟨fun _ => u,.intro (wk e)⟩
     · exact Or.inr ⟨fun h => u (h t),.intro (.mp (wk e) (.mp here (wk d)))⟩
   · exact Or.inl ⟨fun z => (t z).elim,.intro (.absurd (.mp (wk d) here))⟩

lemma splitAll (valid : ∀ v, holds v a) (s : Finset ℕ)
 (h : ∀ i ∈ s, D g (em (p i)))
 (fixed : ∀ i ∈ vars a, i ∉ s → D g (p i) ∨ D g (neg (p i))) : D g a := by
 induction s using Finset.induction_on generalizing g with
 | empty =>
   let v := fun i => D g (p i)
   have ctx : ∀ i ∈ vars a, signedF v (p i) g := by
     intro i m
     by_cases e : D g (p i)
     · exact Or.inl ⟨e,e⟩
     · exact Or.inr ⟨e,(fixed i m (by simp)).resolve_left e⟩
   exact ((evaluate v a ctx).resolve_right (fun k => k.1 (valid v))).2
 | @insert i s _ ih =>
   apply D.casesOnOr (h i (by simp))
   · apply ih (fun j m => wk (h j (by simp [m])))
     intro j m e
     by_cases q : j = i
     · subst j; exact Or.inl here
     exact (fixed j m (by simp [q,e])).imp wk wk
   · apply ih (fun j m => wk (h j (by simp [m])))
     intro j m e
     by_cases q : j = i
     · subst j; exact Or.inr here
     exact (fixed j m (by simp [q,e])).imp wk wk

lemma booleanSound (d : D g a) (v) (h : ∀ x ∈ g, holds v x) : holds v a := by
 induction d with
 | hyp m => exact h _ m
 | pair _ _ i j => exact ⟨i h,j h⟩
 | fst _ i => exact (i h).1
 | snd _ i => exact (i h).2
 | left _ i => exact Or.inl (i h)
 | right _ i => exact Or.inr (i h)
 | casesOnOr _ _ _ i j k =>
   rcases i h with l|r
   · exact j (Set.forall_mem_insert.mpr ⟨l,h⟩)
   · exact k (Set.forall_mem_insert.mpr ⟨r,h⟩)
 | intro _ i => exact fun m => i (Set.forall_mem_insert.mpr ⟨m,h⟩)
 | mp _ _ i j => exact i h (j h)
 | absurd _ i => exact False.elim (i h)

/-- logic.lambda.glivenko.proof-by-translation, finite case split and discharge. -/
theorem translation (x) : (∀ v, holds v x) ↔ D ∅ (neg (neg x)) := by
 constructor
 · intro h
   apply translate ((vars x).image (fun i => em (p i)))
   · exact splitAll h (vars x) (fun i m => .hyp (Finset.mem_image_of_mem _ m))
       (fun _ m e => (e m).elim)
   · intro z m
     obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
     exact nnem _
 · exact fun d v => not_not.mp (booleanSound d v (by simp))
end Arche.Lessons.Lambda.GlivenkoTranslation
