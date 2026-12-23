import Mathlib

namespace Arche.Lessons.Monads.PowerSets
open Set
variable {X Y : Type*}

/-- cat.monads.power-sets.proof. Direct image, singleton and union satisfy
functoriality, naturality and the three monad equations. -/
theorem laws (f : X → Y) {Z : Type*} (g : Y → Z) (x : X) (A : Set X)
    (B : Set (Set X)) (C : Set (Set (Set X))) :
    id '' A = A ∧ g '' (f '' A) = (g ∘ f) '' A ∧ f '' {x} = {f x} ∧
    f '' (⋃₀ B) = ⋃₀ ((fun S => f '' S) '' B) ∧
    ⋃₀ (sUnion '' C) = ⋃₀ (⋃₀ C) ∧
    ⋃₀ ((fun y => {y}) '' A) = A ∧ ⋃₀ {A} = A := by
  refine ⟨image_id _, image_image _ _ _, image_singleton, ?_, ?_, ?_, sUnion_singleton A⟩
  all_goals ext; simp only [mem_image, mem_sUnion]; aesop

structure Action (X : Type*) where
  a : Set X → X
  unit : ∀ x, a {x} = x
  mult : ∀ B, a (a '' B) = a (⋃₀ B)

@[ext] structure OrderSup (X : Type*) where
  le : X → X → Prop
  refl : ∀ x, le x x
  anti : ∀ {x y}, le x y → le y x → x = y
  trans : ∀ {x y z}, le x y → le y z → le x z
  sup : Set X → X
  upper : ∀ A x, x ∈ A → le x (sup A)
  least : ∀ A y, (∀ x ∈ A, le x y) → le (sup A) y

def action (o : OrderSup X) : Action X where
  a := o.sup
  unit x := o.anti (o.least _ _ (by simp [o.refl])) (o.upper _ _ (by simp))
  mult B := by
    apply o.anti
    · apply o.least
      rintro _ ⟨A,hA,rfl⟩
      exact o.least _ _ fun x hx => o.upper _ _ ⟨A,hA,hx⟩
    · apply o.least
      rintro x ⟨A,hA,hx⟩
      exact o.trans (o.upper A x hx) (o.upper _ _ ⟨A,hA,rfl⟩)

lemma combine (u : Action X) (A B : Set X) :
    u.a {u.a A, u.a B} = u.a (A ∪ B) := by
  simpa using u.mult {A,B}

def order (u : Action X) : OrderSup X where
  le x y := u.a {x,y} = y
  refl x := by simpa using u.unit x
  anti := by
    intro x y h k
    rw [pair_comm] at k
    exact k.symm.trans h
  trans := by
    intro x y z h k
    have e : u.a {u.a {x},u.a {y,z}} = u.a {u.a {x,y},u.a {z}} := by
      rw [combine, combine]
      congr 1
      ext; simp; tauto
    rw [u.unit, k, h, u.unit, k] at e
    exact e
  sup := u.a
  upper A x hx := by
    have e := combine u {x} A
    rwa [u.unit, singleton_union, insert_eq_of_mem hx] at e
  least A y h := by
    let B : Set (Set X) := insert {y} ((fun x => {x,y}) '' A)
    have cover : ⋃₀ B = A ∪ {y} := by
      ext x
      simp [B]
      aesop
    have vals : u.a '' B = {y} := by
      ext b
      constructor
      · rintro ⟨S, rfl | ⟨x,hx,rfl⟩, rfl⟩
        · exact u.unit _
        · exact h x hx
      · intro hb
        change b = y at hb
        subst b
        exact ⟨{y}, Or.inl rfl, u.unit y⟩
    have e := u.mult B
    rw [cover, vals, u.unit, ← combine, u.unit] at e
    exact e.symm

/-- cat.monads.power-sets.proof. Inverse assignments on structures over
each carrier and exactly the same maps, with unchanged composition and identities. -/
theorem correspondence :
    (∀ u : Action X, action (order u) = u) ∧
    (∀ o : OrderSup X, order (action o) = o) ∧
    ∀ (u : Action X) (v : Action Y) (f : X → Y),
      (∀ A, f (u.a A) = v.a (f '' A)) ↔
      (∀ A, f ((order u).sup A) = (order v).sup (f '' A)) := by
  refine ⟨fun _ => rfl, ?_, fun _ _ _ => Iff.rfl⟩
  intro o
  have eq : (order (action o)).le = o.le := by
    funext x y
    apply propext
    change o.sup {x,y} = y ↔ _
    constructor
    · intro e
      exact e ▸ o.upper {x,y} x (by simp)
    · intro h
      apply o.anti _ (o.upper _ _ (by simp))
      apply o.least
      simp [h, o.refl]
  exact OrderSup.ext eq rfl

/-- cat.monads.power-sets.proof. Monad laws and the carrierwise concrete isomorphism. -/
theorem certificate (f : X → Y) {Z : Type*} (g : Y → Z) (x : X) (A : Set X)
    (B : Set (Set X)) (C : Set (Set (Set X))) :
    (id '' A = A ∧ g '' (f '' A) = (g ∘ f) '' A ∧ f '' {x} = {f x} ∧
    f '' (⋃₀ B) = ⋃₀ ((fun S => f '' S) '' B) ∧
    ⋃₀ (sUnion '' C) = ⋃₀ (⋃₀ C) ∧
    ⋃₀ ((fun y => {y}) '' A) = A ∧ ⋃₀ {A} = A) ∧
    ((∀ u : Action X, action (order u) = u) ∧
    (∀ o : OrderSup X, order (action o) = o) ∧
    ∀ (u : Action X) (v : Action Y) (f : X → Y),
      (∀ A, f (u.a A) = v.a (f '' A)) ↔
      (∀ A, f ((order u).sup A) = (order v).sup (f '' A))) :=
  ⟨laws f g x A B C, correspondence⟩

