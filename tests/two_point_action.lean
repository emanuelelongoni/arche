import Arche

open CategoryTheory Arche.TwoPointAction

-- The two readings agree on each input, with the indicated order of multiplication.
example {G X : Type*} [Group G] [MulAction G X] (g h : G) (x : X) :
    (actionAsFunctor G X).map (arrow g) x = MulAction.toPermHom G X g x ∧
    (actionAsFunctor G X).map (𝟙 (SingleObj.star G)) x = x ∧
    (actionAsFunctor G X).map (arrow h ≫ arrow g) x =
      MulAction.toPermHom G X g (MulAction.toPermHom G X h x) :=
  translation g h x

-- Concrete inputs are the identity/press instructions, also used as off/on states.
example : (∀ x : Switch, x = 1 ∨ x = press) ∧ press ≠ 1 ∧ press * press = 1 ∧
    (∀ x : Switch, (1 : Switch) • x = x) ∧
    MulAction.toPermHom Switch Switch press 1 = press ∧
    MulAction.toPermHom Switch Switch press press = 1 ∧
    (∀ g h x : Switch, (g * h) • x = g • (h • x)) ∧
    (∀ x : Switch, (actionAsFunctor Switch Switch).map (arrow press ≫ arrow press) x = x) :=
  toggle

-- Doing nothing still works. The modified button violates composition.
example : (∀ x, stuck 1 x = x) ∧ (∀ x, stuck press x = press) ∧
    stuck (press * press) 1 = 1 ∧ stuck press (stuck press 1) = press ∧
    ¬ (∀ g h x, stuck (g * h) x = stuck g (stuck h x)) :=
  stuckFails

-- The two-state example alone cannot detect an order reversal.
-- First swap 0 and 1, then 1 and 2. The reverse order sends 0 to 1 instead.
example :
    let h := Equiv.swap (0 : Fin 3) 1
    let g := Equiv.swap (1 : Fin 3) 2
    let F := actionAsFunctor (Equiv.Perm (Fin 3)) (Fin 3)
    F.map (arrow h ≫ arrow g) (0 : Fin 3) = (2 : Fin 3) ∧
      F.map (arrow g ≫ arrow h) (0 : Fin 3) = (1 : Fin 3) := by
  intro h g F
  exact ⟨(translation g h (0 : Fin 3)).2.2, (translation h g (0 : Fin 3)).2.2⟩

-- Use TauCeti's covariant Yoneda bijection at this action, through the root import.
-- Evaluate the transformation for the starting state x on the press loop.
example (x : Switch) :
    let A := SingleObj.star Switch
    let e := Functor.CorepresentableBy.coyoneda (Opposite.op A)
    let F := actionAsFunctor Switch Switch
    ((e.natTransEquiv F).symm x).app A (arrow press) = MulAction.toPermHom Switch Switch press x := by
  intro A e F
  exact (e.natTransEquiv_symm_apply_app F x (c := A) (arrow press)).trans
    (translation press press x).1

/-- info: 'Arche.TwoPointAction.translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.TwoPointAction.translation

/-- info: 'Arche.TwoPointAction.toggle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.TwoPointAction.toggle

/-- info: 'Arche.TwoPointAction.stuckFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.TwoPointAction.stuckFails
