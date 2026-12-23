import Mathlib

namespace Arche.Lessons.Games.Zermelo

structure Game (X : Type*) where
  move : Bool → X → X → Prop
  ends : WellFounded (fun y x => ∃ a, move a y x)
  final : Bool → X → Bool

variable {X : Type*} (G : Game X)

-- A region together with a positional policy. Closure checks every possible reply.
def Wins (p a : Bool) (x : X) : Prop :=
  ∃ (R : Bool → X → Prop) (s : X → X), R a x ∧
    ∀ b y, R b y →
      ((¬ ∃ z, G.move b z y) → G.final b y = p) ∧
      (b = p → (∃ z, G.move b z y) → G.move b (s y) y ∧ R (!b) (s y)) ∧
      (b ≠ p → ∀ z, G.move b z y → R (!b) z)

lemma unique (x : X) (a p q : Bool) (u : Wins G p a x) (v : Wins G q a x) : p = q := by
  obtain ⟨R,s,r,S⟩ := u
  obtain ⟨T,t,h,U⟩ := v
  by_contra ne
  induction x using G.ends.induction generalizing a with
  | h x ih =>
    obtain ⟨f,g,k⟩ := S a x r
    obtain ⟨l,m,n⟩ := U a x h
    by_cases e : ∃ z, G.move a z x
    · by_cases d : a = p
      · obtain ⟨i,j⟩ := g d e
        exact ih _ ⟨a,i⟩ _ j (n (d.symm ▸ ne) _ i)
      · have aq : a = q := by cases a <;> cases p <;> cases q <;> simp_all
        obtain ⟨i,j⟩ := m aq e
        exact ih _ ⟨a,i⟩ _ (k d _ i) j
    · exact ne ((f e).symm.trans (l e))

noncomputable def winner : X → Bool → Bool := by
  classical
  exact G.ends.fix fun x rec a =>
    if ∃ y, G.move a y x then
      if ∃ y, ∃ h : G.move a y x, rec y ⟨a,h⟩ (!a) = a then a else !a
    else G.final a x

lemma unfoldWinner (x : X) (a : Bool) :
    winner G x a = (by
      classical
      exact if ∃ y, G.move a y x then
        if ∃ y, G.move a y x ∧ winner G y (!a) = a then a else !a
      else G.final a x : Bool) := by
  classical
  unfold winner
  rw [WellFounded.fix_eq]
  change (if ∃ y, G.move a y x then
      if ∃ y, ∃ _ : G.move a y x, winner G y (!a) = a then a else !a
    else G.final a x) = _
  simp only [exists_prop]
  rfl

lemma existsPolicy (x : X) (a : Bool) : Wins G (winner G x a) a x := by
  classical
  let p := winner G x a
  let good := fun y z => G.move p z y ∧ winner G z (!p) = p
  let s := fun y => if e : ∃ z, good y z then e.choose else y
  refine ⟨fun b y => winner G y b = p, s, rfl, ?_⟩
  intro b y w
  change winner G y b = p at w
  rw [unfoldWinner] at w
  refine ⟨fun e => by simpa [e] using w, ?_, ?_⟩
  · intro eq e
    rw [eq] at e w ⊢
    have d : ∃ z, good y z := by
      by_contra h
      unfold good at h
      rw [ite_eq_left e, ite_eq_right h] at w
      exact (Bool.not_eq_self _).mp w
    change good y (s y)
    dsimp [s]
    rw [dite_eq_left d]
    exact d.choose_spec
  · intro ne z hz
    have e : ∃ t, G.move b t y := ⟨z,hz⟩
    have h : winner G z (!b) ≠ b := by
      intro c
      exact ne (by simpa [e, show ∃ t, G.move b t y ∧ winner G t (!b) = b from ⟨z,hz,c⟩] using w)
    change winner G z (!b) = p
    generalize winner G z (!b) = v at *
    revert ne h
    unfold p
    generalize winner G x a = u
    cases b <;> cases u <;> cases v <;> decide

/-- comb.games.zermelo.proof -/
theorem cert (x : X) (a : Bool) : ∃! p, Wins G p a x :=
  ⟨_, existsPolicy G x a, fun _ h => unique G x a _ _ h (existsPolicy G x a)⟩

end Arche.Lessons.Games.Zermelo
