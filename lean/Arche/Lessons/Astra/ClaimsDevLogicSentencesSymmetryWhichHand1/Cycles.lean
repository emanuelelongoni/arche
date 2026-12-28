import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Cycles

variable {n : ℕ}

def nextHouse (x y : ZMod n) : Prop := y = x + 1

def adjacent (x y : ZMod n) : Prop := nextHouse x y ∨ nextHouse y x

def symmetry (P : ZMod n → Prop) (R : ZMod n → ZMod n → Prop) (f : ZMod n → ZMod n) : Prop :=
  Function.Bijective f ∧ (∀ x, P x ↔ P (f x)) ∧ ∀ x y, R x y ↔ R (f x) (f y)

private lemma rotation (c : ZMod n) : Function.Bijective (fun x => c + x) :=
  ⟨fun _ _ h => add_left_cancel h, fun y => ⟨y - c, by abel_nf⟩⟩

private lemma reflection (c : ZMod n) : Function.Bijective (fun x => c - x) :=
  ⟨fun _ _ h => sub_right_inj.mp h, fun y => ⟨c - y, by abel_nf⟩⟩

private lemma rotate_next (c x y : ZMod n) : nextHouse x y ↔ nextHouse (c + x) (c + y) := by
  simp [nextHouse, add_assoc]

private lemma reflect_next (c x y : ZMod n) : nextHouse x y ↔ nextHouse (c - y) (c - x) := by
  unfold nextHouse
  constructor <;> intro h <;> linear_combination h

/-- Two consecutive houses determine a symmetry. Each next house must be the neighbour
other than the one we just came from. -/
private lemma determined [NeZero n] {f g : ZMod n → ZMod n}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (af : ∀ x, adjacent (f x) (f (x + 1))) (ag : ∀ x, adjacent (g x) (g (x + 1)))
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) : f = g := by
  have pair (k : ℕ) : f k = g k ∧ f (k + 1) = g (k + 1) := by
    induction k with
    | zero => simpa using And.intro h₀ h₁
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2, ?_⟩
      have ha := af k
      have hb := af ((k : ZMod n) + 1)
      have hc := ag ((k : ZMod n) + 1)
      rw [← ih.2] at hc
      suffices h : f (k + 1 + 1) = g (k + 1 + 1) ∨ f (k + 1 + 1) = f k ∨
          g (k + 1 + 1) = f k by
        rcases h with h | h | h
        · exact h
        · rw [hf h, ih.1]
        · rw [ih.1] at h
          rw [hg h, ih.1]
      unfold adjacent nextHouse at ha hb hc
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> grind
  funext x
  simpa only [ZMod.natCast_zmod_val] using (pair x.val).1

/-- The two lists of symmetries of the painted cycle in claim m9. -/
theorem classification (hn : 3 ≤ n) (P : ZMod n → Prop) (f : ZMod n → ZMod n) :
    (symmetry P nextHouse f ↔ ((∀ x, P x ↔ P (f x)) ∧ ∃ c, ∀ x, f x = c + x)) ∧
    (symmetry P adjacent f ↔ ((∀ x, P x ↔ P (f x)) ∧
      ∃ c, (∀ x, f x = c + x) ∨ (∀ x, f x = c - x))) := by
  let : NeZero n := ⟨by omega⟩
  constructor
  · constructor
    · rintro ⟨_, hp, hr⟩
      refine ⟨hp, f 0, fun x => ?_⟩
      have step (k : ℕ) : f k = f 0 + k := by
        induction k with
        | zero => simp
        | succ k ih =>
          have e : f (k + 1) = f k + 1 := (hr k (k + 1)).mp rfl
          rw [Nat.cast_succ, e, ih, add_assoc]
      simpa only [ZMod.natCast_zmod_val] using step x.val
    · rintro ⟨hp, c, he⟩
      have eq : f = fun x => c + x := funext he
      subst f
      exact ⟨rotation c, hp, rotate_next c⟩
  · constructor
    · rintro ⟨hf, hp, hr⟩
      refine ⟨hp, f 0, ?_⟩
      have af : ∀ x, adjacent (f x) (f (x + 1)) := fun x => (hr _ _).mp (.inl rfl)
      have start : adjacent (f 0) (f 1) := by simpa using af 0
      rcases start with h | h
      · left
        exact congrFun (determined hf.1 (rotation (f 0)).1 af
          (fun x => .inl (add_assoc _ _ _).symm) (by simp) h)
      · right
        exact congrFun (determined hf.1 (reflection (f 0)).1 af
          (fun x => .inr (by unfold nextHouse; abel_nf)) (by simp)
          (by unfold nextHouse at h; rw [h]; abel_nf))
    · rintro ⟨hp, c, he | he⟩
      · have eq : f = fun x => c + x := funext he
        subst f
        exact ⟨rotation c, hp, fun x y => or_congr (rotate_next c x y) (rotate_next c y x)⟩
      · have eq : f = fun x => c - x := funext he
        subst f
        exact ⟨reflection c, hp, fun x y =>
          (or_congr (reflect_next c x y) (reflect_next c y x)).trans or_comm⟩

end Arche.Lessons.Astra.ClaimsDevLogicSentencesSymmetryWhichHand1.Cycles
