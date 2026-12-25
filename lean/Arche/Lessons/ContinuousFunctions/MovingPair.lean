import Mathlib
import Arche.Lessons.ContinuousFunctions.Injective

/-!
# ana.cont.injective-monotone.proof-by-moving-a-pair

A pair of points in order is moved steadily to another pair in order. The points never meet, so the
difference of their values never vanishes and keeps its sign.
-/

open Set
noncomputable section
namespace Arche.Lessons.ContinuousFunctions.MovingPair

variable {a b : ℝ} {f : ℝ → ℝ}

/-- The point that goes steadily from `x` to `x'`. -/
def move (x x' t : ℝ) : ℝ := (1 - t) * x + t * x'

private lemma move_mem {x x' t : ℝ} (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : move x x' t ∈ Icc a b := by
  have h := convex_Icc a b hx hx' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa [move] using h

/-- The two moving points keep their order, so they never meet. -/
private lemma move_lt {x y x' y' t : ℝ} (l : x < y) (l' : x' < y') (ht : t ∈ Icc (0 : ℝ) 1) :
    move x x' t < move y y' t := by
  have e : move y y' t - move x x' t = (1 - t) * (y - x) + t * (y' - x') := by
    unfold move; ring
  have p : 0 < (1 - t) * (y - x) + t * (y' - x') := by
    rcases ht.1.eq_or_lt with h | h
    · subst h; simpa using l
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr l.le)) (mul_pos h (sub_pos.mpr l'))
  linarith

/-- ana.cont.injective-monotone.proof-by-moving-a-pair, step 1. All pairs in order go the same way:
the two differences of values have the same strict sign. -/
theorem sameSign (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    {x y x' y' : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hx' : x' ∈ Icc a b)
    (hy' : y' ∈ Icc a b) (l : x < y) (l' : x' < y') : f x < f y ↔ f x' < f y' := by
  let h : ℝ → ℝ := fun t => f (move y y' t) - f (move x x' t)
  have cm (u v : ℝ) : ContinuousOn (move u v) (Icc 0 1) := by
    unfold move; fun_prop
  have ch : ContinuousOn h (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hc.comp (cm y y') fun _ ht => move_mem hy hy' ht).sub
      (hc.comp (cm x x') fun _ ht => move_mem hx hx' ht)
  have nz : ∀ t ∈ uIcc (0 : ℝ) 1, h t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact sub_ne_zero.mpr
      (hi.ne (move_mem hy hy' ht) (move_mem hx hx' ht) (move_lt l l' ht).ne')
  have h0 : h 0 = f y - f x := by simp [h, move]
  have h1 : h 1 = f y' - f x' := by simp [h, move]
  have no : (0 : ℝ) ∉ uIcc (h 0) (h 1) := by
    intro m
    obtain ⟨t, ht, e⟩ := intermediate_value_uIcc ch m
    exact nz t ht e
  rw [mem_uIcc, h0, h1] at no
  push Not at no
  constructor
  · intro p
    by_contra q
    exact absurd (no.2 (by linarith [not_lt.mp q])) (by linarith)
  · intro p
    by_contra q
    exact absurd (no.1 (by linarith [not_lt.mp q])) (by linarith)

/-- Step 2. Every pair goes the way of the pair `a, b`. -/
theorem order (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  by_cases up : f a < f b
  · exact .inl fun _ hx _ hy l => (sameSign hc hi ha hb hx hy hab l).mp up
  · exact .inr fun _ hx _ hy l =>
      lt_of_le_of_ne (not_lt.mp fun p => up ((sameSign hc hi ha hb hx hy hab l).mpr p))
        (hi.ne hy hx l.ne')

/-- ana.cont.injective-monotone.proof-by-moving-a-pair. Strict order, by moving a pair; the image
and the continuous inverse, which the prose proves as in the other proof, are taken from there. -/
theorem orderInverse (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    (StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) ∧
    f '' Icc a b = uIcc (f a) (f b) ∧
    ∃ g : ℝ → ℝ, InvOn g f (Icc a b) (uIcc (f a) (f b)) ∧
      MapsTo g (uIcc (f a) (f b)) (Icc a b) ∧ ContinuousOn g (uIcc (f a) (f b)) :=
  ⟨order hab hc hi, (Injective.orderInverse hab hc hi).2⟩

end Arche.Lessons.ContinuousFunctions.MovingPair
