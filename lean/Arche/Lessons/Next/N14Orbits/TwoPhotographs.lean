import Arche.Lessons.Next.N14Orbits.ThreeOrbits
import Mathlib.NumberTheory.Real.Irrational

/-! Three photographs of a flow: `x.top.orbits.two-photographs`. -/

namespace Arche.Lessons.Next.N14Orbits.TwoPhotographs

open ThreeOrbits

variable {X : Type*} [TopologicalSpace X]

/-- `p` is the least period of `x` under the flow: the least positive time of return. -/
def LeastPeriod (φ : Flow ℝ X) (x : X) (p : ℝ) : Prop := IsLeast {t : ℝ | 0 < t ∧ φ t x = x} p

/-- In case (b) the times of return are the multiples of `p`. -/
lemma back_iff {φ : Flow ℝ X} {x : X} {p : ℝ} (h : Circles φ x p) (t : ℝ) :
    φ t x = x ↔ ∃ k : ℤ, t = k * p := by
  have := h.2 t 0
  rwa [φ.map_zero_apply, sub_zero] at this

/-- In case (b) the number `p` is the least period. -/
lemma leastPeriod_of_circles {φ : Flow ℝ X} {x : X} {p : ℝ} (h : Circles φ x p) :
    LeastPeriod φ x p := by
  refine ⟨⟨h.1, (back_iff h p).2 ⟨1, by simp⟩⟩, ?_⟩
  rintro t ⟨ht, hb⟩
  obtain ⟨k, rfl⟩ := (back_iff h t).1 hb
  have hk : (0 : ℝ) < k := pos_of_mul_pos_left ht h.1.le
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [h.1]

/-- A point that is back once after a time `t ≠ 0` and is not fixed is in case (b). -/
lemma circles_of_back [T2Space X] {φ : Flow ℝ X} {x : X} {t : ℝ} (ht : t ≠ 0) (hb : φ t x = x)
    (hx : ¬ Fixed φ x) : ∃ p, Circles φ x p := by
  rcases (three_orbits φ x).1 with h | h | h
  · exact absurd h hx
  · exact h
  · exact absurd (hb.trans (φ.map_zero_apply x).symm) (h t 0 ht)

/-- Step 1: a point that is back at the times `1` and `√2` is fixed. -/
lemma step1 [T2Space X] (φ : Flow ℝ X) (x : X) (h1 : φ 1 x = x) (h2 : φ (√2) x = x) :
    Fixed φ x := by
  by_contra hx
  obtain ⟨p, hp⟩ := circles_of_back one_ne_zero h1 hx
  obtain ⟨a, ha⟩ := (back_iff hp 1).1 h1
  obtain ⟨b, hb⟩ := (back_iff hp _).1 h2
  have ha0 : (a : ℝ) ≠ 0 := by
    rintro h
    rw [h, zero_mul] at ha
    exact one_ne_zero ha
  have hq : √2 = ((b / a : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff ha0, hb]
    linear_combination (-(b : ℝ)) * ha
  exact irrational_sqrt_two ⟨_, hq.symm⟩

/-- Step 2: a point that is back at the times `1` and `5/3` and is not fixed has the least period
`1/(3k)`. -/
lemma step2 [T2Space X] (φ : Flow ℝ X) (x : X) (h1 : φ 1 x = x) (h2 : φ (5 / 3) x = x)
    (hx : ¬ Fixed φ x) : ∃ k : ℕ, 1 ≤ k ∧ LeastPeriod φ x (1 / (3 * k)) := by
  obtain ⟨p, hp⟩ := circles_of_back one_ne_zero h1 hx
  have h3 : (1 / 3 : ℝ) ∈ times φ x := by
    have h := (times φ x).sub_mem ((times φ x).zsmul_mem ((mem_times φ x _).2 h2) 2)
      ((times φ x).zsmul_mem ((mem_times φ x _).2 h1) 3)
    norm_num at h
    simpa using h
  obtain ⟨k, hk⟩ := (back_iff hp _).1 ((mem_times φ x _).1 h3)
  have hpos : (0 : ℝ) < k := pos_of_mul_pos_left (by rw [← hk]; norm_num) hp.1.le
  have hk0 : 0 < k := by exact_mod_cast hpos
  lift k to ℕ using hk0.le
  have hpos' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpos
  refine ⟨k, by omega, ?_⟩
  have : p = 1 / (3 * (k : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    push_cast at hk
    linarith
  exact this ▸ leastPeriod_of_circles hp

/-- Step 2, the converse: the flow `φ_t(u) = u + 3kt` on the circle `ℝ/ℤ`. -/
noncomputable def turn (k : ℕ) : Flow ℝ (AddCircle (1 : ℝ)) where
  toFun t u := u + ((3 * k * t : ℝ) : AddCircle (1 : ℝ))
  cont' := by
    change Continuous fun q : ℝ × AddCircle (1 : ℝ) => q.2 + ((3 * k * q.1 : ℝ) : AddCircle (1 : ℝ))
    exact continuous_snd.add ((AddCircle.continuous_mk' 1).comp (by fun_prop))
  map_add' s t u := by
    rw [mul_add, AddCircle.coe_add, add_assoc, add_comm (((3 * k * s : ℝ) : AddCircle (1 : ℝ)))]
  map_zero' u := by simp

lemma turn_back (k : ℕ) (t : ℝ) (u : AddCircle (1 : ℝ)) :
    turn k t u = u ↔ ∃ n : ℤ, (n : ℝ) = 3 * k * t := by
  change u + ((3 * k * t : ℝ) : AddCircle (1 : ℝ)) = u ↔ _
  rw [add_eq_left, AddCircle.coe_eq_zero_iff]
  simp

lemma turn_spec (k : ℕ) (hk : 1 ≤ k) (u : AddCircle (1 : ℝ)) :
    turn k 1 u = u ∧ turn k (5 / 3) u = u ∧ ¬ Fixed (turn k) u ∧
      LeastPeriod (turn k) u (1 / (3 * k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(turn_back k _ u).2 ⟨3 * k, by push_cast; ring⟩,
    (turn_back k _ u).2 ⟨5 * k, by push_cast; ring⟩, fun h => ?_, ⟨by positivity, ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := (turn_back k _ u).1 (h (1 / (6 * k)))
    have h1 : (n : ℝ) * 2 = 1 := by
      rw [hn]
      field_simp
      norm_num
    have h2 : n * 2 = 1 := by exact_mod_cast h1
    omega
  · exact (turn_back k _ u).2 ⟨1, by push_cast; field_simp⟩
  · rintro t ⟨ht, hb⟩
    obtain ⟨n, hn⟩ := (turn_back k _ u).1 hb
    have h0 : (0 : ℝ) < n := by rw [hn]; positivity
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- Step 3: a point seen twice at `y` and then at `z ≠ y` is at `z` at arbitrarily late times. -/
lemma step3 [T2Space X] (φ : Flow ℝ X) (x y z : X) (r s t : ℝ) (hrs : r < s)
    (hr : φ r x = y) (hs : φ s x = y) (ht : φ t x = z) (hzy : z ≠ y) :
    ∀ N : ℝ, ∃ t' > N, φ t' x = z := by
  have hb : φ (s - r) x = x := (eq_iff φ x s r).1 (hs.trans hr.symm)
  have hx : ¬ Fixed φ x := fun h => hzy (by rw [← ht, ← hr, h, h])
  obtain ⟨p, hp⟩ := circles_of_back (sub_pos.2 hrs).ne' hb hx
  intro N
  obtain ⟨n, hn⟩ := exists_nat_gt ((N - t) / p)
  rw [div_lt_iff₀ hp.1] at hn
  exact ⟨t + n * p, by linarith, ((hp.2 _ t).2 ⟨n, by push_cast; ring⟩).trans ht⟩

/-- `x.top.orbits.two-photographs.solution`. (a) A point that is back at the times `1` and `√2`
rests. (b) If it is back at the times `1` and `5/3` and not fixed, its least period is `1/(3k)` with
`k ≥ 1`, and each of these numbers occurs, for a flow on the circle. (c) A point seen at `y`, later
again at `y`, and later still at `z ≠ y`, is at `z` again at infinitely many later times. -/
theorem two_photographs :
    (∀ {X : Type*} [TopologicalSpace X] [T2Space X] (φ : Flow ℝ X) (x : X),
      (φ 1 x = x → φ (√2) x = x → ∀ t, φ t x = x) ∧
      (φ 1 x = x → φ (5 / 3) x = x → ¬ Fixed φ x →
        ∃ k : ℕ, 1 ≤ k ∧ LeastPeriod φ x (1 / (3 * k))) ∧
      ∀ (y z : X) (r s t : ℝ), r < s → s < t → φ r x = y → φ s x = y → φ t x = z → z ≠ y →
        {t' | t < t' ∧ φ t' x = z}.Infinite) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (φ : Flow ℝ (AddCircle (1 : ℝ))) (x : AddCircle (1 : ℝ)),
      φ 1 x = x ∧ φ (5 / 3) x = x ∧ ¬ Fixed φ x ∧ LeastPeriod φ x (1 / (3 * k)) := by
  refine ⟨fun φ x => ⟨step1 φ x, step2 φ x, ?_⟩, fun k hk => ⟨turn k, 0, turn_spec k hk 0⟩⟩
  intro y z r s t hrs _ hr hs ht hzy
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨t', ht', hz⟩ := step3 φ x y z r s t hrs hr hs ht hzy (max t M)
  have := hM ⟨(le_max_left t M).trans_lt ht', hz⟩
  exact absurd ((le_max_right t M).trans_lt ht') (not_lt.2 this)

end Arche.Lessons.Next.N14Orbits.TwoPhotographs
