import Arche.Lessons.Next.N10Roads.Periodic

namespace Arche.Lessons.Next.N10Roads.FiveRounds
open Set SharedA Real
open Arche.Lessons.Curves.Curvature (U unit)

variable {γ : ℝ → ℂ} {θ : ℝ → ℝ} {c : ℝ}

/-- Step 1: `α = 2πc` is no multiple of `2π`, so `geo.roads.periodic` (b) decides. -/
lemma closed_iff (h0 : 0 < c) (h1 : c < 1) (h : Road univ γ θ fun s => cos s + c) :
    (∃ P, 0 < P ∧ Function.Periodic γ P) ↔ ∃ r : ℚ, (r : ℝ) = c := by
  have hpi := pi_pos
  obtain ⟨_, _, hb, _⟩ := Periodic.periodic two_pi_pos h (by fun_prop) (sway_periodic c)
    (sway_turn c)
  have hq : 2 * π * c / (2 * π) = c := by field_simp
  have hno : ¬∃ k : ℤ, 2 * π * c = k * (2 * π) := by
    rintro ⟨k, hk⟩
    have e : c = k := by
      have : (2 * π) * c = (2 * π) * k := by linarith
      exact mul_left_cancel₀ (by positivity) this
    rw [e] at h0 h1
    have a : 0 < k := by exact_mod_cast h0
    have b : k < 1 := by exact_mod_cast h1
    omega
  obtain ⟨-, -, hrat, hirr⟩ := hb hno
  rw [hq] at hrat hirr
  constructor
  · rintro ⟨P, hP, hper⟩
    by_contra hr
    refine hirr (fun ⟨r, e⟩ => hr ⟨r, e⟩) ?_ P hP hper
    rintro ⟨d, hd⟩
    have a := hd 0
    have b := hd π
    simp only [cos_zero, cos_pi] at a b
    linarith
  · rintro ⟨r, rfl⟩
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    exact ⟨r.den * (2 * π), by positivity, hrat r.num r.den r.den_pos
      (by exact_mod_cast (Rat.num_div_den r).symm)⟩

/-- Step 2: a period is `2πb` with a positive integer `b`, and `bc` is an integer. -/
lemma period_form (h : Road univ γ θ fun s => cos s + c) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic γ P) : ∃ b : ℤ, 0 < b ∧ P = b * (2 * π) ∧ ∃ k : ℤ, b * c = k := by
  have hpi := pi_pos
  have h1 := h.curv_periodic hper 0
  simp only [zero_add, cos_zero, add_left_inj] at h1
  obtain ⟨b, hb⟩ := (cos_eq_one_iff P).1 h1
  have hb0 : 0 < b := by
    have : (0 : ℝ) < b := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn two_pi_pos.le
      linarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ := (U_eq _ _).1 (h.dir_periodic hper 0)
  rw [zero_add, sway_angle h P, ← hb, show sin (b * (2 * π)) = 0 by
    simpa using sin_add_int_mul_two_pi 0 b] at hk
  refine ⟨b, hb0, hb.symm, k, mul_right_cancel₀ two_pi_pos.ne' ?_⟩
  linarith

/-- Step 2: for `c = m/q` in lowest terms the smallest period is `2πq`. -/
lemma smallest {r : ℚ} (h0 : (0 : ℝ) < r) (h1 : (r : ℝ) < 1)
    (h : Road univ γ θ fun s => cos s + r) :
    IsLeast {P | 0 < P ∧ Function.Periodic γ P} (r.den * (2 * π)) := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hpi := pi_pos
  -- `q` divides `b` for every period `2πb`
  have low : ∀ P, 0 < P → Function.Periodic γ P →
      ∃ n : ℕ, 0 < n ∧ P = n * (r.den * (2 * π)) := by
    intro P hP hper
    obtain ⟨b, hb, rfl, k, hk⟩ := period_form h hP hper
    have e : (b : ℚ) * r = k := by exact_mod_cast hk
    have e2 : b * r.num = k * r.den := by
      have : (b : ℚ) * r.num = k * r.den := by
        rw [← e, mul_assoc, Rat.mul_den_eq_num]
      exact_mod_cast this
    have hdvd : (r.den : ℤ) ∣ b :=
      Int.dvd_of_dvd_mul_left_of_gcd_one (c := r.num) ⟨k, by rw [e2]; ring⟩
        (by simpa [Int.gcd] using r.reduced.symm)
    obtain ⟨n, rfl⟩ := hdvd
    have hn : 0 < n := pos_of_mul_pos_right hb (by positivity)
    lift n to ℕ using hn.le
    exact ⟨n, by exact_mod_cast hn, by push_cast; ring⟩
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · -- the road is closed after `2πq`, by `geo.roads.periodic` (b)
    obtain ⟨_, _, hb, _⟩ := Periodic.periodic two_pi_pos h (by fun_prop) (sway_periodic _)
      (sway_turn _)
    refine (hb ?_).2.2.1 r.num r.den r.den_pos ?_
    · rintro ⟨k, hk⟩
      have e : (r : ℝ) = k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      rw [e] at h0 h1
      have a : 0 < k := by exact_mod_cast h0
      have b : k < 1 := by exact_mod_cast h1
      omega
    · rw [mul_div_cancel_left₀ _ two_pi_pos.ne']
      exact_mod_cast (Rat.num_div_den r).symm
  · rintro P ⟨hP, hper⟩
    obtain ⟨n, hn, rfl⟩ := low P hP hper
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)

/-- x.geo.roads.five-rounds.solution. For `0 < c < 1` and any road with the curvature `cos s + c`:
(a) it is closed exactly for rational `c`; (b) `10π` is its smallest period exactly for
`c = 1/5, 2/5, 3/5, 4/5`. -/
theorem five_rounds (h0 : 0 < c) (h1 : c < 1) (h : Road univ γ θ fun s => cos s + c) :
    ((∃ P, 0 < P ∧ Function.Periodic γ P) ↔ ∃ r : ℚ, (r : ℝ) = c) ∧
    ((Function.Periodic γ (10 * π) ∧ ∀ P, 0 < P → P < 10 * π → ¬Function.Periodic γ P) ↔
      c = 1 / 5 ∨ c = 2 / 5 ∨ c = 3 / 5 ∨ c = 4 / 5) := by
  have ha := closed_iff h0 h1 h
  have hpi := pi_pos
  refine ⟨ha, ?_, fun hc => ?_⟩
  · rintro ⟨hper, hmin⟩
    obtain ⟨r, rfl⟩ := ha.1 ⟨_, by positivity, hper⟩
    have hs := smallest h0 h1 h
    have e : (r.den : ℝ) * (2 * π) = 10 * π :=
      le_antisymm (hs.2 ⟨by positivity, hper⟩) (not_lt.1 fun hl => hmin _ hs.1.1 hl hs.1.2)
    have e5 : r.den = 5 := by
      have : (r.den : ℝ) = 5 := mul_right_cancel₀ two_pi_pos.ne' (by linarith)
      exact_mod_cast this
    have hr : (r : ℝ) = r.num / 5 := by
      have := (Rat.num_div_den r).symm
      rw [e5] at this
      exact_mod_cast this
    rw [hr] at h0 h1 ⊢
    have a : 0 < r.num := by
      have : (0 : ℝ) < r.num := by linarith
      exact_mod_cast this
    have b : r.num < 5 := by
      have : (r.num : ℝ) < 5 := by linarith
      exact_mod_cast this
    generalize r.num = m at a b ⊢
    interval_cases m <;> norm_num
  · obtain ⟨r, rfl, hr⟩ : ∃ r : ℚ, (r : ℝ) = c ∧ r.den = 5 := by
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨1 / 5, by norm_num, by norm_num⟩
      · exact ⟨2 / 5, by norm_num, by norm_num⟩
      · exact ⟨3 / 5, by norm_num, by norm_num⟩
      · exact ⟨4 / 5, by norm_num, by norm_num⟩
    have hs := smallest h0 h1 h
    rw [hr, show ((5 : ℕ) : ℝ) * (2 * π) = 10 * π by push_cast; ring] at hs
    exact ⟨hs.1.2, fun P hP hl hper => (hs.2 ⟨hP, hper⟩).not_gt hl⟩

end Arche.Lessons.Next.N10Roads.FiveRounds
