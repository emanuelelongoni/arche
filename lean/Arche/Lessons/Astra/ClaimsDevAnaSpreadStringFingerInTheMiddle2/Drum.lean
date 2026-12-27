import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle2.Drum
open Real Set

def frequency (m n : ℕ) := √((m:ℝ)^2 + (n:ℝ)^2)
def shape (m n : ℕ) (x y : ℝ) := sin (m * π * x) * sin (n * π * y)

/-- From rest, the time factor of each shape is its cosine. -/
def Returns (c : ℝ) (m n p q : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    shape m n x y * cos (frequency m n * c * t) +
    shape p q x y * cos (frequency p q * c * t) = shape m n x y + shape p q x y

lemma multiple {c : ℝ} (hc : 0 < c) {m n p q : ℕ} (hf : 0 < frequency m n)
    (r : ℤ) (e : frequency p q = r * frequency m n) : Returns c m n p q := by
  refine ⟨2*π / (frequency m n * c), by positivity,?_⟩
  intro x _ y _
  have h : frequency m n * c ≠ 0 := by positivity
  rw [e,mul_div_cancel₀ _ h]
  have g : (r:ℝ) * frequency m n * c * (2*π / (frequency m n * c)) = r * (2*π) := by
    field_simp
  rw [g,cos_two_pi,(cos_eq_one_iff _).mpr ⟨r,rfl⟩,mul_one,mul_one]

lemma first (m : ℕ) (hm : 0 < m) (u : m < 16) : 0 < sin (m * π * (1/16)) := by
  have h : (m:ℝ) < 16 := by exact_mod_cast u
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  nlinarith [mul_lt_mul_of_pos_right h pi_pos]

lemma no_return {c : ℝ} (hc : 0 < c) {m n p q : ℕ} (hf : 0 < frequency m n)
    (a : 0 < shape m n (1/16) (1/16)) (b : 0 < shape p q (1/16) (1/16))
    (e : frequency p q = √5 * frequency m n) : ¬ Returns c m n p q := by
  rintro ⟨t,ht,h⟩
  have v := h (1/16) (by norm_num) (1/16) (by norm_num)
  have A := mul_le_of_le_one_right a.le (cos_le_one (frequency m n * c * t))
  have B := mul_le_of_le_one_right b.le (cos_le_one (frequency p q * c * t))
  have u : cos (frequency m n * c * t) = 1 := by
    apply mul_left_cancel₀ a.ne'
    linarith
  have w : cos (frequency p q * c * t) = 1 := by
    apply mul_left_cancel₀ b.ne'
    linarith
  obtain ⟨i,hi⟩ := (cos_eq_one_iff _).mp u
  obtain ⟨j,hj⟩ := (cos_eq_one_iff _).mp w
  have ni : (i:ℝ) ≠ 0 := by
    intro z
    rw [z,zero_mul] at hi
    exact (by positivity : 0 < frequency m n * c * t).ne hi
  have irrational : Irrational (√5) := irrational_sqrt_ofNat_iff.mpr (by norm_num)
  apply irrational.ne_rational j i
  apply (eq_div_iff ni).mpr
  apply mul_right_cancel₀ (by positivity : 2*π ≠ 0)
  rw [mul_assoc,hi,hj,e]
  ring

lemma good (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (um : m < 16) (un : n < 16) :
    0 < shape m n (1/16) (1/16) := mul_pos (first m hm um) (first n hn un)

theorem drums (c : ℝ) (hc : 0 < c) :
    Returns c 1 1 2 2 ∧ Returns c 1 1 1 7 ∧ ¬ Returns c 1 2 3 4 ∧ ¬ Returns c 1 1 1 3 := by
  refine ⟨multiple hc (by unfold frequency; positivity) 2 ?_,
    multiple hc (by unfold frequency; positivity) 5 ?_,
    no_return hc (by unfold frequency; positivity) (by apply good <;> decide) (by apply good <;> decide) ?_,
    no_return hc (by unfold frequency; positivity) (by apply good <;> decide) (by apply good <;> decide) ?_⟩
  all_goals norm_num [frequency]
  all_goals
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    norm_num [Real.sq_sqrt]
end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle2.Drum
