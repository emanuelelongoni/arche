import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Coefficients

def Whole (x : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) = x

def dot (p : ℝ × ℝ) (z : ℤ × ℤ) : ℝ := p.1*z.1 + p.2*z.2

private theorem whole_dot (p : ℝ × ℝ) (N : ℕ) :
    (∀ z : ℤ × ℤ, Whole (N * dot p z)) ↔ Whole (N*p.1) ∧ Whole (N*p.2) := by
  constructor
  · intro h
    exact ⟨by simpa [dot] using h (1, 0), by simpa [dot] using h (0, 1)⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ z
    refine ⟨a*z.1 + b*z.2, ?_⟩
    push_cast
    rw [ha, hb]
    unfold dot
    ring

private theorem fromWhole (x : ℝ) (N : ℕ) (hN : 0 < N) (hx : Whole (N*x)) :
    ∃ q : ℚ, (q : ℝ) = x := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨(k : ℚ)/N, ?_⟩
  push_cast
  have hnR : (0 : ℝ) < N := by exact_mod_cast hN
  exact (div_eq_iff (ne_of_gt hnR)).mpr (hk.trans (mul_comm _ _))

private theorem rationalWitness (q : ℚ) : (q.den : ℝ) * (q : ℝ) = q.num := by
  have h : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def]
  field_simp [ne_of_gt h]

theorem whole_periods (p : ℝ × ℝ) :
    ((∀ N : ℕ, 1 ≤ N → ∀ z : ℤ × ℤ, Whole (N*dot p z)) ↔ Whole p.1 ∧ Whole p.2) ∧
    ((∃ N : ℕ, 1 ≤ N ∧ ∀ z : ℤ × ℤ, Whole (N*dot p z)) ↔
      (∃ q : ℚ, (q : ℝ) = p.1) ∧ (∃ q : ℚ, (q : ℝ) = p.2)) := by
  constructor
  · constructor
    · intro h
      simpa using (whole_dot p 1).mp (h 1 le_rfl)
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ N _
      apply (whole_dot p N).mpr
      exact ⟨⟨(N : ℤ)*a, by push_cast; rw [ha]⟩, ⟨(N : ℤ)*b, by push_cast; rw [hb]⟩⟩
  · constructor
    · rintro ⟨N, hN, hp⟩
      obtain ⟨h₁, h₂⟩ := (whole_dot p N).mp hp
      exact ⟨fromWhole _ N hN h₁, fromWhole _ N hN h₂⟩
    · rintro ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
      refine ⟨q.den*r.den, Nat.mul_pos q.den_pos r.den_pos, (whole_dot _ _).mpr ?_⟩
      constructor
      · refine ⟨(r.den : ℤ)*q.num, ?_⟩
        push_cast
        rw [← hq, mul_comm (q.den : ℝ) _, mul_assoc, rationalWitness]
      · refine ⟨(q.den : ℤ)*r.num, ?_⟩
        push_cast
        rw [← hr, mul_assoc, rationalWitness]

def decomposition (a b d l m n : ℝ) : Prop :=
  ∀ x y : ℝ, a*x^2 + 2*b*x*y + d*y^2 = l*x^2 + m*y^2 + n*(x+y)^2

theorem three_directions :
    (∀ a b d l m n : ℝ, decomposition a b d l m n ↔ l = a-b ∧ m = d-b ∧ n = b) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a b d : ℝ, |a-1| ≤ ε ∧ |b| ≤ ε ∧ |d-1| ≤ ε ∧
      ∀ l m n : ℝ, decomposition a b d l m n → l < 0 ∨ m < 0 ∨ n < 0) := by
  have uniq (a b d l m n : ℝ) : decomposition a b d l m n ↔ l = a-b ∧ m = d-b ∧ n = b := by
    constructor
    · intro h
      have ha := h 1 0
      have hd := h 0 1
      have hc := h 1 1
      norm_num at ha hd hc
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩ x y
      ring
  refine ⟨uniq, ?_⟩
  intro ε hε
  refine ⟨1, -ε, 1, ?_, ?_, ?_, ?_⟩
  · simpa using hε.le
  · rw [abs_neg, abs_of_pos hε]
  · simpa using hε.le
  · intro l m n h
    have hn := ((uniq _ _ _ _ _ _).mp h).2.2
    exact Or.inr (Or.inr (by rw [hn]; linarith))

end Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Coefficients
