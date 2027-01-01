import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Tent

open Set

/-- The formula used by the figure for the tent itself. -/
noncomputable def t (n : ℕ) (x : ℝ) := max 0 (if n*x ≤ 1 then n*x else 2-n*x)

lemma pieces (n : ℕ) (hn : 2 ≤ n) :
    (∀ x ∈ Icc (0:ℝ) (1/n), t n x = n*x) ∧
    (∀ x ∈ Icc (1/(n:ℝ)) (2/n), t n x = 2-n*x) ∧
    (∀ x ∈ Icc (2/(n:ℝ)) 1, t n x = 0) := by
  have h : (0:ℝ) < n := by positivity
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨hx,hu⟩
    have le := (le_div_iff₀ h).mp hu
    rw [t,ite_eq_left (by linarith),max_eq_right (mul_nonneg h.le hx)]
  · rintro x ⟨hx,hu⟩
    have lo := (div_le_iff₀ h).mp hx
    have hi := (le_div_iff₀ h).mp hu
    rw [t,max_eq_right]
    all_goals split <;> linarith
  · rintro x ⟨hx,_⟩
    have lo := (div_le_iff₀ h).mp hx
    rw [t,ite_eq_right (by linarith),max_eq_left (by linarith)]

lemma peak (n : ℕ) (hn : 2 ≤ n) :
    1/(n:ℝ) ∈ Icc (0:ℝ) 1 ∧ t n (1/n) = 1 ∧ ∀ x, t n x ≤ 1 := by
  have h : (0:ℝ) < n := by positivity
  refine ⟨⟨by positivity,(div_le_iff₀ h).mpr ?_⟩,?_,?_⟩
  · have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · rw [(pieces n hn).1 _ ⟨by positivity,le_rfl⟩]
    field_simp
  · intro x
    refine max_le zero_le_one ?_
    split <;> linarith

theorem certificate :
    (∀ n : ℕ, 2 ≤ n →
      (∀ x ∈ Icc (0:ℝ) (1/n), t n x = n*x) ∧
      (∀ x ∈ Icc (1/(n:ℝ)) (2/n), t n x = 2-n*x) ∧
      (∀ x ∈ Icc (2/(n:ℝ)) 1, t n x = 0)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ n : ℕ, 2 ≤ n → ∀ x ∈ Ioc (0:ℝ) 1,
        ((2-ε)/x < n → t n x < ε) ∧
        (1/x ≤ n → (n:ℝ) ≤ (2-ε)/x → ε ≤ t n x)) ∧
      (∀ n : ℕ, 2 ≤ n → ((∀ x ∈ Icc (0:ℝ) 1, 2/n * t n x < ε) ↔ 2/ε < n)) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ico (0:ℝ) 1, x^n < ε) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0:ℝ) 1, t n x < ε) := by
  refine ⟨pieces,?_⟩
  intro ε he he'
  refine ⟨?_,?_,?_,?_⟩
  · rintro n _ x ⟨hx,_⟩
    constructor
    · intro h
      have lo := (div_lt_iff₀ hx).mp h
      exact max_lt he (by rw [ite_eq_right (by linarith)]; linarith)
    · intro h k
      have lo := (div_le_iff₀ hx).mp h
      have hi := (le_div_iff₀ hx).mp k
      exact le_max_of_le_right (by split <;> linarith)
  · intro n hn
    have h : (0:ℝ) < n := by positivity
    obtain ⟨hx,ht,hub⟩ := peak n hn
    rw [div_lt_iff₀ he, mul_comm, ← div_lt_iff₀ h]
    constructor
    · intro h'
      simpa only [ht, mul_one] using h' _ hx
    · intro h' x _
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hub x)) h'
  · rintro ⟨N,h⟩
    let n := N+2
    have h0 : (0:ℝ)^n = 0 := zero_pow (by omega)
    obtain ⟨x,hx,heq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      (continuous_id.pow n).continuousOn (show ε ∈ Icc ((0:ℝ)^n) (1^n) by
        rw [h0,one_pow]; exact ⟨he.le,he'.le⟩)
    change x^n = ε at heq
    have lt : x < 1 := hx.2.lt_of_ne (by rintro rfl; rw [one_pow] at heq; linarith)
    exact (h n (by omega) x ⟨hx.1,lt⟩).ne heq
  · rintro ⟨N,h⟩
    obtain ⟨hx,ht,_⟩ := peak (N+2) (by omega)
    have := h (N+2) (by omega) _ hx
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Tent
