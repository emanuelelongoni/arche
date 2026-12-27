import Arche.Developments.WanderingCentre.Basic
import Arche.Lessons.Derivatives.Taylor

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre2.Bounds

open Arche.Developments.WanderingCentre Real Nat Filter Topology
noncomputable section

def term (x : ℝ) (k : ℕ) : ℝ := |x| ^ k / k !

def index (n : ℕ) : ℕ := n + 1 + n % 2

def sineBound (x : ℝ) (n : ℕ) := term x (index n)
def expBound (x : ℝ) (n : ℕ) := max 1 (exp x) * term x (n + 1)

def staysDown (b : ℕ → ℝ) : Prop :=
  ∀ n, b (n+1) ≤ b n → b (n+2) ≤ b n → ∀ m ≥ n, b (m+1) ≤ b m

private lemma estimate (f : ℝ → ℝ) (x C : ℝ) (n : ℕ)
    (hf : ∀ k, Differentiable ℝ (iteratedDeriv k f))
    (hC : ∀ t ∈ Set.uIcc 0 x, |iteratedDeriv (n+1) f t| ≤ C) :
    |error f n x 0| ≤ C * term x (n+1) := by
  by_cases hx : 0 = x
  · subst x
    simp [error_self, term]
  obtain ⟨u,hu,e⟩ := Arche.Lessons.Derivatives.Taylor.remainder
    (fun k => iteratedDeriv k f) n hx fun t _ k _ => by
      simpa only [iteratedDeriv_succ] using (hf k t).hasDerivAt
  have he : error f n x 0 = iteratedDeriv (n+1) f u / (n+1)! * x^(n+1) := by
    simpa [error, taylorPoly, Arche.Lessons.Derivatives.Taylor.poly] using
      (sub_eq_iff_eq_add'.mpr e)
  rw [he, abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n+1)!),
    div_mul_eq_mul_div, term, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hC u (Set.Ioo_subset_Icc_self hu)) (by positivity)) (by positivity)

private def ratio (x : ℝ) (k : ℕ) : ℝ := |x| / ((k : ℝ) + 1)

private lemma step (x : ℝ) (k : ℕ) : term x (k+1) = ratio x k * term x k := by
  unfold term ratio
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private lemma decreasing (x : ℝ) : Antitone (ratio x) := by
  intro i j h
  unfold ratio
  gcongr

private lemma down (x : ℝ) (h : x ≠ 0) {i j : ℕ} (hij : i ≤ j)
    (hi : term x (i+2) ≤ term x i) : term x (j+2) ≤ term x j := by
  rw [step, step, ← mul_assoc] at hi ⊢
  have ht : 0 < term x i := by unfold term; positivity
  have hr := (mul_le_mul_iff_left₀ ht).mp (hi.trans_eq (one_mul _).symm)
  have hc : ratio x (j+1) * ratio x j ≤ 1 :=
    (mul_le_mul (decreasing x (Nat.succ_le_succ hij)) (decreasing x hij)
      (by unfold ratio; positivity) (by unfold ratio; positivity)).trans hr
  exact mul_le_of_le_one_left (by unfold term; positivity) hc

private lemma sinDown (x : ℝ) : staysDown (sineBound x) := by
  intro n _ h m hm
  unfold sineBound at *
  rw [show index (n+2) = index n + 2 by unfold index; omega] at h
  rcases show index (m+1) = index m ∨ index (m+1) = index m + 2 by
    unfold index; omega with h' | h'
  · exact le_of_eq (congrArg (term x) h')
  rw [h']
  by_cases hx : x = 0
  · simp [hx, term, show index m ≠ 0 by unfold index; omega]
  exact down x hx (by unfold index; omega : index n ≤ index m) h

private lemma exponentialDown (x : ℝ) : staysDown (expBound x) := by
  intro n h _ m hm
  unfold expBound at *
  by_cases hx : x = 0
  · simp [hx, term]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : 0 < term x (n+1) := by unfold term; positivity
  have h' := (mul_le_mul_iff_right₀ (by positivity : 0 < max 1 (exp x))).mp h
  rw [step x (n+1)] at h'
  have hr := (mul_le_mul_iff_left₀ ht).mp (h'.trans_eq (one_mul _).symm)
  rw [step x (m+1)]
  exact mul_le_of_le_one_left (by unfold term; positivity)
    ((decreasing x (Nat.succ_le_succ hm)).trans hr)

theorem certificate (x : ℝ) :
    (∀ n : ℕ, |sin x - taylorPoly sin n 0 x| ≤ |x|^(n+1) / (n+1)! ∧
      (Odd n → |sin x - taylorPoly sin n 0 x| ≤ |x|^(n+2) / (n+2)!) ∧
      |exp x - taylorPoly exp n 0 x| ≤ max 1 (exp x) * (|x|^(n+1) / (n+1)!)) ∧
    Tendsto (sineBound x) atTop (𝓝 0) ∧ staysDown (sineBound x) ∧
    Tendsto (expBound x) atTop (𝓝 0) ∧ staysDown (expBound x) := by
  have lim : Tendsto (term x) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop |x|
  refine ⟨?_, lim.comp (show Tendsto index atTop atTop from
    tendsto_atTop_mono (fun n => show n ≤ index n by unfold index; omega) tendsto_id),
    sinDown x, ?_, exponentialDown x⟩
  · intro n
    have hs (k : ℕ) : |error sin k x 0| ≤ term x (k+1) := by
      simpa only [one_mul] using estimate sin x 1 k differentiable_iteratedDeriv_sin
        (fun t _ => abs_iteratedDeriv_sin_le_one _ t)
    refine ⟨hs n, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      have h := hs (n+1)
      have hz : iteratedDeriv (n+1) sin 0 = 0 := by
        rw [show n+1 = 2*(k+1) by omega, iteratedDeriv_even_sin]
        simp
      rw [error_succ, hz, zero_div, zero_mul, sub_zero] at h
      exact h
    · have he (k : ℕ) : iteratedDeriv k exp = exp := by simp [iteratedDeriv_eq_iterate]
      apply estimate exp x (max 1 (exp x)) n (fun k => by rw [he]; exact differentiable_exp)
      intro t ht
      rw [he, abs_of_pos (exp_pos t)]
      rcases le_max_iff.mp ht.2 with ht | ht
      · exact le_max_of_le_left (by simpa using exp_le_exp.mpr ht)
      · exact le_max_of_le_right (exp_le_exp.mpr ht)
  · unfold expBound
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr lim).const_mul (max 1 (exp x))

end
end Arche.Lessons.Astra.ClaimsDevAnaDerivTaylorWanderingCentre2.Bounds
