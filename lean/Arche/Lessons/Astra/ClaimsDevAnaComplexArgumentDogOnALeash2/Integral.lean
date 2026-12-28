import Arche.Lessons.ComplexAnalysis.Argument

open Metric Complex Filter
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Integral
open Arche.Lessons.ComplexAnalysis.Argument

def quotientIntegral (f : ℂ → ℂ) : ℂ :=
  1 / (2 * π * I) * ∮ z in C(0, 5/2), deriv f z / f z

private lemma evaluate (f : ℂ → ℂ) (s : Finset ℂ) (m : ℕ)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (incl : ∀ z, ‖z‖ ≤ 5/2 → f z = 0 → z ∈ s)
    (actual : ∀ z ∈ s, ‖z‖ < 5/2 ∧ f z = 0)
    (ord : ∀ z ∈ s, analyticOrderAt f z = (m : ℕ∞)) :
    quotientIntegral f = (s.card : ℂ) * m := by
  classical
  obtain ⟨fin, eq⟩ := argument (f := f) (c := 0) (R := 5/2) (by norm_num)
    (fun z _ => hf z) (by
      intro z hz hz0
      rw [mem_sphere, dist_zero_right] at hz
      exact hz.not_lt (actual z (incl z hz.le hz0)).1)
  have hs : fin.toFinset = s := by
    ext z
    rw [fin.mem_toFinset]
    change (z ∈ closedBall (0 : ℂ) (5/2) ∧ f z = 0) ↔ _
    rw [mem_closedBall, dist_zero_right]
    exact ⟨fun h => incl z h.1 h.2, fun h => ⟨(actual z h).1.le, (actual z h).2⟩⟩
  rw [quotientIntegral, ← eq, count, dite_eq_left fin, hs]
  have hm : ∑ z ∈ s, analyticOrderNatAt f z = ∑ _z ∈ s, m :=
    Finset.sum_congr rfl fun z hz => by simp [analyticOrderNatAt, ord z hz]
  rw [hm]
  simp

private lemma poly : quotientIntegral (fun z => (z - 1)^2 * (z - 3)) = 2 := by
  let f : ℂ → ℂ := fun z => (z - 1)^2 * (z - 3)
  have ha : ∀ z, AnalyticAt ℂ f z := by intro z; unfold f; fun_prop
  have h := evaluate f {1} 2 ha (by
    intro z hz h
    simp [f, sub_eq_zero] at h
    rcases h with rfl | rfl
    · simp
    · norm_num at hz) (by simp [f]; norm_num) (by
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    refine ((ha _).analyticOrderAt_eq_natCast).mpr ⟨fun w => w - 3, by fun_prop,
      by norm_num, Eventually.of_forall fun w => ?_⟩
    simp [f])
  simpa [f] using h

private lemma sine : quotientIntegral (fun z => sin (π * z)) = 5 := by
  classical
  let f : ℂ → ℂ := fun z => sin (π * z)
  let s := Finset.Icc (-2 : ℤ) 2
  let e : ℤ ↪ ℂ := ⟨Int.cast, Int.cast_injective⟩
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : ∀ z, AnalyticAt ℂ f z := by intro z; unfold f; fun_prop
  have roots : ∀ z ∈ s.map e, ‖z‖ < 5/2 ∧ f z = 0 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hz
    change ‖(k : ℂ)‖ < 5/2 ∧ sin (π * (k : ℂ)) = 0
    rw [Complex.norm_intCast, mul_comm, sin_int_mul_pi]
    have h := Finset.mem_Icc.mp hk
    have h' : |(k : ℝ)| ≤ 2 := by exact_mod_cast (abs_le.mpr h)
    exact ⟨by linarith, rfl⟩
  have h := evaluate f (s.map e) 1 ha (by
    intro z hz he
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp he
    rw [mul_comm] at hk
    have hzk := mul_right_cancel₀ hp hk
    subst z
    rw [Complex.norm_intCast] at hz
    have hb : |(k : ℝ)| < 3 := by linarith
    have hb' : |k| < 3 := by exact_mod_cast hb
    obtain ⟨lo, hi⟩ := abs_lt.mp hb'
    exact Finset.mem_map.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩) roots (by
      intro z hz
      have h0 := (roots z hz).2
      rw [Nat.cast_one]
      apply (ha z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
      have hd : deriv f z = cos (π * z) * π := by
        simpa [f] using (((hasDerivAt_id' z).const_mul (π : ℂ)).csin.deriv)
      rw [hd]
      apply mul_ne_zero _ hp
      rcases sin_eq_zero_iff_cos_eq.mp h0 with h | h <;> rw [h] <;> norm_num)
  have hs : s.card = 5 := by decide
  simpa [f, hs] using h

theorem certificate :
    quotientIntegral (fun z => (z - 1)^2 * (z - 3)) = 2 ∧
    quotientIntegral (fun z => sin (π * z)) = 5 ∧ quotientIntegral exp = 0 := by
  refine ⟨poly, sine, ?_⟩
  simpa using evaluate exp ∅ 0 (by intro z; fun_prop)
    (fun z _ h => (exp_ne_zero z h).elim) (by simp) (by simp)

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Integral
