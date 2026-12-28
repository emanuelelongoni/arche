import Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays1.Shifts

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays1.Polygon
open Finset Function Shifts

def avg (N : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (N:ℂ)⁻¹ * ∑ j ∈ range N, f (x + (j:ℝ)/N)

variable {M N : ℕ} {f : ℝ → ℂ}

lemma step (hN : 0 < N) (pf : Periodic f 1) : Periodic (avg N f) (1/(N:ℝ)) := by
  intro x
  have e := sum_range_succ' (fun j : ℕ => f (x + (j:ℝ)/N)) N
  rw [sum_range_succ] at e
  simp only [Nat.cast_zero, zero_div, add_zero, div_self (show (N:ℝ) ≠ 0 by positivity),
    pf x, Nat.cast_add, Nat.cast_one] at e
  unfold avg
  congr 1
  rw [add_right_cancel e]
  apply sum_congr rfl
  intro j _
  congr 1
  ring

lemma keep (hN : 0 < N) (hp : Periodic f (1/(N:ℝ))) : avg N f = f := by
  funext x
  have e (j : ℕ) : f (x + (j:ℝ)/N) = f x := by simpa [div_eq_mul_inv] using hp.nat_mul j x
  simp [avg, e, nsmul_eq_mul, show (N:ℂ) ≠ 0 by positivity]

lemma comm (M N : ℕ) (f : ℝ → ℂ) : avg M (avg N f) = avg N (avg M f) := by
  funext x
  simp only [avg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [add_right_comm, mul_left_comm]

lemma per (N : ℕ) {p : ℝ} (hp : Periodic f p) : Periodic (avg N f) p := by
  intro x
  unfold avg
  congr 1
  apply sum_congr rfl
  intro j _
  rw [add_right_comm, hp]


lemma absorb {L : ℕ} (hN : 0 < N) (hL : 0 < L) (hd : N ∣ L) (pf : Periodic f 1) :
    avg N (avg L f) = avg L f := by
  obtain ⟨k, rfl⟩ := hd
  apply keep hN
  have e := (step hL pf).nat_mul k
  have hk : 0 < k := Nat.pos_of_mul_pos_left hL
  rwa [show (k:ℝ) * (1 / (↑(N*k) : ℝ)) = 1 / N by push_cast; field_simp] at e

lemma compose (hM : 0 < M) (hN : 0 < N) (pf : Periodic f 1) :
    avg M (avg N f) = avg (M.lcm N) f := by
  have hL := Nat.lcm_pos hM hN
  have h := ((per M (step hN pf)).int_mul (M.gcdA N)).add_period
    ((step hM (per N pf)).int_mul (M.gcdB N))
  have g : (M.gcd N : ℝ) = M * (M.gcdA N : ℝ) + N * (M.gcdB N : ℝ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab M N
  have d : (M.gcd N : ℝ) * (M.lcm N : ℝ) = M * (N:ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm M N
  rw [g] at d
  rw [show (M.gcdA N : ℝ) * (1 / N) + (M.gcdB N : ℝ) * (1 / M) = 1 / (M.lcm N : ℝ) by
        field_simp
        nlinarith only [d]] at h
  rw [← keep hL h, comm (M.lcm N) M, comm (M.lcm N) N,
      absorb hN hL (Nat.dvd_lcm_right M N) pf, absorb hM hL (Nat.dvd_lcm_left M N) pf]

lemma root (hN : 0 < N) (n : ℤ) : wave n (1/N) = 1 ↔ (N:ℤ) ∣ n := by
  rw [wave, Complex.exp_eq_one_iff]
  push_cast
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have e : (n:ℂ) = N * (k:ℂ) := by
      field_simp [Real.pi_ne_zero, Complex.I_ne_zero] at hk
      linear_combination hk
    exact_mod_cast e
  · rintro ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp


lemma filter_wave (hN : 0 < N) (n : ℤ) :
    avg N (wave n) = if (N:ℤ) ∣ n then wave n else 0 := by
  split
  next hd =>
    apply keep hN
    intro x
    rw [wave_add, (root hN n).mpr hd, mul_one]
  next hd =>
    funext x
    have e : avg N (wave n) (x + 1/N) = avg N (wave n) x * wave n (1/N) := by
      unfold avg
      rw [mul_assoc, sum_mul]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [add_right_comm, ← wave_add]
    rw [step hN (wave_periodic n) x] at e
    exact (mul_eq_zero.mp (show avg N (wave n) x * (wave n (1/N) - 1) = 0 by
      rw [mul_sub, ← e, mul_one, sub_self])).resolve_right
        (sub_ne_zero.mpr (mt (root hN n).mp hd))

lemma filter_coeff (hN : 0 < N) (hf : Continuous f) (pf : Periodic f 1) (n : ℤ) :
    coeff (avg N f) n = if (N:ℤ) ∣ n then coeff f n else 0 := by
  have int (j : ℕ) (_ : j ∈ range N) : IntervalIntegrable
      (fun x => f (x + (j:ℝ)/N) * wave (-n) x) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  calc
    _ = (N:ℂ)⁻¹ * ∑ j ∈ range N, coeff (fun x => f (x + (j:ℝ)/N)) n := by
      simp only [coeff, avg, mul_assoc, sum_mul]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum int]
    _ = avg N (wave n) 0 * coeff f n := by
      simp only [shift hf pf, avg, zero_add, mul_assoc, sum_mul]
    _ = _ := by
      rw [filter_wave hN]
      split <;> simp [wave]

theorem certificate (hM : 0 < M) (hN : 0 < N) (n : ℤ) :
    (avg N (wave n) = if (N:ℤ) ∣ n then wave n else 0) ∧
    (∀ g : ℝ → ℂ, Continuous g → Periodic g 1 →
      coeff (avg N g) n = if (N:ℤ) ∣ n then coeff g n else 0) ∧
    (∀ g : ℝ → ℂ, Periodic g 1 → avg M (avg N g) = avg (M.lcm N) g) :=
  ⟨filter_wave hN n, fun _ hf pf => filter_coeff hN hf pf n, fun _ pf => compose hM hN pf⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays1.Polygon
