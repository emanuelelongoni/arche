import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation1.Aliasing
open Complex
open scoped Real
noncomputable section

def coeff (f : ℝ → ℂ) := AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) f
def N (n : ℕ) := 2*n+1
def grid (n l : ℕ) : ℝ := 2*π*l/N n
def wave (j : ℤ) (x : ℝ) : ℂ := cexp (j * (x * I))
def band (n : ℕ) := Finset.Icc (-(n:ℤ)) (n:ℤ)
def gamma (n : ℕ) (f : ℝ → ℂ) (j : ℤ) : ℂ :=
  (∑ l ∈ Finset.range (N n), f (grid n l) * wave (-j) (grid n l)) / N n
def poly (n : ℕ) (a : ℤ → ℂ) (x : ℝ) := ∑ j ∈ band n, a j * wave j x
def F (n : ℕ) (f : ℝ → ℂ) := poly n (gamma n f)

lemma series (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hc : Summable (fun j => ‖coeff f j‖)) (x : ℝ) :
    HasSum (fun j => coeff f j * wave j x) (f x) := by
  let T := 2*π - 0
  let _ : Fact (0 < T) := ⟨by unfold T; rw [sub_zero]; positivity⟩
  have ht : Function.Periodic f T := by simpa [T] using hp
  let g : C(AddCircle T, ℂ) := ⟨AddCircle.liftIoc T 0 f,
    AddCircle.liftIoc_continuous (ht 0).symm hf.continuousOn⟩
  have h := AddCircle.hasSum_fourier_series_apply_of_summable (f := g) (Summable.of_norm hc) (x : AddCircle T)
  rw [show g (x : AddCircle T) = f x from AddCircle.liftIoc_coe_apply_of_periodic ht 0 x] at h
  refine h.congr_fun fun j => ?_
  change coeff f j * wave j x = coeff f j * AddCircle.fourier j (x : AddCircle T)
  rw [wave, AddCircle.fourier_coe_apply]
  congr 2
  unfold T
  push_cast
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

lemma size (j : ℤ) (x : ℝ) : ‖wave j x‖ = 1 := by simp [wave, norm_exp]

lemma mulWave (i j : ℤ) (x : ℝ) : wave i x * wave (-j) x = wave (i-j) x := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma npos (n : ℕ) : 0 < N n := by unfold N; omega

private lemma root (n : ℕ) (j : ℤ) :
    wave j (grid n 1) = 1 ↔ (N n : ℤ) ∣ j := by
  have hn : (N n : ℂ) ≠ 0 := by exact_mod_cast (npos n).ne'
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [wave, grid, Complex.exp_eq_one_iff]
  push_cast
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k, ?_⟩
    field_simp at h
    norm_cast at h
    exact_mod_cast h
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp
    <;> ring

private lemma power (n l : ℕ) (j : ℤ) :
    wave j (grid n l) = wave j (grid n 1)^l := by
  rw [wave,wave,← Complex.exp_natCast_mul,grid,grid]
  congr 1
  push_cast
  ring

lemma orth (n : ℕ) (j : ℤ) :
    (∑ l ∈ Finset.range (N n), wave j (grid n l)) / N n =
      if (N n : ℤ) ∣ j then 1 else 0 := by
  have hn : (N n : ℂ) ≠ 0 := by exact_mod_cast (npos n).ne'
  simp_rw [power]
  split_ifs with h
  · simp [(root n j).mpr h, hn]
  · have hz : wave j (grid n 1)^N n = 1 := by
      rw [← power, wave, grid]
      push_cast
      rw [mul_div_cancel_right₀ _ hn, ← mul_assoc, mul_assoc _ (π:ℂ) I, ← mul_assoc]
      exact exp_int_mul_two_pi_mul_I j
    have he := geom_sum_mul (wave j (grid n 1)) (N n)
    rw [hz, sub_self] at he
    rw [(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (mt (root n j).mp h)), zero_div]

private def rep (n : ℕ) (i : ℤ) := (i+n) % (N n : ℤ) - n

private lemma inside (n : ℕ) (i : ℤ) : rep n i ∈ band n := by
  rw [band,Finset.mem_Icc,rep]
  have hp : 0 < (N n:ℤ) := by exact_mod_cast npos n
  have a := Int.emod_nonneg (i+n) hp.ne'
  have b := Int.emod_lt_of_pos (i+n) hp
  unfold N at *
  omega

private lemma same (n : ℕ) (i : ℤ) : (N n:ℤ) ∣ i - rep n i := by
  rw [rep, show i - ((i+n) % (N n:ℤ) - n) = (i+n) - (i+n) % (N n:ℤ) by ring]
  exact Int.dvd_self_sub_emod _ _

private lemma unique {n : ℕ} {i j : ℤ} (hi : i ∈ band n) (hj : j ∈ band n)
    (h : (N n:ℤ) ∣ i-j) : i = j := by
  by_contra he
  have e := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he)) (dvd_abs.mpr h)
  simp only [band, Finset.mem_Icc, N] at *
  omega
