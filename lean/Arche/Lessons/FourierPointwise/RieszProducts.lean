import Mathlib
import Arche.Lessons.FourierPointwise.Shared

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierPointwise.RieszProducts
open Shared (wave coeff)

variable {m : ℕ}

/-- The finite Riesz product `∏ (1 + Re(u_k e^{2πiλ_k x}))`, a real function. -/
def R (lam : Fin m → ℤ) (u : Fin m → ℂ) (x : ℝ) : ℝ := ∏ k, (1 + (u k * wave (lam k) x).re)

/-- The digits: all families with entries `-1`, `0`, `1`. -/
def E (m : ℕ) : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => {-1, 0, 1}

/-- The frequency that belongs to a family of digits. -/
def freq (lam : Fin m → ℤ) (ε : Fin m → ℤ) : ℤ := ∑ k, ε k * lam k

/-- One factor of the coefficient `c_ε`. -/
def fac (z : ℂ) (d : ℤ) : ℂ := if d = 1 then z / 2 else if d = -1 then conj z / 2 else 1

lemma mem_E {ε : Fin m → ℤ} : ε ∈ E m ↔ ∀ k, ε k = -1 ∨ ε k = 0 ∨ ε k = 1 := by
  simp [E, Fintype.mem_piFinset]

lemma abs_E {ε : Fin m → ℤ} (h : ε ∈ E m) (k : Fin m) : |ε k| ≤ 1 := by
  rcases mem_E.mp h k with h | h | h <;> simp [h]

lemma wave_sum (lam ε : Fin m → ℤ) (x : ℝ) : ∏ k, wave (ε k * lam k) x = wave (freq lam ε) x := by
  simp only [wave, ← Complex.exp_sum, freq]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Step 1. The expansion over all families of digits. -/
lemma expand (lam : Fin m → ℤ) (u : Fin m → ℂ) (x : ℝ) :
    (R lam u x : ℂ) = ∑ ε ∈ E m, (∏ k, fac (u k) (ε k)) * wave (freq lam ε) x := by
  have factor (k : Fin m) : ((1 + (u k * wave (lam k) x).re : ℝ) : ℂ) =
      ∑ d ∈ ({-1, 0, 1} : Finset ℤ), fac (u k) d * wave (d * lam k) x := by
    have hc : conj (wave (lam k) x) = wave (-lam k) x := by
      rw [← Shared.wave_fourier, ← Shared.wave_fourier, AddCircle.fourier_neg]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [fac]
    push_cast
    rw [Complex.re_eq_add_conj, map_mul, hc]
    norm_num
    ring
  rw [R, Complex.ofReal_prod]
  simp only [factor]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Finset.prod_mul_distrib, wave_sum]

/-- The coefficients of the product: add up the families with the given frequency. -/
lemma coeff_R (lam : Fin m → ℤ) (u : Fin m → ℂ) (n : ℤ) :
    coeff (fun x => (R lam u x : ℂ)) n =
      ∑ ε ∈ E m, if freq lam ε = n then ∏ k, fac (u k) (ε k) else 0 := by
  simp only [coeff, expand, Finset.sum_mul, mul_assoc, Shared.wave_mul]
  rw [intervalIntegral.integral_finsetSum fun ε _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [intervalIntegral.integral_const_mul, Shared.wave_mean]
  simp only [← sub_eq_add_neg, sub_eq_zero, mul_ite, mul_one, mul_zero]

variable {lam : Fin m → ℤ} {M : ℝ}

/-- The sum of the frequencies below `k`. -/
def low (lam : Fin m → ℤ) (k : Fin m) : ℝ := ∑ j ∈ Finset.univ.filter (· < k), (lam j : ℝ)

/-- Step 2. All smaller frequencies together are less than `λ_k/(M-1)`. -/
lemma low_lt (h1 : ∀ k, 1 ≤ lam k) (hM : 3 ≤ M)
    (hg : ∀ k l : Fin m, (k : ℕ) + 1 = l → M * lam k ≤ lam l) (k : Fin m) :
    low lam k < lam k / (M - 1) := by
  rw [lt_div_iff₀ (by linarith)]
  obtain ⟨n, hn⟩ := k
  induction n with
  | zero =>
    have : (1 : ℝ) ≤ lam ⟨0, hn⟩ := by exact_mod_cast h1 _
    have e : low lam ⟨0, hn⟩ = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have := (Finset.mem_filter.mp hj).2
      simp [Fin.lt_def] at this
    rw [e]; linarith
  | succ n ih =>
    have hn' : n < m := by omega
    have ih := ih hn'
    have e : low lam ⟨n+1, hn⟩ = lam ⟨n, hn'⟩ + low lam ⟨n, hn'⟩ := by
      have : (Finset.univ.filter (· < (⟨n+1, hn⟩ : Fin m))) =
          insert ⟨n, hn'⟩ (Finset.univ.filter (· < (⟨n, hn'⟩ : Fin m))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
          Fin.ext_iff]
        omega
      rw [low, this, Finset.sum_insert (by simp), low]
    have := hg ⟨n, hn'⟩ ⟨n+1, hn⟩ rfl
    rw [e]; linarith

/-- If the digits above `k` vanish, the frequency differs from its top term by little. -/
lemma top (h1 : ∀ k, 1 ≤ lam k) {δ : Fin m → ℤ} {c : ℤ} (hc : ∀ j, |δ j| ≤ c) {k : Fin m}
    (hk : ∀ j, k < j → δ j = 0) :
    |(freq lam δ : ℝ) - δ k * lam k| ≤ c * low lam k := by
  have e : (freq lam δ : ℝ) - δ k * lam k =
      ∑ j ∈ Finset.univ.filter (· < k), (δ j : ℝ) * lam j := by
    rw [freq]
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not _ (· < k),
      Finset.sum_eq_single (s := Finset.univ.filter fun j => ¬ j < k) k]
    · ring
    · intro j hj hjk
      have : k < j := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) (Ne.symm hjk)
      simp [hk j this]
    · simp
  rw [e, low, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have : (0 : ℝ) ≤ lam j := by exact_mod_cast (zero_le_one.trans (h1 j))
  rw [abs_mul, abs_of_nonneg this]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc j) this

/-- The largest index at which a nonzero family does not vanish. -/
lemma largest {δ : Fin m → ℤ} (h : δ ≠ 0) : ∃ k, δ k ≠ 0 ∧ ∀ j, k < j → δ j = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => δ j ≠ 0) id
    ⟨i, by simpa using hi⟩
  refine ⟨k, by simpa using hk, fun j hj => ?_⟩
  by_contra hne
  exact absurd (hmax j (by simpa using hne)) (not_le.mpr hj)

/-- Step 2. Different digits give different frequencies. -/
lemma unique (h1 : ∀ k, 1 ≤ lam k) (hM : 3 ≤ M)
    (hg : ∀ k l : Fin m, (k : ℕ) + 1 = l → M * lam k ≤ lam l) {ε ε' : Fin m → ℤ}
    (h : ε ∈ E m) (h' : ε' ∈ E m) (eq : freq lam ε = freq lam ε') : ε = ε' := by
  by_contra hne
  obtain ⟨k, hk, hz⟩ := largest (sub_ne_zero.mpr hne)
  have b := top h1 (δ := ε - ε') (c := 2) (fun j => (abs_sub _ _).trans
    (by have := abs_E h j; have := abs_E h' j; omega)) hz
  have z : freq lam (ε - ε') = 0 := by
    simp only [freq, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at eq ⊢
    omega
  have hl : (1 : ℝ) ≤ lam k := by exact_mod_cast h1 k
  have lk := low_lt h1 hM hg k
  have half : (lam k : ℝ) / (M - 1) ≤ lam k / 2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  rw [z, Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ lam k)] at b
  have one : (1 : ℝ) ≤ |((ε - ε') k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  push_cast at b
  nlinarith

/-- Step 3. The coefficient at the frequency of a family is `c_ε`. -/
lemma coeff_freq (h1 : ∀ k, 1 ≤ lam k) (hM : 3 ≤ M)
    (hg : ∀ k l : Fin m, (k : ℕ) + 1 = l → M * lam k ≤ lam l) (u : Fin m → ℂ)
    {ε : Fin m → ℤ} (h : ε ∈ E m) :
    coeff (fun x => (R lam u x : ℂ)) (freq lam ε) = ∏ k, fac (u k) (ε k) := by
  rw [coeff_R, Finset.sum_eq_single ε]
  · simp
  · intro ε' h' hne
    exact ite_eq_right fun eq => hne (unique h1 hM hg h' h eq)
  · exact fun hn => absurd h hn

/-- ana.fourier-pointwise.riesz-products.proof. Finite Riesz products: they are nonnegative with
integral one, their coefficient at `λ_k` is `u_k/2`, and every positive frequency is close to
some `λ_k`. -/
theorem rieszProducts (lam : Fin m → ℤ) (h1 : ∀ k, 1 ≤ lam k) (hM : 3 ≤ M)
    (hg : ∀ k l : Fin m, (k : ℕ) + 1 = l → M * lam k ≤ lam l)
    (u : Fin m → ℂ) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ((∀ x, 0 ≤ R lam u x) ∧ (∫ x in (0:ℝ)..1, R lam u x) = 1) ∧
    (∀ k, coeff (fun x => (R lam u x : ℂ)) (lam k) = u k / 2) ∧
    (∀ n : ℤ, 1 ≤ n → coeff (fun x => (R lam u x : ℂ)) n ≠ 0 →
      ∃ k, |(n : ℝ) - lam k| ≤ lam k / (M - 1)) := by
  refine ⟨⟨fun x => Finset.prod_nonneg fun k _ => ?_, ?_⟩, fun k => ?_, fun n hn hne => ?_⟩
  · have := Complex.abs_re_le_norm (u k * wave (lam k) x)
    rw [norm_mul, Shared.wave_norm, mul_one] at this
    have := this.trans (hu k)
    linarith [(abs_le.mp this).1]
  · have h := coeff_freq h1 hM hg u (ε := 0) (mem_E.mpr fun k => by simp)
    have f0 : freq lam 0 = 0 := by simp [freq]
    rw [f0] at h
    simp only [coeff, neg_zero, Shared.wave_zero, mul_one, intervalIntegral.integral_ofReal] at h
    apply Complex.ofReal_injective
    rw [h]
    simp [fac]
  · have h := coeff_freq h1 hM hg u (ε := Pi.single k 1) (mem_E.mpr fun j => by
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj])
    have f0 : freq lam (Pi.single k 1) = lam k := by simp [freq, Pi.single_apply]
    rw [f0] at h
    rw [h, Finset.prod_eq_single k]
    · simp [fac]
    · intro j _ hj
      simp [fac, hj]
    · simp
  · rw [coeff_R] at hne
    obtain ⟨ε, hε, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hf : freq lam ε = n := by
      by_contra hc
      exact hz (ite_eq_right hc)
    have h0 : ε ≠ 0 := by
      rintro rfl
      simp [freq] at hf
      omega
    obtain ⟨k, hk, hz⟩ := largest h0
    have b := top h1 (c := 1) (abs_E hε) hz
    have lk := low_lt h1 hM hg k
    have hl : (1 : ℝ) ≤ lam k := by exact_mod_cast h1 k
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have half : (lam k : ℝ) / (M - 1) ≤ lam k / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    rw [hf] at b
    push_cast at b
    refine ⟨k, ?_⟩
    rcases mem_E.mp hε k with h | h | h
    · rw [h] at b
      push_cast at b
      linarith [(abs_le.mp b).2]
    · exact absurd h hk
    · rw [h] at b
      push_cast at b
      rw [one_mul, one_mul] at b
      exact b.trans lk.le

end Arche.Lessons.FourierPointwise.RieszProducts
