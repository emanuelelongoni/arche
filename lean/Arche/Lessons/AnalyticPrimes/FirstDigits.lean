import Mathlib
import Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem
import Arche.Lessons.AnalyticPrimes.LogRatio

namespace Arche.Lessons.AnalyticPrimes.FirstDigits
open Real Chebyshev Finset Filter Topology
noncomputable section

/-- x.nt.analytic.first-digits.solution, a count increase detects a prime in the half-open interval. -/
theorem interval {x d : ℝ} (hx : 0 < x) (hd : 1 < d) :
    ⌊x⌋₊.primeCounting < ⌊d*x⌋₊.primeCounting ↔
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ d*x := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  constructor
  · intro h
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card h
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    have hn' : ⌊x⌋₊ < p := lt_of_not_ge fun h' => hn (Nat.mem_primesLE.mpr ⟨h',hp'⟩)
    exact ⟨p,hp',(Nat.floor_lt hx.le).mp hn',
      (Nat.le_floor_iff (by positivity : 0 ≤ d*x)).mp hle⟩
  · rintro ⟨p,hp,hl,hu⟩
    have hs := Nat.primesLE_mono (Nat.floor_mono (show x ≤ d*x by nlinarith))
    refine card_lt_card ⟨hs, fun h => ?_⟩
    have hm := h ((Nat.mem_primesLE (p := p)).mpr
      ⟨(Nat.le_floor_iff (by positivity : 0 ≤ d*x)).mpr hu, hp⟩)
    exact ((Nat.floor_lt hx.le).mpr hl).not_ge (Nat.mem_primesLE.mp hm).1

/-- x.nt.analytic.first-digits.solution, step 1: the count grows by a factor that tends to `d`. -/
theorem ratio {d : ℝ} (hd : 1 < d) :
    Tendsto (fun x : ℝ => (⌊d*x⌋₊.primeCounting : ℝ) / ⌊x⌋₊.primeCounting) atTop (𝓝 d) := by
  have hd0 : 0 < d := by linarith
  have h := PrimeNumberTheorem.primeNumberTheorem.1
  have h' := h.comp (tendsto_id.const_mul_atTop hd0)
  have logs := LogRatio.logRatio hd0
  have q := ((h'.div h one_ne_zero).const_mul d).mul logs
  simp only [div_one, mul_one] at q
  refine q.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have h1 : 0 < log x := log_pos (by linarith)
  have h2 : 0 < log (d*x) := log_pos (by nlinarith)
  have h3 : (⌊x⌋₊.primeCounting : ℝ) ≠ 0 := by
    have : 0 < ⌊x⌋₊.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_pos.mpr ⟨2, Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx), Nat.prime_two⟩⟩
    exact_mod_cast this.ne'
  simp only [Function.comp_apply, id, Pi.div_apply]
  field_simp

/-- x.nt.analytic.first-digits.solution (a). -/
theorem between {c : ℝ} (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) < c*x := by
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  filter_upwards [(ratio hd).eventually_const_lt hd, eventually_gt_atTop 0] with x h hx
  have grow : ⌊x⌋₊.primeCounting < ⌊d*x⌋₊.primeCounting := by
    rcases Nat.eq_zero_or_pos ⌊x⌋₊.primeCounting with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at h
      linarith
    · exact_mod_cast (one_lt_div (by exact_mod_cast h0)).mp h
  obtain ⟨p, hp, hl, hu⟩ := (interval hx hd).mp grow
  exact ⟨p, hp, hl, hu.trans_lt (by gcongr)⟩

/-- Division by `10^k` removes the last `k` decimal digits. -/
private lemma leading (k n : ℕ) : Nat.digits 10 (n / 10^k) <:+ Nat.digits 10 n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.digits_def' (by norm_num : 1 < 10) hn]
    exact (ih (n / 10)).trans (List.suffix_cons _ _)

/-- A number from `a·10^k` to below `(a+1)·10^k` begins with the digits of `a`. -/
theorem begins {a k p : ℕ} (hl : a * 10^k < p) (hu : p < (a+1) * 10^k) :
    Nat.digits 10 a <:+ Nat.digits 10 p := by
  have hq : p / 10^k = a := Nat.div_eq_of_lt_le hl.le hu
  exact hq ▸ leading k p

/-- x.nt.analytic.first-digits.solution: (a) for each `c > 1` and all large `x` there is a prime
strictly between `x` and `c x`; (b) for each `a ≥ 1` the decimal digits of some prime begin with
those of `a` (`Nat.digits` lists the lowest digit first, so the digits of `a` are a suffix). -/
theorem firstDigits :
    (∀ c : ℝ, 1 < c → ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) < c*x) ∧
    ∀ a : ℕ, 1 ≤ a → ∃ p : ℕ, p.Prime ∧ Nat.digits 10 a <:+ Nat.digits 10 p := by
  refine ⟨fun c hc => between hc, fun a ha => ?_⟩
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hc : (1:ℝ) < (a+1)/a := by rw [lt_div_iff₀ ha0]; linarith
  have grow : Tendsto (fun k : ℕ => (a:ℝ) * 10^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop ha0
  obtain ⟨k, p, hp, hl, hu⟩ := (grow.eventually (between hc)).exists
  refine ⟨p, hp, begins (k := k) (by exact_mod_cast hl) ?_⟩
  have : (a+1)/a * ((a:ℝ) * 10^k) = (a+1) * 10^k := by field_simp
  rw [this] at hu
  exact_mod_cast hu

end
end Arche.Lessons.AnalyticPrimes.FirstDigits
