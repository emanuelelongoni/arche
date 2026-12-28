import Arche.Lessons.Padic.ProductFormula

set_option autoImplicit false

namespace Arche.Developments.WhoPays.Claim6

open Filter Topology Arche.Lessons.Padic

/-!
Certificate for the claim `m6` of `dev.nt.places.approximation.who-pays`, stated in the problem
"Infinitely many wishes, one after the other".

`padicNorm p x` is the size of the fraction `x` at the prime `p`. The product formula is the
certificate of the atom `nt.padic.product-formula`.
-/

/-- The sequence `x` converges to 1 in the usual sense and to 0 in the sense of every prime. -/
def Wishes (x : ℕ → ℚ) : Prop :=
  Tendsto x atTop (𝓝 1) ∧
    ∀ p : ℕ, p.Prime → Tendsto (fun n => padicNorm p (x n - 0)) atTop (𝓝 0)

/-- The fractions `n! / (n! + 1)` fulfil all wishes. -/
theorem wishes_factorial : Wishes fun n => (n.factorial : ℚ) / (n.factorial + 1) := by
  constructor
  · have h : Tendsto (fun n : ℕ => ((n.factorial : ℕ) : ℚ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
    have h' : Tendsto (fun n : ℕ => 1 - ((n.factorial : ℚ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_atTop_add_const_right _ 1 h).inv_tendsto_atTop
    rw [sub_zero] at h'
    refine h'.congr fun n => ?_
    have : (n.factorial : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun k : ℕ => ((p : ℚ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hpow ε hε
    refine ⟨p ^ (k + 1), fun n hn => ?_⟩
    have hdvd : p ^ (k + 1) ∣ n.factorial := Nat.dvd_factorial (pow_pos hp.pos _) hn
    have hden : padicNorm p ((n.factorial : ℚ) + 1) = 1 := by
      have : ¬ p ∣ n.factorial + 1 := fun h => hp.one_lt.ne'
        (Nat.dvd_one.1 ((Nat.dvd_add_right ((dvd_pow_self p k.succ_ne_zero).trans hdvd)).1 h))
      exact_mod_cast (padicNorm.nat_eq_one_iff (p := p) _).2 this
    have hnum : padicNorm p (n.factorial : ℚ) ≤ ((p : ℚ)⁻¹) ^ k := by
      have h := (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := (n.factorial : ℤ))).1
        (by exact_mod_cast (pow_dvd_pow p k.le_succ).trans hdvd)
      rw [zpow_neg, zpow_natCast, ← inv_pow] at h
      exact_mod_cast h
    rw [sub_zero, padicNorm.div, hden, div_one]
    refine lt_of_le_of_lt ?_ (hk k le_rfl)
    have hd (q : ℚ) (hq : 0 ≤ q) : dist q 0 = (q : ℝ) := by
      rw [Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_nonneg (by exact_mod_cast hq)]
    rw [hd _ (padicNorm.nonneg _), hd _ (by positivity)]
    exact_mod_cast hnum

/-- If a sequence fulfils all wishes and `S` is a finite set of primes, then from some term on the
fractions are not 0 and have a size larger than 1 at some prime outside `S`. -/
theorem somebody_pays {x : ℕ → ℚ} (hx : Wishes x) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ᶠ n in atTop, x n ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ 1 < padicNorm p (x n) := by
  classical
  have hS' : ∀ p ∈ insert 2 S, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Nat.prime_two
    · exact hS p hp
  have hsmall : ∀ᶠ n in atTop, ∀ p ∈ insert 2 S, padicNorm p (x n) < 1 / 2 := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have h := hx.2 p (hS' p hp)
    simp only [sub_zero] at h
    exact h.eventually_lt_const (by norm_num)
  filter_upwards [hsmall, hx.1.eventually_lt_const (show (1 : ℚ) < 3 / 2 by norm_num),
    hx.1.eventually_const_lt (show (0 : ℚ) < 1 by norm_num)] with n h2 hlt hpos
  refine ⟨hpos.ne', ?_⟩
  by_contra! hno
  obtain ⟨T, hT, hout, hprod⟩ := ProductFormula.formula (x n) hpos.ne'
  have hle : ∀ p : ℕ, p.Prime → padicNorm p (x n) ≤ 1 := by
    intro p hp
    by_cases hpS : p ∈ insert 2 S
    · exact (h2 p hpS).le.trans (by norm_num)
    · exact hno p hp fun h => hpS (Finset.mem_insert_of_mem h)
  have h2T : 2 ∈ T := by
    by_contra h
    have h1 := hout 2 Nat.prime_two h
    have := h2 2 (Finset.mem_insert_self 2 S)
    rw [h1] at this
    norm_num at this
  have hbound : ∏ p ∈ T, padicNorm p (x n) < 1 / 2 := by
    rw [← Finset.mul_prod_erase T _ h2T]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) ?_)
      (h2 2 (Finset.mem_insert_self 2 S))
    exact Finset.prod_le_one₀ (fun p _ => padicNorm.nonneg _)
      fun p hp => hle p (hT p (Finset.mem_of_mem_erase hp))
  rw [abs_of_pos hpos] at hprod
  nlinarith

/-- The claim `m6`. -/
theorem certificate :
    (∃ x : ℕ → ℚ, Wishes x) ∧
    ∀ x : ℕ → ℚ, Wishes x → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∀ᶠ n in atTop, x n ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ 1 < padicNorm p (x n) :=
  ⟨⟨_, wishes_factorial⟩, fun _ hx => somebody_pays hx⟩

end Arche.Developments.WhoPays.Claim6
