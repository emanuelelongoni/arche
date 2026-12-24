import Mathlib.Data.Int.CardIntervalMod
import Arche.Lessons.ArithmeticFunctions.ChebyshevOrder
import Arche.Lessons.SieveMethods.Gallagher

namespace Arche.Lessons.SieveMethods.FewClasses
open Finset Real Filter Topology
open Arche.Lessons.ArithmeticFunctions.ChebyshevOrder

noncomputable def theta (y : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊y⌋₊, log p

/-- x.nt.sieves.few-classes.solution, step 1. -/
theorem thetaOrder : ∀ᶠ y : ℝ in atTop, y / 24 ≤ theta y ∧ theta y ≤ 5 * y := by
  have hlog : ∀ᶠ y : ℝ in atTop, log y ≤ 1/12 * y ^ (1/2 : ℝ) := by
    have := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
      (show (0:ℝ) < 1/12 by norm_num)
    filter_upwards [this, eventually_ge_atTop 1] with y hy h1
    rwa [norm_of_nonneg (log_nonneg h1), norm_of_nonneg (by positivity)] at hy
  filter_upwards [hlog, eventually_ge_atTop 2] with y hy h2
  have hy0 : 0 < y := by linarith
  have hl : 0 < log y := log_pos (by linarith)
  rw [← sqrt_eq_rpow] at hy
  obtain ⟨c1, c2⟩ := chebyshevOrder y h2
  have hsq := sq_sqrt hy0.le
  have hs := sqrt_nonneg y
  constructor
  · -- the primes between `√y` and `y`
    let U := (Nat.primesLE ⌊y⌋₊).filter fun p : ℕ => √y < p
    let L := (Nat.primesLE ⌊y⌋₊).filter fun p : ℕ => ¬ √y < p
    have hL : (L.card : ℝ) ≤ √y := by
      have : L ⊆ Icc 1 ⌊√y⌋₊ := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h1).one_lt.le, Nat.le_floor (not_lt.mp h2)⟩
      have h := card_le_card this
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact le_trans (by exact_mod_cast h) (Nat.floor_le hs)
    have hcard : (U.card : ℝ) + L.card = Nat.primeCounting ⌊y⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_filter_add_card_filter_not (s := Nat.primesLE ⌊y⌋₊) (fun p : ℕ => √y < p)
    have hU : (U.card : ℝ) * (log y / 2) ≤ theta y := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum U (fun p => log (p:ℝ)) _ fun p hp => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => log_natCast_nonneg p)
      rw [← log_sqrt hy0.le]
      exact log_le_log (sqrt_pos.mpr hy0) (mem_filter.mp hp).2.le
    have h3 : (Nat.primeCounting ⌊y⌋₊ - √y) * (log y / 2) ≤ theta y :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hU
    have h4 : 1/6 * y ≤ Nat.primeCounting ⌊y⌋₊ * log y := by
      have := mul_le_mul_of_nonneg_right c1 hl.le
      rwa [mul_assoc, div_mul_cancel₀ _ hl.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left hy hs]
  · have h3 : theta y ≤ Nat.primeCounting ⌊y⌋₊ * log y := by
      rw [← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => log_le_log ?_ ?_
      · exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      · exact (Nat.le_floor_iff hy0.le).mp (Nat.mem_primesLE.mp hp).1
    refine h3.trans ((mul_le_mul_of_nonneg_right c2 hl.le).trans (le_of_eq ?_))
    field_simp

/-- x.nt.sieves.few-classes.solution, step 2: the bound. -/
theorem bound : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℤ, A ⊆ Icc 1 (N:ℤ) →
    (∀ p : ℕ, p.Prime → (p:ℝ) ≤ 2304 * log N ^ 2 →
      ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ √p) →
    (A.card : ℝ) ≤ C * log N := by
  have hy : Tendsto (fun N : ℕ => 2304 * log (N:ℝ) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hy.eventually thetaOrder)
  refine ⟨max 11520 (N₀ / log 2), fun N hN A hA hcl => ?_⟩
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlN : log 2 ≤ log N := log_le_log (by norm_num) (by exact_mod_cast hN)
  have hl : 0 < log N := hl2.trans_le hlN
  by_cases hlt : N < N₀
  · -- finitely many `N`
    have h1 : (A.card : ℝ) ≤ N := by
      have := card_le_card hA
      rw [Int.card_Icc] at this
      exact_mod_cast this.trans (by simp)
    have h2 : (N:ℝ) ≤ N₀ := by exact_mod_cast hlt.le
    calc (A.card:ℝ) ≤ N₀ / log 2 * log 2 := by rw [div_mul_cancel₀ _ hl2.ne']; linarith
      _ ≤ N₀ / log 2 * log N := mul_le_mul_of_nonneg_left hlN (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le)
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨t1, t2⟩ := hN₀ N (not_lt.mp hlt)
  set y := 2304 * log (N:ℝ) ^ 2 with hydef
  have hy0 : 0 < y := by positivity
  have hsy : √y = 48 * log N := by
    rw [show y = (48 * log N)^2 by rw [hydef]; ring, sqrt_sq (by positivity)]
  have hp : ∀ p ∈ Nat.primesLE ⌊y⌋₊, p.Prime ∧ (p:ℝ) ≤ y := fun p hp =>
    ⟨Nat.prime_of_mem_primesLE hp, (Nat.le_floor_iff hy0.le).mp (Nat.mem_primesLE.mp hp).1⟩
  have h1 : 2 * log N ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, log p / √p := by
    calc 2 * log N = y / 24 / √y := by
          rw [hsy, hydef]; field_simp; norm_num
      _ ≤ theta y / √y := div_le_div_of_nonneg_right t1 (sqrt_nonneg _)
      _ ≤ _ := by
          rw [theta, sum_div]
          refine sum_le_sum fun p h => ?_
          exact div_le_div_of_nonneg_left (log_natCast_nonneg p)
            (sqrt_pos.mpr (by exact_mod_cast (hp p h).1.pos)) (sqrt_le_sqrt (hp p h).2)
  have h2 := Gallagher.gallagher A hne 1 N (fun a ha => by
      have := mem_Icc.mp (hA ha); omega) (Nat.primesLE ⌊y⌋₊) (fun p h => (hp p h).1)
    (fun p => √p) (fun p h => one_le_sqrt.mpr (by exact_mod_cast (hp p h).1.one_lt.le))
    (fun p h => hcl p (hp p h).1 (hp p h).2) (by linarith)
  refine h2.trans ?_
  change (theta y - log N) / _ ≤ _
  rw [div_le_iff₀ (by linarith)]
  have h3 : theta y ≤ 11520 * log N * log N := by rw [hydef] at t2 ⊢; linarith
  have h4 := mul_le_mul_of_nonneg_left (show log N ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, log p / √p - log N
    by linarith) (show 0 ≤ 11520 * log N by positivity)
  linarith

/-- x.nt.sieves.few-classes.solution, the answer to the second question: what one prime gives. -/
theorem onePrime (N p : ℕ) (hp : p.Prime) (A : Finset ℤ) (hA : A ⊆ Icc 1 (N:ℤ))
    (hcl : ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ √p) :
    (A.card : ℝ) ≤ √p * (N / p + 1) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h1 : ∀ c ∈ A.image (fun a : ℤ => (a : ZMod p)),
      ((A.filter fun a : ℤ => (a : ZMod p) = c).card : ℝ) ≤ N / p + 1 := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := mem_image.mp hc
    have hs : (A.filter fun a : ℤ => (a : ZMod p) = (v : ZMod p)) ⊆
        (Ioc 0 (N:ℤ)).filter (· ≡ v [ZMOD p]) := by
      intro a ha
      obtain ⟨h1, h2⟩ := mem_filter.mp ha
      have := mem_Icc.mp (hA h1)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, this.2⟩, (ZMod.intCast_eq_intCast_iff _ _ _).mp h2⟩
    have h := card_le_card hs
    have h' := Int.Ioc_filter_modEq_card 0 (N:ℤ) (r := (p:ℤ)) (by exact_mod_cast hp.pos) v
    have h3 : (((Ioc 0 (N:ℤ)).filter (· ≡ v [ZMOD p])).card : ℚ) ≤ N / p + 1 := by
      have : (((Ioc 0 (N:ℤ)).filter (· ≡ v [ZMOD p])).card : ℚ) =
        ((((Ioc 0 (N:ℤ)).filter (· ≡ v [ZMOD p])).card : ℤ) : ℚ) := by push_cast; rfl
      rw [this, h']
      push_cast
      have a1 := Int.floor_le (((N:ℚ) - v) / p)
      have a2 := Int.lt_floor_add_one (((0:ℚ) - v) / p)
      have a3 : ((N:ℚ) - v) / p = N / p + (0 - v) / p := by ring
      have a4 : (0:ℚ) ≤ N / p := by positivity
      exact max_le (by linarith) (by linarith)
    have h4 : (((Ioc 0 (N:ℤ)).filter (· ≡ v [ZMOD p])).card : ℝ) ≤ N / p + 1 := by
      have := (Rat.cast_le (K := ℝ)).mpr h3
      push_cast at this
      exact this
    exact le_trans (by exact_mod_cast h) h4
  have h2 : (A.card : ℝ) = ∑ c ∈ A.image (fun a : ℤ => (a : ZMod p)),
      ((A.filter fun a : ℤ => (a : ZMod p) = c).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise fun a ha => mem_image_of_mem _ ha
  rw [h2]
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcl (by positivity)

/-- One prime cannot give more: a set in at most `√p` classes with `⌊√p⌋ * ⌊N / p⌋` elements. -/
theorem onePrimeSharp (N p : ℕ) (hp : p.Prime) : ∃ A : Finset ℤ, A ⊆ Icc 1 (N:ℤ) ∧
    ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ √p ∧ A.card = ⌊√p⌋₊ * (N / p) := by
  set k := ⌊√(p:ℝ)⌋₊ with hk
  have hkp : k ≤ p := by
    refine Nat.floor_le_of_le (sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩)
    exact le_self_pow₀ (by exact_mod_cast hp.one_lt.le) two_ne_zero
  let f : ℕ × ℕ → ℤ := fun x => 1 + x.1 + p * x.2
  refine ⟨(range k ×ˢ range (N / p)).image f, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨i, j⟩, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    have h1 := mem_range.mp h1
    have h2 := mem_range.mp h2
    simp only at h1 h2
    have : p * (j + 1) ≤ N := (Nat.mul_le_mul_left p h2).trans (Nat.mul_div_le N p)
    have h3 : 1 + i + p * j ≤ N := by rw [Nat.mul_add] at this; omega
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · have : (0:ℤ) ≤ (p:ℤ) * j := by positivity
      simp only [f]; omega
    · simp only [f]; exact_mod_cast h3
  · have : ((range k ×ˢ range (N / p)).image f).image (fun a : ℤ => (a : ZMod p)) ⊆
        (range k).image fun i : ℕ => ((1 + i : ℕ) : ZMod p) := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      obtain ⟨⟨i, j⟩, hx, rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨i, (mem_product.mp hx).1, by simp [f]⟩
    have h := (card_le_card this).trans card_image_le
    rw [card_range] at h
    exact le_trans (by exact_mod_cast h) (Nat.floor_le (sqrt_nonneg _))
  · rw [card_image_of_injOn, card_product, card_range, card_range]
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' h
    have h1 := (mem_range.mp (mem_product.mp hx).1).trans_le hkp
    have h1' := (mem_range.mp (mem_product.mp hx').1).trans_le hkp
    simp only at h1 h1'
    have h2 : i + p * j = i' + p * j' := by
      simp only [f] at h
      have : (i:ℤ) + p * j = i' + p * j' := by linarith
      exact_mod_cast this
    have e1 := congrArg (· % p) h2
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at e1
    subst e1
    have := Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel h2)
    rw [this]

/-- x.nt.sieves.few-classes.solution: the bound, and what a single prime gives. -/
theorem solution :
    (∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℤ, A ⊆ Icc 1 (N:ℤ) →
      (∀ p : ℕ, p.Prime → (p:ℝ) ≤ 2304 * log N ^ 2 →
        ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ √p) → (A.card : ℝ) ≤ C * log N) ∧
    ∀ N p : ℕ, p.Prime →
      (∀ A : Finset ℤ, A ⊆ Icc 1 (N:ℤ) →
        ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ √p → (A.card : ℝ) ≤ √p * (N / p + 1)) ∧
      ∃ A : Finset ℤ, A ⊆ Icc 1 (N:ℤ) ∧
        ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ √p ∧ A.card = ⌊√p⌋₊ * (N / p) :=
  ⟨bound, fun N p hp => ⟨onePrime N p hp, onePrimeSharp N p hp⟩⟩

end Arche.Lessons.SieveMethods.FewClasses
