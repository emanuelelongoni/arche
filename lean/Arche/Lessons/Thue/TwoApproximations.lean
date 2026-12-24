import Arche.Lessons.Thue.Shared
import Arche.Lessons.Thue.Nonvanishing
import Arche.Lessons.Thue.Auxiliary

/-! Two very good approximations to an algebraic number cannot be far apart. -/

namespace Arche.Lessons.Thue.TwoApproximations

open Polynomial Finset

/-- The integer `q ≥ 1` is good if some fraction `p / q` is nearer to `α` than `1 / q ^ κ`. -/
def Good (α κ : ℝ) (q : ℕ) : Prop := 1 ≤ q ∧ ∃ p : ℤ, |α - p / q| < 1 / (q : ℝ) ^ κ

/-! ### The value at rational points -/

/-- The value of an integral pair does not change if the coefficients are read as rational. -/
theorem value_map (A B : ℤ[X]) (j : ℕ) {S : Type*} [CommRing S] [Algebra ℚ S] (x y : S) :
    value (A.map (algebraMap ℤ ℚ)) (B.map (algebraMap ℤ ℚ)) j x y = value A B j x y := by
  simp only [value, hasseDeriv_map, aeval_map_algebraMap]

/-- A rational value, read as a real number. -/
theorem value_cast (A B : ℤ[X]) (j : ℕ) (x y : ℚ) :
    ((value A B j x y : ℚ) : ℝ) = value A B j (x : ℝ) (y : ℝ) := by
  have (G : ℤ[X]) : aeval (x : ℝ) G = ((aeval x G : ℚ) : ℝ) :=
    aeval_algebraMap_apply (A := ℚ) ℝ x G
  simp [value, this]

/-- `q ^ m G(p / q)` is an integer if the degree of `G` is at most `m`. -/
theorem denominator (G : ℤ[X]) {m : ℕ} (hG : G.natDegree ≤ m) (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ z : ℤ, (q : ℝ) ^ m * aeval ((p : ℝ) / q) G = z := by
  refine ⟨∑ i ∈ range (m + 1), G.coeff i * p ^ i * q ^ (m - i), ?_⟩
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hG), mul_sum]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [zsmul_eq_mul, div_pow, ← pow_sub_mul_pow (q : ℝ) hi']
  field_simp

/-- Step 2. The value is a fraction with the denominator `q₁ ^ m q₂` and is not zero. -/
theorem lower_bound {A B : ℤ[X]} {m j : ℕ} (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m)
    (p₁ p₂ : ℤ) {q₁ q₂ : ℕ} (h₁ : 1 ≤ q₁) (h₂ : 1 ≤ q₂)
    (hne : value A B j ((p₁ : ℝ) / q₁) ((p₂ : ℝ) / q₂) ≠ 0) :
    1 ≤ (q₁ : ℝ) ^ m * q₂ * |value A B j ((p₁ : ℝ) / q₁) ((p₂ : ℝ) / q₂)| := by
  have hd (G : ℤ[X]) (hG : G.natDegree ≤ m) : (hasseDeriv j G).natDegree ≤ m :=
    (natDegree_hasseDeriv_le G j).trans ((Nat.sub_le _ _).trans hG)
  obtain ⟨a, ha⟩ := denominator _ (hd A hA) p₁ h₁
  obtain ⟨b, hb⟩ := denominator _ (hd B hB) p₁ h₁
  have h1 : (0 : ℝ) < q₁ := by positivity
  have h2 : (0 : ℝ) < q₂ := by positivity
  have hz : (q₁ : ℝ) ^ m * q₂ * value A B j ((p₁ : ℝ) / q₁) ((p₂ : ℝ) / q₂) =
      ((q₂ * a + p₂ * b : ℤ) : ℝ) := by
    push_cast
    rw [← ha, ← hb, value]
    field_simp
  have h0 : (q₂ * a + p₂ * b : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hz
    exact mul_ne_zero (by positivity) hne hz
  rw [← abs_of_pos (show (0 : ℝ) < (q₁ : ℝ) ^ m * q₂ by positivity), ← abs_mul, hz]
  exact_mod_cast Int.one_le_abs h0

/-! ### The upper bound -/

/-- A derivative of a polynomial with coefficients at most `D`, at a point with `|x| ≤ T`. -/
theorem abs_hasseDeriv_le {G : ℤ[X]} {m : ℕ} {D T x : ℝ} (hG : G.natDegree ≤ m)
    (hD : ∀ n, |(G.coeff n : ℝ)| ≤ D) (hT : 1 ≤ T) (hx : |x| ≤ T) (l : ℕ) :
    |aeval x (hasseDeriv l G)| ≤ (m + 1) * (2 ^ m * D * T ^ m) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le
    ((natDegree_hasseDeriv_le G l).trans ((Nat.sub_le _ _).trans hG)))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ m * D * T ^ m) ?_).trans_eq
    (by simp))
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [zsmul_eq_mul, abs_mul, abs_pow, hasseDeriv_coeff]
  have hp : |x| ^ i ≤ T ^ m := (pow_le_pow_left₀ (abs_nonneg _) hx i).trans
    (pow_le_pow_right₀ hT hi')
  have hc : |(((i + l).choose l * G.coeff (i + l) : ℤ) : ℝ)| ≤ 2 ^ m * D := by
    by_cases hil : i + l ≤ m
    · push_cast
      rw [abs_mul, Nat.abs_cast]
      have h1 : (((i + l).choose l : ℕ) : ℝ) ≤ 2 ^ m := by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hil)
      exact mul_le_mul h1 (hD _) (abs_nonneg _) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [mul_zero, Int.cast_zero, abs_zero]
      positivity
  exact mul_le_mul hc hp (by positivity) (by positivity)

/-- The expansion of `P_j(X, α)` at `α`, and the bound that follows from it. -/
theorem abs_value_le {A B : ℤ[X]} {m k j : ℕ} {α D : ℝ} (hA : A.natDegree ≤ m)
    (hB : B.natDegree ≤ m) (hDA : ∀ n, |(A.coeff n : ℝ)| ≤ D) (hDB : ∀ n, |(B.coeff n : ℝ)| ≤ D)
    (hz : ∀ j < k, value A B j α α = 0) {x : ℝ} (hx : |x - α| ≤ 1) :
    |value A B j x α| ≤
      (m + 1) * (2 ^ m * ((m + 1) * (2 ^ m * D * (|α| + 1) ^ m) * (|α| + 1))) *
        |x - α| ^ (k - j) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hDA 0)
  have hT : 1 ≤ |α| + 1 := by linarith [abs_nonneg α]
  set K := (m + 1) * (2 ^ m * D * (|α| + 1) ^ m) * (|α| + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  -- all values at `(α, α)` are at most `K`
  have hval (l : ℕ) : |value A B l α α| ≤ K := by
    have a1 := abs_hasseDeriv_le hA hDA hT (by linarith : |α| ≤ |α| + 1) l
    have b1 := abs_hasseDeriv_le hB hDB hT (by linarith : |α| ≤ |α| + 1) l
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left b1 (abs_nonneg α)]
  -- the polynomial `P_l(X, α)`
  let L : ℕ → ℝ[X] := fun l => (hasseDeriv l A).map (algebraMap ℤ ℝ) +
    C α * (hasseDeriv l B).map (algebraMap ℤ ℝ)
  have hL (l : ℕ) (y : ℝ) : (L l).eval y = value A B l y α := by
    simp only [L, eval_add, eval_mul, eval_C, eval_map, ← aeval_def, value]
  have hLL (i l : ℕ) : hasseDeriv i (L l) = (i + l).choose i • L (i + l) := by
    have hc (G : ℤ[X]) : hasseDeriv i (hasseDeriv l G) = (i + l).choose i • hasseDeriv (i + l) G :=
      LinearMap.congr_fun (hasseDeriv_comp i l) G
    simp only [L, map_add, ← smul_eq_C_mul, map_smul, hasseDeriv_map, hc,
      nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast]
    simp only [smul_eq_C_mul]
    ring
  have hdeg : (taylor α (L j)).natDegree ≤ m := by
    rw [natDegree_taylor]
    have (G : ℤ[X]) (hG : G.natDegree ≤ m) :
        ((hasseDeriv j G).map (algebraMap ℤ ℝ)).natDegree ≤ m :=
      natDegree_map_le.trans ((natDegree_hasseDeriv_le G j).trans ((Nat.sub_le _ _).trans hG))
    exact natDegree_add_le_of_degree_le (this A hA) ((natDegree_C_mul_le _ _).trans (this B hB))
  have hexp : value A B j x α =
      ∑ i ∈ range (m + 1), ((i + j).choose i * value A B (i + j) α α) * (x - α) ^ i := by
    rw [← hL, ← taylor_eval_sub α (f := L j), eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine sum_congr rfl fun i _ => ?_
    rw [taylor_coeff, hLL, nsmul_eq_mul, eval_mul, eval_natCast, hL]
  rw [hexp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _
    (2 ^ m * K * |x - α| ^ (k - j)) ?_).trans_eq (by simp; ring))
  intro i _
  rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  by_cases hik : i + j < k
  · rw [hz _ hik]
    simp only [abs_zero, mul_zero, zero_mul]
    positivity
  have hpow : |x - α| ^ i ≤ |x - α| ^ (k - j) :=
    pow_le_pow_of_le_one (abs_nonneg _) hx (by omega)
  refine mul_le_mul ?_ hpow (by positivity) (by positivity)
  by_cases him : i + j ≤ m
  · have h1 : (((i + j).choose i : ℕ) : ℝ) ≤ 2 ^ m := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos him)
    exact mul_le_mul h1 (hval _) (abs_nonneg _) (by positivity)
  · have h0 (G : ℤ[X]) (hG : G.natDegree ≤ m) : hasseDeriv (i + j) G = 0 :=
      hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)
    simp only [value, h0 A hA, h0 B hB, map_zero, mul_zero, add_zero, abs_zero]
    positivity

/-- Step 3. The upper bound, with an explicit constant `C₁ = 16 ^ d C (|α| + 1) ^ (2 d)`. -/
theorem upper_bound {A B : ℤ[X]} {m k j d : ℕ} {α C' : ℝ} (hC : 1 ≤ C') (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hm : m ≤ d * k) (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m)
    (hDA : ∀ n, |(A.coeff n : ℝ)| ≤ C' ^ k) (hDB : ∀ n, |(B.coeff n : ℝ)| ≤ C' ^ k)
    (hz : ∀ j < k, value A B j α α = 0) {x y : ℝ} (hx : |x - α| ≤ 1) :
    |value A B j x y| ≤ (16 ^ d * C' * (|α| + 1) ^ (2 * d)) ^ k *
      (|x - α| ^ (k - j) + |y - α|) := by
  have hT : 1 ≤ |α| + 1 := by linarith [abs_nonneg α]
  set T := |α| + 1 with hTdef
  have hxT : |x| ≤ T := by
    have := abs_add_le (x - α) α
    rw [sub_add_cancel] at this
    linarith
  have h1 := abs_value_le (j := j) hA hB hDA hDB hz hx
  have h2 := abs_hasseDeriv_le hB hDB hT hxT j
  have hsplit : value A B j x y = value A B j x α + (y - α) * aeval x (hasseDeriv j B) := by
    simp only [value]; ring
  set M : ℝ := (m + 1) * (2 ^ m * C' ^ k * T ^ m) with hM
  have hM0 : 0 ≤ M := by positivity
  have hm1 : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hdk : 1 ≤ d * k := Nat.mul_pos hd hk
  have hE : (m + 1) * (2 ^ m * (M * T)) ≤ (16 ^ d * C' * T ^ (2 * d)) ^ k := by
    calc (m + 1) * (2 ^ m * (M * T))
        = ((m : ℝ) + 1) * (m + 1) * (2 ^ m * 2 ^ m) * C' ^ k * T ^ (m + 1) := by
          rw [hM]; ring
      _ ≤ 2 ^ m * 2 ^ m * (2 ^ m * 2 ^ m) * C' ^ k * T ^ (m + 1) := by gcongr
      _ = 16 ^ m * C' ^ k * T ^ (m + 1) := by
          rw [show (16 : ℝ) = 2 * 2 * (2 * 2) by norm_num, mul_pow, mul_pow]
      _ ≤ 16 ^ (d * k) * C' ^ k * T ^ (2 * d * k) := by
          have h16 : (16 : ℝ) ^ m ≤ 16 ^ (d * k) := pow_le_pow_right₀ (by norm_num) hm
          have hTT : T ^ (m + 1) ≤ T ^ (2 * d * k) := pow_le_pow_right₀ hT (by nlinarith)
          gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hME : M ≤ (m + 1) * (2 ^ m * (M * T)) := by
    have a1 : (1 : ℝ) ≤ m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have a2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    calc M = 1 * (1 * (M * 1)) := by ring
      _ ≤ _ := by gcongr
  rw [hsplit, mul_add]
  refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_right hE (by positivity)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h2.trans (hME.trans hE)) (abs_nonneg _)

/-! ### The comparison -/

/-- The two exponents of Step 4. Here `s = δ d`. -/
theorem exponents {d k m j q₁ q₂ : ℕ} {κ ε s : ℝ} (hε : 0 < ε) (hκ : κ = d / 2 + 1 + ε)
    (hs0 : 0 < s) (hs : s * (1 + 2 * κ) = ε) (hq : 2 ≤ q₁) (hjk : j ≤ k)
    (hm : (m : ℝ) ≤ (d + s) * k / 2) (hj : (j : ℝ) ≤ s * k + d + 1)
    (hl : q₁ ^ k ≤ q₂) (hu : q₂ < q₁ ^ (k + 1)) :
    (q₁ : ℝ) ^ m * q₂ * (((q₁ : ℝ) ^ (-κ)) ^ (k - j) + (q₂ : ℝ) ^ (-κ)) ≤
      2 * (q₁ : ℝ) ^ (-(ε * k / 2) + (1 + κ * (d + 1))) := by
  have h1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast (by omega : 1 ≤ q₁)
  have h0 : (0 : ℝ) < q₁ := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hκ1 : 1 < κ := by rw [hκ]; linarith
  have hl' : (q₁ : ℝ) ^ (k : ℝ) ≤ q₂ := by rw [Real.rpow_natCast]; exact_mod_cast hl
  have hu' : (q₂ : ℝ) ≤ (q₁ : ℝ) ^ ((k : ℝ) + 1) := by
    have : (q₂ : ℝ) ≤ (q₁ : ℝ) ^ (k + 1) := by exact_mod_cast hu.le
    rwa [← Real.rpow_natCast, Nat.cast_succ] at this
  have hq2 : (0 : ℝ) < q₂ := (Real.rpow_pos_of_pos h0 _).trans_le hl'
  have hsk : s * k * κ = (ε * k - s * k) / 2 := by rw [← hs]; ring
  have hκk : κ * k = d * k / 2 + k + ε * k := by rw [hκ]; ring
  have hse : s * k ≤ ε * k := by
    have : s ≤ ε := by rw [← hs]; nlinarith
    gcongr
  have hjκ : (j : ℝ) * κ ≤ (s * k + d + 1) * κ := by gcongr
  rw [mul_add, two_mul]
  refine add_le_add ?_ ?_
  · rw [← Real.rpow_natCast (_ ^ (-κ)), ← Real.rpow_mul h0.le, Nat.cast_sub hjk]
    calc (q₁ : ℝ) ^ m * q₂ * (q₁ : ℝ) ^ (-κ * ((k : ℝ) - j))
        ≤ (q₁ : ℝ) ^ (m : ℝ) * (q₁ : ℝ) ^ ((k : ℝ) + 1) * (q₁ : ℝ) ^ (-κ * ((k : ℝ) - j)) := by
          rw [Real.rpow_natCast]; gcongr
      _ = (q₁ : ℝ) ^ ((m : ℝ) + (k + 1) + -κ * ((k : ℝ) - j)) := by
          rw [Real.rpow_add h0 ((m : ℝ) + (k + 1)), Real.rpow_add h0 (m : ℝ)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith)
  · calc (q₁ : ℝ) ^ m * q₂ * (q₂ : ℝ) ^ (-κ)
        = (q₁ : ℝ) ^ (m : ℝ) * (q₂ : ℝ) ^ (1 - κ) := by
          rw [Real.rpow_natCast, mul_assoc, sub_eq_add_neg, Real.rpow_add hq2, Real.rpow_one]
      _ ≤ (q₁ : ℝ) ^ (m : ℝ) * ((q₁ : ℝ) ^ (k : ℝ)) ^ (1 - κ) := by
          have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h0 k) hl'
            (by linarith : 1 - κ ≤ 0)
          gcongr
      _ = (q₁ : ℝ) ^ ((m : ℝ) + k * (1 - κ)) := by
          rw [← Real.rpow_mul h0.le, Real.rpow_add h0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith)

/-- The end of Step 4: the order `k` is bounded. -/
theorem order_le {k q₁ : ℕ} {ε c₀ C₁ : ℝ} (hε : 0 < ε) (hq : 2 ≤ q₁) (hC0 : 0 ≤ C₁)
    (hC : C₁ ≤ (q₁ : ℝ) ^ (ε / 4))
    (h : 1 ≤ C₁ ^ k * (2 * (q₁ : ℝ) ^ (-(ε * k / 2) + c₀))) : (k : ℝ) ≤ 4 / ε * (c₀ + 1) := by
  have h2 : (2 : ℝ) ≤ q₁ := by exact_mod_cast hq
  have h0 : (0 : ℝ) < q₁ := by linarith
  have h3 : 1 ≤ (q₁ : ℝ) ^ (c₀ + 1 - ε * k / 4) := by
    calc (1 : ℝ) ≤ C₁ ^ k * (2 * (q₁ : ℝ) ^ (-(ε * k / 2) + c₀)) := h
      _ ≤ ((q₁ : ℝ) ^ (ε / 4)) ^ k * ((q₁ : ℝ) ^ (1 : ℝ) * (q₁ : ℝ) ^ (-(ε * k / 2) + c₀)) := by
          rw [Real.rpow_one]; gcongr
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]
          congr 1; ring
  have h4 : 0 ≤ c₀ + 1 - ε * k / 4 := by
    by_contra! hneg
    exact absurd h3 (not_le.2 (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hneg))
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

/-- The four steps of the proof, for any proof of the statement of nt.thue.auxiliary. -/
theorem of_auxiliary (haux : AuxiliaryStatement) {α : ℝ} {f : ℤ[X]} (h : IntegralPoint α f)
    {κ : ℝ} (hκ : (f.natDegree : ℝ) / 2 + 1 < κ) :
    ∃ (Q : ℕ) (R : ℕ → ℝ), ∀ q₁ q₂ : ℕ, Good α κ q₁ → Good α κ q₂ → Q ≤ q₁ → (q₂ : ℝ) < R q₁ := by
  -- Step 1: the choice of the numbers
  set d := f.natDegree with hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast h.two_le
  obtain ⟨ε, hε, hκε⟩ : ∃ ε : ℝ, 0 < ε ∧ κ = d / 2 + 1 + ε := ⟨κ - (d / 2 + 1), by linarith, by ring⟩
  have hκ0 : 0 < 1 + 2 * κ := by linarith
  set δ : ℝ := ε / (d * (1 + 2 * κ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hs : δ * d * (1 + 2 * κ) = ε := by rw [hδ]; field_simp
  have hs2 : δ * d < 1 / 2 := by
    by_contra! hcon
    nlinarith
  have hδ1 : δ < 1 := by nlinarith
  obtain ⟨C, hC, hP⟩ := haux α f h δ hδ0 hδ1
  set C₁ : ℝ := 16 ^ d * C * (|α| + 1) ^ (2 * d) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set c₀ : ℝ := 1 + κ * (d + 1) with hc₀
  set k₀ : ℝ := max (2 * d + 2) (4 / ε * (c₀ + 1)) with hk₀
  -- the number `Q` with `Q ^ (ε / 4) ≥ C₁`
  refine ⟨max 2 ⌈C₁ ^ (4 / ε)⌉₊, fun q => (q : ℝ) ^ (k₀ + 1), ?_⟩
  rintro q₁ q₂ ⟨hq₁, p₁, hp₁⟩ ⟨hq₂, p₂, hp₂⟩ hQ
  have hq2 : 2 ≤ q₁ := (le_max_left _ _).trans hQ
  have hq2' : (2 : ℝ) ≤ q₁ := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q₁ := by linarith
  have hQC : C₁ ≤ (q₁ : ℝ) ^ (ε / 4) := by
    have h1 : C₁ ^ (4 / ε) ≤ q₁ := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right _ _).trans hQ)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ ε / 4)
    rwa [← Real.rpow_mul hC₁0, show 4 / ε * (ε / 4) = 1 by field_simp, Real.rpow_one] at h2
  have hk₀1 : 0 < k₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- the case `q₂ < q₁`
  rcases lt_or_ge q₂ q₁ with hlt | hge
  · calc (q₂ : ℝ) < q₁ := by exact_mod_cast hlt
      _ = (q₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- the integer `k` with `q₁ ^ k ≤ q₂ < q₁ ^ (k + 1)`
  obtain ⟨k, hk1, hkl, hku⟩ : ∃ k, 1 ≤ k ∧ q₁ ^ k ≤ q₂ ∧ q₂ < q₁ ^ (k + 1) :=
    ⟨Nat.log q₁ q₂, Nat.log_pos hq2 hge, Nat.pow_log_le_self _ (by omega),
      Nat.lt_pow_succ_log_self hq2 _⟩
  suffices hkk : (k : ℝ) ≤ k₀ by
    calc (q₂ : ℝ) < (q₁ : ℝ) ^ (k + 1) := by exact_mod_cast hku
      _ = (q₁ : ℝ) ^ ((k : ℝ) + 1) := by rw [← Real.rpow_natCast, Nat.cast_succ]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rcases le_or_gt k (2 * d + 2) with hsmall | hlarge
  · exact le_trans (by exact_mod_cast hsmall) (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨A, B, hne, hDA, hDB, hA, hB, hz⟩ := hP k hk1
  set m := degreeBound δ d k with hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmr : (m : ℝ) ≤ (1 + δ) * d * k / 2 := Nat.floor_le (by positivity)
  have hdk : 0 < (d : ℝ) * k := by positivity
  have hmdk : m ≤ d * k := by
    have : (m : ℝ) ≤ ((d * k : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  -- the derivative that does not vanish
  obtain ⟨j, hj, hjne⟩ := Nonvanishing.nonvanishing h hδ0 hδ1 hk1
    (A := A.map (algebraMap ℤ ℚ)) (B := B.map (algebraMap ℤ ℚ))
    (by
      have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
      rcases hne with h' | h'
      · exact Or.inl ((Polynomial.map_ne_zero_iff hinj).2 h')
      · exact Or.inr ((Polynomial.map_ne_zero_iff hinj).2 h'))
    (le_trans (by exact_mod_cast natDegree_map_le.trans hA) hmr)
    (le_trans (by exact_mod_cast natDegree_map_le.trans hB) hmr)
    (fun j hj => by rw [value_map]; exact hz j hj) ((p₁ : ℚ) / q₁) ((p₂ : ℚ) / q₂)
  have hjne' : value A B j ((p₁ : ℝ) / q₁) ((p₂ : ℝ) / q₂) ≠ 0 := by
    rw [value_map] at hjne
    have := value_cast A B j ((p₁ : ℚ) / q₁) ((p₂ : ℚ) / q₂)
    push_cast at this
    rw [← this]
    exact_mod_cast hjne
  have hjk : j ≤ k := by
    have h1 : ((2 * d + 2 : ℕ) : ℝ) < k := by exact_mod_cast hlarge
    push_cast at h1
    have h2 : (j : ℝ) ≤ k := by nlinarith
    exact_mod_cast h2
  -- Step 2 and Step 3
  have hlow := lower_bound hA hB p₁ p₂ hq₁ hq₂ hjne'
  have hκpos : 0 < κ := by linarith
  have hx : |(p₁ : ℝ) / q₁ - α| ≤ (q₁ : ℝ) ^ (-κ) := by
    rw [abs_sub_comm, Real.rpow_neg hq0.le, ← one_div]; exact hp₁.le
  have hy : |(p₂ : ℝ) / q₂ - α| ≤ (q₂ : ℝ) ^ (-κ) := by
    rw [abs_sub_comm, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]; exact hp₂.le
  have hx1 : |(p₁ : ℝ) / q₁ - α| ≤ 1 :=
    hx.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hup := upper_bound (j := j) (y := (p₂ : ℝ) / q₂) hC (by have := h.two_le; omega) hk1 hmdk
    hA hB hDA hDB hz hx1
  -- Step 4
  have hmr' : (m : ℝ) ≤ (d + δ * d) * k / 2 := by linarith
  have hexp := exponents (s := δ * d) hε hκε (by positivity) hs hq2 hjk hmr' hj hkl hku
  apply order_le hε hq2 hC₁0 hQC
  calc (1 : ℝ) ≤ _ := hlow
    _ ≤ (q₁ : ℝ) ^ m * q₂ * (C₁ ^ k * (((q₁ : ℝ) ^ (-κ)) ^ (k - j) + (q₂ : ℝ) ^ (-κ))) := by
        refine mul_le_mul_of_nonneg_left (hup.trans ?_) (by positivity)
        gcongr
    _ = C₁ ^ k * ((q₁ : ℝ) ^ m * q₂ * (((q₁ : ℝ) ^ (-κ)) ^ (k - j) + (q₂ : ℝ) ^ (-κ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- nt.thue.two-approximations.proof. For `κ > d / 2 + 1` there are a number `Q` and a function `R`
such that `q₂ < R q₁` for all good `q₁, q₂` with `q₁ ≥ Q`. -/
theorem two_approximations {α : ℝ} {f : ℤ[X]} (h : IntegralPoint α f)
    {κ : ℝ} (hκ : (f.natDegree : ℝ) / 2 + 1 < κ) :
    ∃ (Q : ℕ) (R : ℕ → ℝ), ∀ q₁ q₂ : ℕ, Good α κ q₁ → Good α κ q₂ → Q ≤ q₁ → (q₂ : ℝ) < R q₁ :=
  of_auxiliary Auxiliary.auxiliary h hκ

end Arche.Lessons.Thue.TwoApproximations
