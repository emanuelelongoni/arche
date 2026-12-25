import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace Arche.Developments.RowAndColumn.Claim5

open Module ComplexConjugate Filter Topology ZMod
open Complex (I exp)
open scoped Real

/-!
Certificate for the claim `m5` of `dev.lin.spectral.normal.row-and-column`, stated in the problem
"Numbers in a ring".

The persons are numbered by `ZMod n`, the remainders on division by `n`, and `j.val` is the number
of `j` among `0, 1, ..., n - 1`. So `j + 1` is the next person, and the next one after `n - 1` is
`0`. `EuclideanSpace ℂ (ZMod n)` is `ℂⁿ` with its usual inner product.
-/

variable {n : ℕ} [NeZero n]

/-- The space `ℂⁿ`: one complex number for each person. -/
abbrev Ring (n : ℕ) : Type := EuclideanSpace ℂ (ZMod n)

variable (n) in
/-- Each person gets the number of the next one. -/
noncomputable def S : End ℂ (Ring n) where
  toFun x := WithLp.toLp 2 fun j => x (j + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (n) in
/-- The change of one minute, `(S + S*) / 2`. -/
noncomputable def M : End ℂ (Ring n) := (1 / 2 : ℂ) • (S n + (S n).adjoint)

variable (n) in
/-- The number `ω = e^(2πi/n)`. -/
noncomputable def ω : ℂ := exp (2 * π * I / n)

variable (n) in
/-- The list `v_k` with the entry `ω^(jk)` at the place `j`. -/
noncomputable def v (k : ℕ) : Ring n := WithLp.toLp 2 fun j => ω n ^ (j.val * k)

/-- The persons whose number is even or odd as the number of `j` is. -/
def sameParity (j : ZMod n) : Finset (ZMod n) := Finset.univ.filter fun i => i.val % 2 = j.val % 2

/-- The persons whose number has the other parity than the number of `j`. -/
def otherParity (j : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter fun i => i.val % 2 ≠ j.val % 2

/-- The average of the entries of `x` at the places in `F`. -/
noncomputable def average (x : Ring n) (F : Finset (ZMod n)) : ℂ := (∑ i ∈ F, x i) / F.card

omit [NeZero n] in
theorem S_apply (x : Ring n) (j : ZMod n) : S n x j = x (j + 1) := rfl

/-- The adjoint gives to each person the number of the one before. -/
theorem adjoint_apply (x : Ring n) (j : ZMod n) : (S n).adjoint x j = x (j - 1) := by
  let P : End ℂ (Ring n) :=
    { toFun := fun x => WithLp.toLp 2 fun j => x (j - 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : P = (S n).adjoint := by
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    simp only [PiLp.inner_apply]
    refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun i => ?_
    change inner ℂ (x (i - 1)) (y i) = inner ℂ (x (i - 1)) (y (i - 1 + 1))
    rw [sub_add_cancel]
  rw [← h]
  rfl

theorem M_apply (x : Ring n) (j : ZMod n) : M n x j = (x (j - 1) + x (j + 1)) / 2 := by
  have : M n x j = (1 / 2 : ℂ) * (S n x j + (S n).adjoint x j) := rfl
  rw [this, S_apply, adjoint_apply]
  ring

/-- The list `v_k`, with `k` taken modulo `n` and written with the standard character. -/
noncomputable def wave (k : ZMod n) : Ring n := WithLp.toLp 2 fun j => stdAddChar (j * k)

theorem wave_apply (k j : ZMod n) : wave k j = stdAddChar (j * k) := rfl

theorem char_natCast (m : ℕ) : (stdAddChar (m : ZMod n) : ℂ) = ω n ^ m := by
  have := stdAddChar_coe (N := n) (m : ℤ)
  rw [Int.cast_natCast] at this
  rw [this, ω, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem v_eq (k : ℕ) : v n k = wave (k : ZMod n) := by
  ext j
  rw [wave_apply]
  change ω n ^ (j.val * k) = _
  rw [← char_natCast, Nat.cast_mul, natCast_zmod_val]

theorem S_wave (k : ZMod n) : S n (wave k) = (stdAddChar k : ℂ) • wave k := by
  ext j
  rw [S_apply, wave_apply, PiLp.smul_apply, wave_apply, add_mul, one_mul, AddChar.map_add_eq_mul,
    smul_eq_mul, mul_comm]

/-- The cosine that belongs to `k`. -/
noncomputable def cosine (k : ZMod n) : ℝ := Real.cos (2 * π * k.val / n)

theorem char_add_char (k : ZMod n) :
    (stdAddChar (-k) + stdAddChar k : ℂ) / 2 = cosine k := by
  have h : (stdAddChar k : ℂ) = exp ((2 * π * k.val / n : ℂ) * I) := by
    rw [stdAddChar_apply, toCircle_apply]
    congr 1
    ring
  rw [AddChar.map_neg_eq_inv, h, ← Complex.exp_neg, cosine, Complex.ofReal_cos, Complex.cos,
    add_comm, ← neg_mul]
  push_cast
  rfl

theorem M_wave (k : ZMod n) : M n (wave k) = (cosine k : ℂ) • wave k := by
  ext j
  rw [M_apply, PiLp.smul_apply, ← char_add_char]
  simp only [wave_apply, smul_eq_mul]
  rw [sub_eq_add_neg, add_mul, add_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, one_mul,
    neg_one_mul]
  ring

theorem M_pow_wave (m : ℕ) (k : ZMod n) :
    (M n ^ m) (wave k) = ((cosine k : ℂ) ^ m) • wave k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change M n ((M n ^ m) (wave k)) = _
    rw [ih, _root_.map_smul, M_wave, smul_smul, pow_succ]

theorem inner_wave {k l : ZMod n} (h : k ≠ l) : inner ℂ (wave k) (wave l) = 0 := by
  classical
  have h1 := AddChar.sum_mulShift (l - k) (isPrimitive_stdAddChar n)
  rw [ite_eq_right (sub_ne_zero.2 h.symm), Nat.cast_zero] at h1
  rw [PiLp.inner_apply, ← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wave_apply, wave_apply, RCLike.inner_apply, ← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The coefficient of `v_k` in `x`. -/
noncomputable def coeff (x : Ring n) (k : ZMod n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, stdAddChar (-(i * k)) * x i

theorem expand (x : Ring n) : x = ∑ k, coeff x k • wave k := by
  ext j
  have h := congrFun (dft.symm_apply_apply (fun i => x i)) j
  rw [invDFT_apply] at h
  rw [← h, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiLp.smul_apply, wave_apply, smul_eq_mul, smul_eq_mul, coeff, dft_apply, mul_comm k j]
  simp only [smul_eq_mul]
  ring

theorem M_pow (m : ℕ) (x : Ring n) :
    (M n ^ m) x = ∑ k, coeff x k • ((cosine k : ℂ) ^ m) • wave k := by
  conv_lhs => rw [expand x]
  simp only [map_sum, _root_.map_smul, M_pow_wave]

/-- The cosine has the absolute value 1 only for `k = 0` and `k = n/2`. -/
theorem abs_cosine {k : ZMod n} (h0 : k ≠ 0) (h1 : 2 * k.val ≠ n) : |cosine k| < 1 := by
  refine lt_of_le_of_ne (Real.abs_cos_le_one _) fun h => ?_
  obtain ⟨m, hm⟩ := Real.abs_cos_eq_one_iff.1 h
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have h2 : (m : ℝ) * n = 2 * k.val := by
    field_simp at hm
    exact hm
  have h3 : m * n = 2 * k.val := by exact_mod_cast h2
  have hk : k.val < n := val_lt k
  have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => h0 ((val_eq_zero k).1 h)
  have hm0 : 0 < m := by
    by_contra hm
    nlinarith
  have hm2 : m < 2 := by
    by_contra hm
    nlinarith
  obtain rfl : m = 1 := by omega
  omega

theorem tendsto_cosine {k : ZMod n} (h0 : k ≠ 0) (h1 : 2 * k.val ≠ n) :
    Tendsto (fun m : ℕ => (cosine k : ℂ) ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    rw [Complex.norm_real]
    exact abs_cosine h0 h1)

omit [NeZero n] in
theorem cosine_zero : cosine (0 : ZMod n) = 1 := by simp [cosine]

theorem coeff_zero (x : Ring n) : coeff x 0 = average x Finset.univ := by
  simp [coeff, average, ZMod.card, div_eq_inv_mul]

/-- Odd `n`: all numbers tend to the average. -/
theorem tendsto_odd (hn : Odd n) (x : Ring n) :
    Tendsto (fun m : ℕ => (M n ^ m) x) atTop
      (𝓝 (WithLp.toLp 2 fun _ => average x Finset.univ)) := by
  classical
  have h : Tendsto (fun m : ℕ => (M n ^ m) x) atTop
      (𝓝 (∑ k, coeff x k • (if k = 0 then (1 : ℂ) else 0) • wave k)) := by
    simp only [M_pow]
    refine tendsto_finsetSum _ fun k _ => (Tendsto.smul_const ?_ _).const_smul _
    split_ifs with hk
    · refine tendsto_const_nhds.congr fun m => ?_
      simp [hk, cosine_zero]
    · exact tendsto_cosine hk fun h => by
        rcases hn with ⟨a, ha⟩
        omega
  convert h using 2
  ext j
  simp [wave_apply, coeff_zero]

theorem parity_succ (hn : Even n) (j : ZMod n) : (j + 1).val % 2 ≠ j.val % 2 := by
  have h2 : 2 ∣ n := hn.two_dvd
  have hn1 : 1 < n := lt_of_lt_of_le one_lt_two (Nat.le_of_dvd (NeZero.pos n) h2)
  have : Fact (1 < n) := ⟨hn1⟩
  rw [val_add, val_one, Nat.mod_mod_of_dvd _ h2]
  omega

/-- There are as many even places as odd ones. -/
theorem card_sameParity (hn : Even n) (j : ZMod n) : 2 * (sameParity j).card = n := by
  have h1 : (sameParity j).card = (otherParity j).card := by
    refine Finset.card_equiv (Equiv.addRight 1) fun i => ?_
    have := parity_succ hn i
    simp only [sameParity, otherParity, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_addRight]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
    (fun i => i.val % 2 = j.val % 2)
  change (sameParity j).card + (otherParity j).card = _ at h2
  rw [Finset.card_univ, ZMod.card] at h2
  omega

theorem char_half {k : ZMod n} (hk : 2 * k.val = n) (j : ZMod n) :
    (stdAddChar (j * k) : ℂ) = (-1) ^ j.val := by
  have h1 : (stdAddChar k : ℂ) = -1 := by
    rw [stdAddChar_apply, toCircle_apply, ← Complex.exp_pi_mul_I]
    congr 1
    have h2 : (n : ℂ) = 2 * k.val := by exact_mod_cast hk.symm
    have h3 : (n : ℂ) ≠ 0 := NeZero.ne _
    rw [div_eq_iff h3, h2]
    ring
  rw [← h1, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]

/-- Even `n`, after an even number of minutes. -/
theorem tendsto_even (hn : Even n) (x : Ring n) :
    Tendsto (fun m : ℕ => (M n ^ (2 * m)) x) atTop
      (𝓝 (WithLp.toLp 2 fun j => average x (sameParity j))) := by
  classical
  obtain ⟨h, hh⟩ := hn.two_dvd
  have hn0 : 0 < n := NeZero.pos n
  let c : ZMod n := (h : ZMod n)
  have hc : 2 * c.val = n := by
    change 2 * ((h : ZMod n)).val = n
    rw [val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hh.symm
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, val_zero] at hc
    omega
  have huniq : ∀ k : ZMod n, 2 * k.val = n → k = c := fun k hk =>
    val_injective n (by omega)
  have hlim : Tendsto (fun m : ℕ => (M n ^ (2 * m)) x) atTop
      (𝓝 (∑ k, coeff x k • (if k = 0 ∨ k = c then (1 : ℂ) else 0) • wave k)) := by
    simp only [M_pow]
    refine tendsto_finsetSum _ fun k _ => (Tendsto.smul_const ?_ _).const_smul _
    split_ifs with hk
    · rcases hk with rfl | rfl
      · simp [cosine_zero]
      · have : cosine c = -1 := by
          have h2 : (n : ℝ) = 2 * c.val := by exact_mod_cast hc.symm
          have h3 : (n : ℝ) ≠ 0 := NeZero.ne _
          rw [cosine, ← Real.cos_pi]
          congr 1
          rw [div_eq_iff h3, h2]
          ring
        simp [this, pow_mul]
    · push Not at hk
      exact (tendsto_cosine hk.1 fun h => hk.2 (huniq k h)).comp
        (tendsto_id.const_mul_atTop' two_pos)
  convert hlim using 2
  ext j
  have hs : (∑ k, coeff x k • (if k = 0 ∨ k = c then (1 : ℂ) else 0) • wave k) =
      coeff x 0 • wave 0 + coeff x c • wave c := by
    rw [← Finset.sum_subset (Finset.subset_univ {0, c}) fun k _ hk => by
      rw [ite_eq_right (by simpa using hk), zero_smul, smul_zero], Finset.sum_pair hc0.symm]
    simp
  rw [hs, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, wave_apply, wave_apply, mul_zero,
    AddChar.map_zero_eq_one, char_half hc, coeff, coeff, smul_eq_mul, smul_eq_mul]
  change average x (sameParity j) = _
  have hcard : (n : ℂ) = 2 * (sameParity j).card := by exact_mod_cast (card_sameParity hn j).symm
  have hterm : ∀ i : ZMod n, (stdAddChar (-(i * 0)) * x i +
      (-1) ^ j.val * (stdAddChar (-(i * c)) * x i) : ℂ) =
      2 * if i.val % 2 = j.val % 2 then x i else 0 := by
    intro i
    rw [mul_zero, neg_zero, AddChar.map_zero_eq_one, AddChar.map_neg_eq_inv, char_half hc,
      neg_one_pow_eq_pow_mod_two (n := j.val), neg_one_pow_eq_pow_mod_two (n := i.val)]
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;> simp [hi, hj] <;> ring
  have hsum : (∑ i, stdAddChar (-(i * 0)) * x i +
      (-1) ^ j.val * ∑ i, stdAddChar (-(i * c)) * x i : ℂ) = 2 * ∑ i ∈ sameParity j, x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, sameParity, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hne : ((sameParity j).card : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcard
    exact NeZero.ne (n : ℂ) hcard
  calc average x (sameParity j) = (n : ℂ)⁻¹ * (2 * ∑ i ∈ sameParity j, x i) := by
        rw [average, hcard]
        field_simp
    _ = _ := by rw [← hsum]; ring

/-- Even `n`, after an odd number of minutes. -/
theorem tendsto_even_succ (hn : Even n) (x : Ring n) :
    Tendsto (fun m : ℕ => (M n ^ (2 * m + 1)) x) atTop
      (𝓝 (WithLp.toLp 2 fun j => average x (otherParity j))) := by
  have h := ((LinearMap.continuous_of_finiteDimensional (M n)).tendsto _).comp (tendsto_even hn x)
  have e : M n (WithLp.toLp 2 fun j => average x (sameParity j)) =
      WithLp.toLp 2 fun j => average x (otherParity j) := by
    ext j
    rw [M_apply]
    have h1 : sameParity (j + 1) = otherParity j := by
      have := parity_succ hn j
      ext i
      simp only [sameParity, otherParity, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have h2 : sameParity (j - 1) = otherParity j := by
      have := parity_succ hn (j - 1)
      rw [sub_add_cancel] at this
      ext i
      simp only [sameParity, otherParity, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    change (average x (sameParity (j - 1)) + average x (sameParity (j + 1))) / 2 =
      average x (otherParity j)
    rw [h1, h2]
    ring
  rw [e] at h
  refine h.congr fun m => ?_
  rw [pow_succ']
  rfl

/-- The claim `m5`, for every `n ≥ 1`. -/
theorem certificate (n : ℕ) [NeZero n] :
    -- what the operators do
    (∀ (x : Ring n) j, S n x j = x (j + 1)) ∧
    (∀ (x : Ring n) j, M n x j = (x (j - 1) + x (j + 1)) / 2) ∧
    M n = (1 / 2 : ℂ) • (S n + (S n).adjoint) ∧
    -- `S` is normal, and both products are 1
    ((S n).adjoint * S n = 1 ∧ S n * (S n).adjoint = 1) ∧
    -- the lists `v_k`: perpendicular, and eigenvectors of `S` and of `M`
    (∀ k (j : ZMod n), v n k j = exp (2 * π * I / n) ^ (j.val * k)) ∧
    (∀ k < n, ∀ l < n, k ≠ l → inner ℂ (v n k) (v n l) = 0) ∧
    (∀ k < n, v n k ≠ 0 ∧ S n (v n k) = exp (2 * π * I / n) ^ k • v n k ∧
      M n (v n k) = (Real.cos (2 * π * k / n) : ℂ) • v n k) ∧
    -- odd `n`: every list tends to the constant list with its average
    (Odd n → ∀ x : Ring n, Tendsto (fun m : ℕ => (M n ^ m) x) atTop
      (𝓝 (WithLp.toLp 2 fun _ => average x Finset.univ))) ∧
    -- even `n`: after an even number of minutes the average over the places of the same parity,
    -- after an odd number the average over the others
    (Even n → ∀ x : Ring n,
      Tendsto (fun m : ℕ => (M n ^ (2 * m)) x) atTop
        (𝓝 (WithLp.toLp 2 fun j => average x (sameParity j))) ∧
      Tendsto (fun m : ℕ => (M n ^ (2 * m + 1)) x) atTop
        (𝓝 (WithLp.toLp 2 fun j => average x (otherParity j)))) := by
  refine ⟨S_apply, M_apply, rfl, ⟨?_, ?_⟩, fun k j => rfl, fun k hk l hl hkl => ?_,
    fun k hk => ⟨fun h => ?_, ?_, ?_⟩, tendsto_odd, fun hn x => ⟨tendsto_even hn x,
      tendsto_even_succ hn x⟩⟩
  · refine LinearMap.ext fun x => ?_
    ext j
    change (S n).adjoint (S n x) j = x j
    rw [adjoint_apply, S_apply, sub_add_cancel]
  · refine LinearMap.ext fun x => ?_
    ext j
    change S n ((S n).adjoint x) j = x j
    rw [S_apply, adjoint_apply, add_sub_cancel_right]
  · rw [v_eq, v_eq]
    refine inner_wave fun h => hkl ?_
    have := congrArg ZMod.val h
    rwa [val_natCast, val_natCast, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this
  · have h0 := congrArg (fun x : Ring n => x 0) h
    simp [v] at h0
  · rw [v_eq, S_wave, char_natCast]
    rfl
  · rw [v_eq, M_wave, cosine, val_natCast, Nat.mod_eq_of_lt hk]

end Arche.Developments.RowAndColumn.Claim5
