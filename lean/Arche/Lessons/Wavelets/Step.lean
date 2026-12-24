import Arche.Lessons.Wavelets.Coefficients

/-! How many Haar functions does a jump need: `x.ana.wavelets.step`. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Step
open Scaling Haar Coefficients

/-- The function that is `1` on `[0,1/3)` and `0` on `[1/3,1]`. -/
def f (x : ℝ) : ℂ := if x < 1/3 then 1 else 0

lemma f_meas : Measurable f := Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma mem_f : MemLp f 2 unit :=
  MemLp.of_bound f_meas.aestronglyMeasurable 1 (.of_forall fun x => by unfold f; split_ifs <;> simp)

lemma jump_integrable (s x y : ℝ) :
    IntervalIntegrable (fun t => if t < s then (1:ℂ) else 0) volume x y := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
    (.of_forall fun t => ?_)
  simp only
  split_ifs <;> simp

/-- The integral of a jump at `s`. -/
lemma jump {s e : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ e) :
    ∫ t in (0:ℝ)..e, (if t < s then (1:ℂ) else 0) = s := by
  have a : ∫ t in (0:ℝ)..s, (if t < s then (1:ℂ) else 0) = ∫ t in (0:ℝ)..s, (1:ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have z : ∀ᵐ t : ℝ, t ≠ s := by simp [ae_iff]
    filter_upwards [z] with t ht hm
    rw [Set.uIoc_of_le h0] at hm
    exact ite_eq_left (lt_of_le_of_ne hm.2 ht)
  have b : ∫ t in s..e, (if t < s then (1:ℂ) else 0) = ∫ t in s..e, (0:ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le h1] at ht
    exact ite_eq_right (not_lt.mpr ht.1)
  have i := jump_integrable s
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 s) (i s e), a, b]
  simp

/-- The number `k` of the interval of level `j` that contains the jump. -/
def place (j : ℕ) : ℕ := 2^j / 3

lemma place_lt (j : ℕ) : place j < 2^j := Nat.div_lt_self (by positivity) (by norm_num)

/-- `2^j/3` is not an integer: the remainder is `1` or `2`. -/
lemma remainder (j : ℕ) : 2^j = 3 * place j + 1 ∨ 2^j = 3 * place j + 2 := by
  have h : ¬ 3 ∣ 2^j := fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  unfold place; omega

/-- On the other intervals `f` is constant and the coefficient is `0`. -/
lemma coef_other {j k : ℕ} (hk : k < 2^j) (h : k ≠ place j) : coef f j k = 0 := by
  have e0 := eta_pos j
  have e2 := eta_two j
  rw [formula mem_f hk]
  have z : ∫ t in (0:ℝ)..eta j, (f (2*k*eta j + t) - f ((2*k+1)*eta j + t)) = ∫ t in (0:ℝ)..eta j, (0:ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have z : ∀ᵐ t : ℝ, t ≠ eta j := by simp [ae_iff]
    filter_upwards [z] with t ht hm
    rw [Set.uIoc_of_le e0.le] at hm
    have t1 : t < eta j := lt_of_le_of_ne hm.2 ht
    rcases lt_or_gt_of_ne h with q | q
    · -- the interval lies on the left of the jump
      have a : 3 * (k + 1) ≤ 2^j := by have := remainder j; omega
      have a : 3 * ((k:ℝ) + 1) ≤ 2^j := by exact_mod_cast a
      have b := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 2 * eta j)
      rw [f, f, ite_eq_left (by linarith), ite_eq_left (by linarith), sub_self]
    · -- the interval lies on the right of the jump
      have a : 2^j ≤ 3 * k := by have := remainder j; omega
      have a : (2:ℝ)^j ≤ 3 * k := by exact_mod_cast a
      have b := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 2 * eta j)
      rw [f, f, ite_eq_right (by linarith [hm.1]), ite_eq_right (by linarith [hm.1]), sub_self]
  rw [z]; simp

/-- The coefficient of the interval with the jump, for `θ = 1/3` and for `θ = 2/3`. -/
lemma coef_place (j : ℕ) : coef f j (place j) = ((1/3 * (2:ℝ)^(-((j:ℝ)/2)) : ℝ) : ℂ) := by
  have e0 := eta_pos j
  have e2 := eta_two j
  have z : ∫ t in (0:ℝ)..eta j, (f (2*(place j)*eta j + t) - f ((2*(place j)+1)*eta j + t)) =
      ((2/3 * eta j : ℝ) : ℂ) := by
    rcases remainder j with h | h
    · -- the part where `f` is `1` lies in the left half
      have h : (2:ℝ)^j = 3 * place j + 1 := by exact_mod_cast h
      rw [h] at e2
      rw [← jump (s := 2/3 * eta j) (e := eta j) (by positivity) (by linarith)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le e0.le] at ht
      simp only [f]
      rw [ite_eq_right (c := (2*(place j:ℝ)+1)*eta j + t < 1/3) (by linarith [ht.1]), sub_zero]
      congr 1
      exact propext ⟨fun _ => by linarith, fun _ => by linarith⟩
    · -- it covers the left half and a sixth of the interval on the right
      have h : (2:ℝ)^j = 3 * place j + 2 := by exact_mod_cast h
      rw [h] at e2
      have c : ∫ t in (0:ℝ)..eta j, (f (2*(place j)*eta j + t) - f ((2*(place j)+1)*eta j + t)) =
          ∫ t in (0:ℝ)..eta j, ((1:ℂ) - if t < 1/3 * eta j then 1 else 0) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le e0.le] at ht
        simp only [f]
        rw [ite_eq_left (c := 2*(place j:ℝ)*eta j + t < 1/3) (by linarith [ht.2])]
        congr 2
        exact propext ⟨fun _ => by linarith, fun _ => by linarith⟩
      have i := jump_integrable (1/3 * eta j) 0 (eta j)
      rw [c, intervalIntegral.integral_sub intervalIntegrable_const i,
        jump (by positivity) (by linarith), intervalIntegral.integral_const]
      simp only [sub_zero, Complex.real_smul, mul_one]
      push_cast; ring
  rw [formula mem_f (place_lt j), z, ← Complex.ofReal_mul]
  congr 1
  rw [q_pow]; linear_combination (2/3) * root_q j

/-- The coefficient of the function `1`. -/
lemma coef_none : ⟪cls unit (haar none), cls unit f⟫_ℂ = 1/3 := by
  rw [cls_inner (mem_haar _) mem_f]
  have e : (fun x => f x * conj (haar none x)) = fun x => if x < 1/3 then (1:ℂ) else 0 := by
    funext x; simp [haar, f]
  rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    jump (by norm_num) (by norm_num)]
  norm_num

/-- The functions `1` and `ψ_{j,k}` with `j < J`. -/
def coarse (J : ℕ) : Finset Index :=
  Finset.insertNone ((Finset.range J).sigma fun _ => Finset.univ)

lemma mem_coarse {J j : ℕ} {k : Fin (2^j)} : (some ⟨j, k⟩ : Index) ∈ coarse J ↔ j < J := by
  simp [coarse]

/-- The index of the only coefficient of level `j` that is not zero. -/
def spot (j : ℕ) : Index := some ⟨j, ⟨place j, place_lt j⟩⟩

lemma spot_inj : Function.Injective spot := fun a b h => by
  simp only [spot, Option.some.injEq, Sigma.mk.injEq] at h; exact h.1

lemma coef_zero_or {j : ℕ} {k : Fin (2^j)}
    (h : ⟪cls unit (haar (some ⟨j, k⟩)), cls unit f⟫_ℂ ≠ 0) : (some ⟨j, k⟩ : Index) = spot j := by
  rw [coef_inner mem_f] at h
  have : (k:ℕ) = place j := by
    by_contra q; exact h (coef_other k.2 q)
  simp only [spot]; congr; exact Fin.ext this

lemma size (j : ℕ) : 0 < 1/3 * (2:ℝ)^(-((j:ℝ)/2)) := by positivity

lemma coef_spot (j : ℕ) : ⟪cls unit (haar (spot j)), cls unit f⟫_ℂ =
    ((1/3 * (2:ℝ)^(-((j:ℝ)/2)) : ℝ) : ℂ) := by
  rw [spot, coef_inner mem_f]; exact coef_place j

/-- Step 2: the square of the distance is `∑_{j ≥ J} 2^{-j}/9 = (2/9) 2^{-J}`. -/
lemma distance_sq (J : ℕ) : ‖cls unit f - part f (coarse J)‖^2 = 2/9 * (1/2:ℝ)^J := by
  have r := residual (f := f) (coarse J)
  have inj : Function.Injective fun i : ℕ => spot (J+i) := fun a b h => by
    have := spot_inj h; omega
  rw [← inj.hasSum_iff] at r
  · have e : ((fun i : Index => if i ∈ coarse J then 0 else ‖⟪cls unit (haar i), cls unit f⟫_ℂ‖^2) ∘
        fun i : ℕ => spot (J+i)) = fun i => 1/9 * (1/2:ℝ)^J * (1/2)^i := by
      funext i
      have n : spot (J+i) ∉ coarse J := by rw [spot, mem_coarse]; omega
      simp only [Function.comp_apply]
      rw [ite_eq_right n, coef_spot, Complex.norm_real, Real.norm_of_nonneg (size _).le, q_pow, mul_pow,
        ← pow_mul, mul_comm (J+i) 2, pow_mul, q_sq, pow_add]
      ring
    rw [e] at r
    have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
      (1/9 * (1/2:ℝ)^J)
    rw [r.unique g]; norm_num; ring
  · intro i hi
    split_ifs with h
    · rfl
    rcases i with _ | ⟨j, k⟩
    · exact absurd (by simp [coarse]) h
    · by_contra q
      have t := coef_zero_or (j := j) (k := k) (fun z => q (by rw [z]; simp))
      rw [mem_coarse, not_lt] at h
      exact hi ⟨j - J, by simp only [Nat.add_sub_cancel' h]; exact t.symm⟩

open Classical in
/-- `x.ana.wavelets.step.solution`. The coefficients, the distance and the number of terms. -/
theorem certificate :
    ⟪cls unit (haar none), cls unit f⟫_ℂ = 1/3 ∧
    (∀ j : ℕ, ∃! k : ℕ, k < 2^j ∧ coef f j k ≠ 0) ∧
    (∀ j k : ℕ, k < 2^j → coef f j k ≠ 0 → ‖coef f j k‖ = 1/3 * (2:ℝ)^(-((j:ℝ)/2))) ∧
    ∀ J : ℕ, (coarse J).card = 2^J ∧
      ‖cls unit f - part f (coarse J)‖ = √2/3 * (2:ℝ)^(-((J:ℝ)/2)) ∧
      {i ∈ coarse J | ⟪cls unit (haar i), cls unit f⟫_ℂ • cls unit (haar i) ≠ 0}.card = J + 1 := by
  classical
  have np (j : ℕ) : coef f j (place j) ≠ 0 := by
    rw [coef_place]; exact_mod_cast (size j).ne'
  refine ⟨coef_none, fun j => ⟨place j, ⟨place_lt j, np j⟩, fun k hk => ?_⟩, fun j k hk h => ?_,
    fun J => ⟨?_, ?_, ?_⟩⟩
  · by_contra q; exact hk.2 (coef_other hk.1 q)
  · have : k = place j := by by_contra q; exact h (coef_other hk q)
    rw [this, coef_place, Complex.norm_real, Real.norm_of_nonneg (size j).le]
  · rw [coarse, Finset.card_insertNone, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have := Nat.geomSum_eq (le_refl 2) J
    have := Nat.one_le_two_pow (n := J)
    simp at *; omega
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [distance_sq, q_pow, mul_pow, ← pow_mul, mul_comm J 2, pow_mul, q_sq]
    have h : √(2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (-(1/9 * (1/2:ℝ)^J)) * h
  · have e : {i ∈ coarse J | ⟪cls unit (haar i), cls unit f⟫_ℂ • cls unit (haar i) ≠ 0} =
        insert none ((Finset.range J).image spot) := by
      ext i
      have ne : cls unit (haar i) ≠ 0 := haar_ortho.ne_zero i
      rw [Finset.mem_filter, smul_ne_zero_iff, and_iff_left ne, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        rcases i with _ | ⟨j, k⟩
        · exact .inl rfl
        · exact .inr ⟨j, Finset.mem_range.mpr (mem_coarse.mp h1), (coef_zero_or h2).symm⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨by simp [coarse], by rw [coef_none]; norm_num⟩
        · exact ⟨mem_coarse.mpr (Finset.mem_range.mp hj), by
            rw [coef_spot]; exact_mod_cast (size j).ne'⟩
    rw [e, Finset.card_insert_of_notMem (by simp [spot]), Finset.card_image_of_injective _ spot_inj,
      Finset.card_range]

end Arche.Lessons.Wavelets.Step
