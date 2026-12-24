import Arche.Lessons.Wavelets.Haar

/-! The Haar coefficients of smooth functions and of functions of bounded variation:
parts (a) and (b) of `ana.wavelets.compression`. -/

noncomputable section
open MeasureTheory Filter Topology Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Coefficients
open Scaling Haar

/-- The coefficient `c_{j,k} = ∫_0^1 f ψ_{j,k}`. -/
def coef (f : ℝ → ℂ) (j k : ℕ) : ℂ := ∫ x in Set.Icc (0:ℝ) 1, f x * scaled j k psi x

/-- The part of the Haar series of `f` with the functions in `Λ`. -/
def part (f : ℝ → ℂ) (Λ : Finset Index) : L2 unit :=
  ∑ i ∈ Λ, ⟪cls unit (haar i), cls unit f⟫_ℂ • cls unit (haar i)

/-- Half the length of the intervals of level `j`. -/
def eta (j : ℕ) : ℝ := (1/2)^(j+1)

lemma eta_pos (j : ℕ) : 0 < eta j := by unfold eta; positivity

lemma eta_two (j : ℕ) : 2^j * (2 * eta j) = 1 := by
  unfold eta
  rw [pow_succ, one_div, inv_pow]
  have : (2:ℝ)^j ≠ 0 := by positivity
  field_simp

lemma conj_scaled (j k : ℤ) (x : ℝ) : conj (scaled j k psi x) = scaled j k psi x := by
  have h (y : ℝ) : conj (psi y) = psi y := by unfold psi; split_ifs <;> simp
  rw [scaled, map_mul, h, Complex.conj_ofReal]

lemma coef_inner {f : ℝ → ℂ} (hf : MemLp f 2 unit) (j : ℕ) (k : Fin (2^j)) :
    ⟪cls unit (haar (some ⟨j, k⟩)), cls unit f⟫_ℂ = coef f j k := by
  rw [cls_inner (mem_haar _) hf]
  unfold coef haar
  simp only [conj_scaled]

lemma index_le {j k : ℕ} (hk : k < 2^j) : (2*k+2) * eta j ≤ 1 := by
  have h := eta_two j
  have k1 : (k:ℝ) + 1 ≤ 2^j := by exact_mod_cast hk
  nlinarith [eta_pos j]

/-- The coefficient compares the two halves of an interval. -/
lemma formula {f : ℝ → ℂ} (hf : MemLp f 2 unit) {j k : ℕ} (hk : k < 2^j) :
    coef f j k = (((2:ℝ)^((j:ℝ)/2) : ℝ) : ℂ) *
      ∫ t in (0:ℝ)..eta j, (f (2*k*eta j + t) - f ((2*k+1)*eta j + t)) := by
  set r : ℂ := (((2:ℝ)^((j:ℝ)/2) : ℝ) : ℂ) with hr
  have e0 := eta_pos j
  have e2 := eta_two j
  have p : (0:ℝ) < 2^j := by positivity
  set a := 2*k*eta j with ha
  have a0 : 0 ≤ a := by positivity
  have a1 : a + 2*eta j ≤ 1 := by linarith [index_le hk]
  have ka : (2:ℝ)^j * a = k := by rw [ha]; linear_combination (k:ℝ) * e2
  have fi : IntegrableOn f (Set.Icc 0 1) volume := hf.integrable (by norm_num)
  have val (x : ℝ) : scaled j k psi x = r * psi (2^j * x - k) := by
    simp only [scaled, zpow_natCast, Int.cast_natCast]; rw [hr]
  have v1 {x : ℝ} (hx : x ∈ Set.Ico a (a+eta j)) : scaled j k psi x = r := by
    have x1 := mul_le_mul_of_nonneg_left hx.1 p.le
    have x2 := mul_lt_mul_of_pos_left hx.2 p
    rw [val, psi, ite_eq_left ⟨by linarith, by linarith⟩, mul_one]
  have v2 {x : ℝ} (hx : x ∈ Set.Ico (a+eta j) (a+2*eta j)) : scaled j k psi x = -r := by
    have x1 := mul_le_mul_of_nonneg_left hx.1 p.le
    have x2 := mul_lt_mul_of_pos_left hx.2 p
    rw [val, psi, ite_eq_right fun q => by linarith [q.2], ite_eq_left ⟨by linarith, by linarith⟩]
    ring
  have v3 {x : ℝ} (hx : x ∉ Set.Ico a (a+2*eta j)) : scaled j k psi x = 0 := by
    rw [val, psi_out, mul_zero]
    intro q
    refine hx ⟨le_of_mul_le_mul_left ?_ p, lt_of_mul_lt_mul_left ?_ p.le⟩
    · linarith [q.1]
    · linarith [q.2]
  have s1 : Set.Ico a (a+eta j) ⊆ Set.Icc 0 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have s2 : Set.Ico (a+eta j) (a+2*eta j) ⊆ Set.Icc 0 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have s : Set.Ico a (a+eta j) ∪ Set.Ico (a+eta j) (a+2*eta j) = Set.Ico a (a+2*eta j) :=
    Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)
  have g1 : ∫ x in Set.Ico a (a+eta j), f x * scaled j k psi x =
      r * ∫ t in (0:ℝ)..eta j, f (a+t) := by
    rw [setIntegral_congr_fun measurableSet_Ico fun x hx => by
        rw [v1 hx, mul_comm],
      integral_const_mul, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_comp_add_left, add_zero, intervalIntegral.integral_of_le (by linarith)]
  have g2 : ∫ x in Set.Ico (a+eta j) (a+2*eta j), f x * scaled j k psi x =
      -r * ∫ t in (0:ℝ)..eta j, f (a+eta j+t) := by
    rw [setIntegral_congr_fun measurableSet_Ico fun x hx => by
        rw [v2 hx, mul_comm],
      integral_const_mul, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_comp_add_left, add_zero,
      show a + eta j + eta j = a + 2*eta j by ring, intervalIntegral.integral_of_le (by linarith)]
  have i1 : IntegrableOn (fun x => f x * scaled j k psi x) (Set.Ico a (a+eta j)) volume :=
    IntegrableOn.congr_fun (f := fun x => f x * r) ((fi.mono_set s1).mul_const r)
      (fun x hx => by simp only; rw [v1 hx]) measurableSet_Ico
  have i2 : IntegrableOn (fun x => f x * scaled j k psi x) (Set.Ico (a+eta j) (a+2*eta j)) volume :=
    IntegrableOn.congr_fun (f := fun x => f x * -r) ((fi.mono_set s2).mul_const (-r))
      (fun x hx => by simp only; rw [v2 hx]) measurableSet_Ico
  have whole : coef f j k = ∫ x in Set.Ico a (a+2*eta j), f x * scaled j k psi x := by
    unfold coef
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) fun x hx => ?_)
    rw [v3 hx.2, mul_zero]
  have j1 : IntervalIntegrable (fun t => f (a+t)) volume 0 (eta j) := by
    have : IntervalIntegrable f volume a (a+eta j) := by
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)]; exact fi.mono_set s1
    simpa using this.comp_add_left a
  have j2 : IntervalIntegrable (fun t => f (a+eta j+t)) volume 0 (eta j) := by
    have : IntervalIntegrable f volume (a+eta j) (a+2*eta j) := by
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)]; exact fi.mono_set s2
    have := this.comp_add_left (a+eta j)
    rwa [sub_self, show a + 2*eta j - (a+eta j) = eta j by ring] at this
  rw [whole, ← s, setIntegral_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico i1 i2, g1, g2,
    show (2*(k:ℝ)+1)*eta j = a + eta j by rw [ha]; ring, intervalIntegral.integral_sub j1 j2]
  ring

/-- `q = 2^{-1/2}`, so that `2^{-j/2} = q^j`. -/
def q : ℝ := (2:ℝ)^(-(1/2:ℝ))

lemma q_pos : 0 < q := by unfold q; positivity
lemma q_sq : q^2 = 1/2 := by
  unfold q; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
lemma q_lt : q < 3/4 := by nlinarith [q_sq, q_pos]
lemma q_pow (j : ℕ) : (2:ℝ)^(-((j:ℝ)/2)) = q^j := by
  unfold q; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
lemma root_q (j : ℕ) : (2:ℝ)^((j:ℝ)/2) * eta j = 1/2 * q^j := by
  have h : (2:ℝ)^((j:ℝ)/2) * q^j = 1 := by
    rw [← q_pow, ← Real.rpow_add (by norm_num)]; simp
  have h2 : eta j = 1/2 * (q^j * q^j) := by
    rw [← pow_add, ← two_mul, pow_mul, q_sq, eta, pow_succ]; ring
  rw [h2]; linear_combination (1/2 * q^j) * h

/-- Step 1, part (a). -/
theorem smooth {f : ℝ → ℂ} (hf : MemLp f 2 unit) {C α : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ‖f x - f y‖ ≤ C * |x-y|^α)
    {j k : ℕ} (hk : k < 2^j) :
    ‖coef f j k‖ ≤ C/2 * (2:ℝ)^(-(α*(j+1))) * (2:ℝ)^(-((j:ℝ)/2)) := by
  have e0 := eta_pos j
  have a1 := index_le hk
  have b : ‖∫ t in (0:ℝ)..eta j, (f (2*k*eta j + t) - f ((2*k+1)*eta j + t))‖ ≤
      (C * (eta j)^α) * |eta j - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le e0.le] at ht
    have k0 : 0 ≤ (k:ℝ) * eta j := by positivity
    refine (h _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_eq ?_
    rw [show 2*k*eta j + t - ((2*k+1)*eta j + t) = -eta j by ring, abs_neg, abs_of_pos e0]
  have ep : (eta j)^α = (2:ℝ)^(-(α*(j+1))) := by
    unfold eta
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [formula hf hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
  rw [sub_zero, abs_of_pos e0, ep, q_pow]
  linear_combination (C * (2:ℝ)^(-(α*(j+1)))) * root_q j

/-- For fixed `t` the points increase, so the sum is at most the variation. -/
lemma points {f : ℝ → ℂ} {V : ℝ} (hV0 : 0 ≤ V)
    (hV : eVariationOn f (Set.Icc 0 1) = ENNReal.ofReal V) (j : ℕ) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ eta j) :
    ∑ k ∈ Finset.range (2^j), ‖f (2*k*eta j + t) - f ((2*k+1)*eta j + t)‖ ≤ V := by
  have e0 := eta_pos j
  -- the points `iη + t`
  let u : ℕ → ℝ := fun i => min (i * eta j + t) 1
  have um : Monotone u := fun a b hab => by
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    exact min_le_min_right _ (by nlinarith)
  have us (i : ℕ) : u i ∈ Set.Icc (0:ℝ) 1 := ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have uv {i : ℕ} (hi : i < 2 * 2^j) : u i = i * eta j + t := by
    refine min_eq_left ?_
    have i1 : (i:ℝ) + 1 ≤ 2 * 2^j := by exact_mod_cast hi
    have := eta_two j
    nlinarith
  have s := eVariationOn.sum_le (f := f) (s := Set.Icc 0 1) (n := 2*2^j) um us
  rw [hV] at s
  have s' : ∑ i ∈ Finset.range (2*2^j), ‖f (u (i+1)) - f (u i)‖ ≤ V := by
    have e (i : ℕ) : edist (f (u (i+1))) (f (u i)) = ENNReal.ofReal ‖f (u (i+1)) - f (u i)‖ := by
      rw [edist_dist, dist_eq_norm]
    simp only [e] at s
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _] at s
    exact (ENNReal.ofReal_le_ofReal_iff hV0).mp s
  refine le_trans ?_ s'
  have g : ∀ n : ℕ, ∑ k ∈ Finset.range n, ‖f (u (2*k)) - f (u (2*k+1))‖ ≤
      ∑ i ∈ Finset.range (2*n), ‖f (u (i+1)) - f (u i)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, norm_sub_rev (f (u (2*n)))]
      linarith [norm_nonneg (f (u (2*n+1+1)) - f (u (2*n+1)))]
  refine le_trans (le_of_eq ?_) (g (2^j))
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  rw [uv (by omega), uv (by omega)]; push_cast; rfl

/-- Step 2, part (b). -/
theorem level {f : ℝ → ℂ} (hf : MemLp f 2 unit) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : eVariationOn f (Set.Icc 0 1) = ENNReal.ofReal V) (j : ℕ) :
    ∑ k ∈ Finset.range (2^j), ‖coef f j k‖ ≤ V/2 * (2:ℝ)^(-((j:ℝ)/2)) := by
  have e0 := eta_pos j
  have fi : IntegrableOn f (Set.Icc 0 1) volume := hf.integrable (by norm_num)
  have ii {a : ℝ} (h0 : 0 ≤ a) (h1 : a + eta j ≤ 1) :
      IntervalIntegrable (fun t => f (a+t)) volume 0 (eta j) := by
    have : IntervalIntegrable f volume a (a+eta j) := by
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)]
      exact fi.mono_set fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using this.comp_add_left a
  have id (k : ℕ) (hk : k ∈ Finset.range (2^j)) : IntervalIntegrable
      (fun t => ‖f (2*k*eta j + t) - f ((2*k+1)*eta j + t)‖) volume 0 (eta j) := by
    have := index_le (Finset.mem_range.mp hk)
    exact ((ii (by positivity) (by linarith)).sub (ii (by positivity) (by linarith))).norm
  calc ∑ k ∈ Finset.range (2^j), ‖coef f j k‖
      ≤ ∑ k ∈ Finset.range (2^j), (2:ℝ)^((j:ℝ)/2) *
          ∫ t in (0:ℝ)..eta j, ‖f (2*k*eta j + t) - f ((2*k+1)*eta j + t)‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [formula hf (Finset.mem_range.mp hk), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm e0.le)
          (by positivity)
    _ = (2:ℝ)^((j:ℝ)/2) * ∫ t in (0:ℝ)..eta j,
          ∑ k ∈ Finset.range (2^j), ‖f (2*k*eta j + t) - f ((2*k+1)*eta j + t)‖ := by
        rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum id]
    _ ≤ (2:ℝ)^((j:ℝ)/2) * ∫ t in (0:ℝ)..eta j, V := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine intervalIntegral.integral_mono_on e0.le (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ id) (by simp) fun t ht => ?_
        exact points hV0 hV j ht.1 ht.2
    _ = V/2 * (2:ℝ)^(-((j:ℝ)/2)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, q_pow]
        linear_combination V * root_q j

/-- The square of the error is the sum of the squares of the coefficients left out. -/
lemma residual {f : ℝ → ℂ} (Λ : Finset Index) :
    HasSum (fun i => if i ∈ Λ then 0 else ‖⟪cls unit (haar i), cls unit f⟫_ℂ‖^2)
      (‖cls unit f - part f Λ‖^2) := by
  have o := haar_ortho
  set g := cls unit f - part f Λ
  have c (i : Index) : ‖⟪cls unit (haar i), g⟫_ℂ‖^2 =
      if i ∈ Λ then 0 else ‖⟪cls unit (haar i), cls unit f⟫_ℂ‖^2 := by
    split_ifs with h
    · rw [inner_sub_right, part, o.inner_right_sum _ h, sub_self]; simp
    · have z : ⟪cls unit (haar i), part f Λ⟫_ℂ = 0 := by
        rw [part, inner_sum]
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [inner_smul_right, o.2 (fun e : i = l => h (by rw [e]; exact hl)), mul_zero]
      rw [inner_sub_right, z, sub_zero]
  have t := (HilbertSpaces.Orthonormal.bases o).2.mp interval.2.2 g
  simp only [← c]
  rw [← t]
  exact (o.inner_products_summable g).hasSum

end Arche.Lessons.Wavelets.Coefficients
