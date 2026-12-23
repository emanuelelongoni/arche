import Arche.Lessons.Pde.HeatKernel

/-! Step 2 of ana.pde.heat-kernel.proof: differentiation under the integral, as often as one
likes, for polynomials in `x` and `1/t` times the bell curve. -/

open MeasureTheory Real Topology Filter
namespace Arche.Lessons.Pde.HeatSmooth
open Arche.Lessons.Pde.HeatKernel
noncomputable section
variable {n : ℕ}

abbrev X (n : ℕ) := Fin n → ℝ
abbrev P (n : ℕ) := X n × ℝ

def dx (i : Fin n) : P n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (X n) ℝ)
def dt : P n →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (X n) ℝ

/-- The linear form with the coordinates `a` and `b`. -/
def form (a : Fin n → ℝ) (b : ℝ) : P n →L[ℝ] ℝ := ∑ i, a i • dx i + b • dt

lemma form_apply (a : Fin n → ℝ) (b : ℝ) (v : P n) :
    form a b v = ∑ i, a i * v.1 i + b * v.2 := by
  simp [form, dx, dt]

/-- The polynomials in the `x i` and `1/t`. -/
def poly (n : ℕ) : Subalgebra ℝ (P n → ℝ) :=
  Algebra.adjoin ℝ (Set.range (fun (i : Fin n) (z : P n) => z.1 i) ∪ {fun z => z.2⁻¹})

lemma coord_mem (i : Fin n) : (fun z : P n => z.1 i) ∈ poly n :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
lemma inv_mem : (fun z : P n => z.2⁻¹) ∈ poly n :=
  Algebra.subset_adjoin (Or.inr rfl)

/-- The partial derivatives of a polynomial in `x` and `1/t` are of the same kind. -/
lemma polyDeriv {p : P n → ℝ} (hp : p ∈ poly n) :
    ∃ (q : Fin n → P n → ℝ) (r : P n → ℝ), (∀ i, q i ∈ poly n) ∧ r ∈ poly n ∧
      ∀ z : P n, 0 < z.2 → HasFDerivAt p (form (fun i => q i z) (r z)) z := by
  classical
  induction hp using Algebra.adjoin_induction with
  | mem p h =>
    rcases h with ⟨i, rfl⟩ | h
    · refine ⟨fun j => if j = i then 1 else 0, 0, fun j => ?_, zero_mem _, fun z _ => ?_⟩
      · by_cases h : j = i
        · simp [h]
        · simp [h]
      · have e : form (fun j => (if j = i then (1 : P n → ℝ) else 0) z) 0 = dx i := by
          apply ContinuousLinearMap.ext
          intro v
          simp [form_apply, dx, ite_apply]
        exact e ▸ (dx i : P n →L[ℝ] ℝ).hasFDerivAt
    · rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨0, -(fun z => z.2⁻¹)^2, fun _ => zero_mem _,
        neg_mem (pow_mem inv_mem 2), fun z hz => ?_⟩
      convert (hasDerivAt_inv hz.ne').comp_hasFDerivAt z (dt : P n →L[ℝ] ℝ).hasFDerivAt using 1
      · rfl
      · apply ContinuousLinearMap.ext
        intro v
        simp [form_apply, dt]
  | algebraMap c =>
    refine ⟨0, 0, fun _ => zero_mem _, zero_mem _, fun z _ => ?_⟩
    have e : form (fun i => (0 : Fin n → P n → ℝ) i z) ((0 : P n → ℝ) z) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [form_apply]
    exact e ▸ hasFDerivAt_const c z
  | add p p' _ _ h h' =>
    obtain ⟨q, r, hq, hr, H⟩ := h
    obtain ⟨q', r', hq', hr', H'⟩ := h'
    refine ⟨q + q', r + r', fun i => add_mem (hq i) (hq' i), add_mem hr hr', fun z hz => ?_⟩
    convert (H z hz).add (H' z hz) using 1
    simp only [form, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | mul p p' mp mp' h h' =>
    obtain ⟨q, r, hq, hr, H⟩ := h
    obtain ⟨q', r', hq', hr', H'⟩ := h'
    refine ⟨fun i => p * q' i + p' * q i, p * r' + p' * r,
      fun i => add_mem (mul_mem mp (hq' i)) (mul_mem mp' (hq i)),
      add_mem (mul_mem mp hr') (mul_mem mp' hr), fun z hz => ?_⟩
    convert (H z hz).mul (H' z hz) using 1
    simp only [form, Pi.add_apply, Pi.mul_apply, add_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum, smul_smul]
    abel

/-- A polynomial in `x` and `1/t` is bounded by a power of `1+|x|` for `t ≥ a`. -/
lemma polyBound {p : P n → ℝ} (hp : p ∈ poly n) {a : ℝ} (ha : 0 < a) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ z : P n, a ≤ z.2 → |p z| ≤ C * (1 + ‖z.1‖)^m := by
  induction hp using Algebra.adjoin_induction with
  | mem p h =>
    rcases h with ⟨i, rfl⟩ | h
    · refine ⟨1, 1, zero_le_one, fun z _ => ?_⟩
      have := norm_le_pi_norm z.1 i
      rw [Real.norm_eq_abs] at this
      simp only [pow_one, one_mul]
      linarith
    · rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨a⁻¹, 0, by positivity, fun z hz => ?_⟩
      have : 0 < z.2 := ha.trans_le hz
      rw [pow_zero, mul_one, abs_of_pos (by positivity)]
      exact inv_anti₀ ha hz
  | algebraMap c => exact ⟨|c|, 0, abs_nonneg c, fun z _ => by simp⟩
  | add p p' _ _ h h' =>
    obtain ⟨C, m, hC, H⟩ := h
    obtain ⟨C', m', hC', H'⟩ := h'
    refine ⟨C + C', max m m', by positivity, fun z hz => ?_⟩
    have o : 1 ≤ 1 + ‖z.1‖ := by linarith [norm_nonneg z.1]
    calc |p z + p' z| ≤ |p z| + |p' z| := abs_add_le _ _
      _ ≤ C * (1 + ‖z.1‖)^m + C' * (1 + ‖z.1‖)^m' := add_le_add (H z hz) (H' z hz)
      _ ≤ _ := by
        rw [add_mul]
        gcongr <;> simp
  | mul p p' _ _ h h' =>
    obtain ⟨C, m, hC, H⟩ := h
    obtain ⟨C', m', hC', H'⟩ := h'
    refine ⟨C * C', m + m', by positivity, fun z hz => ?_⟩
    rw [Pi.mul_apply, abs_mul]
    calc _ ≤ (C * (1 + ‖z.1‖)^m) * (C' * (1 + ‖z.1‖)^m') :=
          mul_le_mul (H z hz) (H' z hz) (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- The bell curve as a function of `(x,t)`. -/
def G (z : P n) : ℝ := K z.2 z.1

lemma K_pos {t : ℝ} (ht : 0 < t) (x : X n) : 0 < K t x :=
  Finset.prod_pos fun i _ => by unfold factor; positivity

lemma G_deriv (z : P n) (hz : 0 < z.2) :
    HasFDerivAt G (form (fun i => -(1/(2*z.2)) * z.1 i * G z)
      ((∑ i, coeff z.2 (z.1 i)) * G z)) z := by
  have d : DifferentiableAt ℝ (G : P n → ℝ) z := by
    unfold G K factor
    have : (4 * π * z.2) ≠ 0 := by positivity
    have : √(4 * π * z.2) ≠ 0 := by positivity
    fun_prop (disch := first | assumption | positivity)
  convert d.hasFDerivAt using 1
  ext v
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, form_apply,
      mul_zero, add_zero]
    rw [show ((v, 0) : P n) = ∑ i, v i • ((Pi.single i 1, 0) : P n) by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply], map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm (v i)]
    congr 1
    have line : HasDerivAt (fun s : ℝ => ((Function.update z.1 i s, z.2) : P n))
        (Pi.single i 1, 0) (z.1 i) := (hasDerivAt_update z.1 i (z.1 i)).prodMk (hasDerivAt_const _ _)
    have e : ((Function.update z.1 i (z.1 i), z.2) : P n) = z := by simp
    have a := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((Function.update z.1 i s, z.2) : P n))
      (z.1 i) (l := G) (l' := fderiv ℝ G z) (by simpa only [e] using d.hasFDerivAt) line
    refine HasDerivAt.unique ?_ a
    let c := ∏ j ∈ Finset.univ.erase i, factor z.2 (z.1 j)
    have split (s : ℝ) : K z.2 (Function.update z.1 i s) = factor z.2 s * c := by
      unfold K
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have g : G z = factor z.2 (z.1 i) * c := by rw [← split, Function.update_eq_self]; rfl
    have f := (firstFactor z.2 (z.1 i)).mul_const c
    rw [mul_assoc, ← g] at f
    exact f.congr_of_eventuallyEq (Eventually.of_forall split)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, form_apply]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
    have line : HasDerivAt (fun s : ℝ => ((z.1, s) : P n)) (0, 1) z.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (timeProduct hz z.1 Finset.univ).unique (HasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => ((z.1, s) : P n)) z.2 (l := G) d.hasFDerivAt line)

/-- Each partial derivative of a polynomial times the bell curve is a polynomial times
the bell curve. -/
lemma step {p : P n → ℝ} (hp : p ∈ poly n) :
    ∃ (q : Fin n → P n → ℝ) (r : P n → ℝ), (∀ i, q i ∈ poly n) ∧ r ∈ poly n ∧
      ∀ z : P n, 0 < z.2 →
        HasFDerivAt (fun z => p z * G z) (form (fun i => q i z * G z) (r z * G z)) z := by
  obtain ⟨q, r, hq, hr, H⟩ := polyDeriv hp
  let J : P n → ℝ := fun z => z.2⁻¹
  let c (i : Fin n) : P n → ℝ := fun z => z.1 i
  refine ⟨fun i => q i + p * ((-(1/2:ℝ)) • (J * c i)),
    r + p * ∑ i, ((1/4:ℝ) • (J^2 * c i^2) - (1/2:ℝ) • J),
    fun i => add_mem (hq i) (mul_mem hp (Subalgebra.smul_mem _ (mul_mem inv_mem (coord_mem i)) _)),
    add_mem hr (mul_mem hp (sum_mem fun i _ => sub_mem
      (Subalgebra.smul_mem _ (mul_mem (pow_mem inv_mem 2) (pow_mem (coord_mem i) 2)) _)
      (Subalgebra.smul_mem _ inv_mem _))), fun z hz => ?_⟩
  convert (H z hz).mul (G_deriv z hz) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply, _root_.smul_apply, form_apply,
    smul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply,
    Pi.pow_apply, J, c, mul_add, Finset.mul_sum]
  have e : ∑ i, (1/4 * (z.2⁻¹^2 * z.1 i^2) - 1/2 * z.2⁻¹) = ∑ i, coeff z.2 (z.1 i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold coeff
    field_simp
  rw [← Finset.mul_sum, e]
  have e2 : ∑ i, (q i z + p z * (-(1/2) * (z.2⁻¹ * z.1 i))) * G z * v.1 i =
      ∑ i, p z * (-(1/(2*z.2)) * z.1 i * G z * v.1 i) + ∑ i, G z * (q i z * v.1 i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  rw [e2]
  ring

/-- The common dominating function. -/
def major (c : ℝ) (y : X n) : ℝ := ∏ i, exp (-c * y i^2)

lemma major_int {c : ℝ} (hc : 0 < c) : Integrable (major c : X n → ℝ) :=
  Integrable.fintype_prod (f := fun _ s => exp (-c * s^2)) fun _ => integrable_exp_neg_mul_sq hc

/-- One variable: the power is absorbed by a part of the exponent. -/
lemma absorb {c : ℝ} (hc : 0 < c) (m : ℕ) (s : ℝ) :
    (1 + |s|)^m * exp (-(2*c) * s^2) ≤ exp (m^2/(4*c)) * exp (-c * s^2) := by
  have h : (1 + |s|)^m ≤ exp (m * |s|) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp |s|]) m
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have e : (m:ℝ)^2/(4*c) + -c * s^2 - (m*|s| + -(2*c)*s^2) = (m/(2*c) - |s|)^2 * c := by
    rw [sub_sq, sq_abs]
    field_simp
    ring
  nlinarith [mul_nonneg (sq_nonneg ((m:ℝ)/(2*c) - |s|)) hc.le]

lemma factorBound {R a b x t y : ℝ} (ha : 0 < a) (hx : |x| ≤ R) (hat : a ≤ t) (htb : t ≤ b) :
    factor t (x - y) ≤ (√(4*π*a))⁻¹ * exp (R^2/(4*a)) * exp (-(2*(1/(16*b))) * y^2) := by
  have ht := ha.trans_le hat
  have hb := ht.trans_le htb
  unfold factor
  rw [mul_assoc (√(4*π*a))⁻¹, ← exp_add]
  refine mul_le_mul (inv_anti₀ (by positivity) (sqrt_le_sqrt (by gcongr)))
    (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  have hx2 : x^2 ≤ R^2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
  have h1 : y^2/2 - R^2 ≤ (x-y)^2 := by nlinarith [sq_nonneg (2*x - y)]
  have h2 : 1/(4*t) * R^2 ≤ R^2/(4*a) := by
    rw [one_div, inv_mul_eq_div]; gcongr
  have h3 : 1/(4*b) * (y^2/2) ≤ 1/(4*t) * (y^2/2) := by gcongr
  have h4 : 1/(4*t) * (y^2/2 - R^2) ≤ 1/(4*t) * (x-y)^2 := by gcongr
  have e : 2*(1/(16*b)) * y^2 = 1/(4*b) * (y^2/2) := by field_simp; ring
  rw [mul_sub] at h4
  linarith

lemma collect (C R A c : ℝ) (m : ℕ) (y : X n) :
    (C * ((1+R) * ∏ i, (1 + |y i|))^m) * ∏ i, (A * exp (-(2*c) * y i^2)) =
    C * (1+R)^m * (A^n * ∏ i, ((1 + |y i|)^m * exp (-(2*c) * y i^2))) := by
  rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma collect' (C R A c B : ℝ) (m : ℕ) (y : X n) :
    C * (1+R)^m * (A * B)^n * ∏ i, exp (-c * y i^2) =
    C * (1+R)^m * (A^n * ∏ i, (B * exp (-c * y i^2))) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The uniform bound for `|x| ≤ R`, `a ≤ t ≤ b`. -/
lemma dom {p : P n → ℝ} (hp : p ∈ poly n) {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hb : 0 < b) :
    ∃ C, 0 ≤ C ∧ ∀ (x : X n) (t : ℝ) (y : X n), ‖x‖ ≤ R → a ≤ t → t ≤ b →
      |p (x - y, t) * G (x - y, t)| ≤ C * major (1/(16*b)) y := by
  obtain ⟨C, m, hC, H⟩ := polyBound hp ha
  obtain ⟨A, hA0, hA⟩ : ∃ A, 0 < A ∧ A = (√(4*π*a))⁻¹ * exp (R^2/(4*a)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨c, hc, ec⟩ : ∃ c, 0 < c ∧ c = 1/(16*b) := ⟨_, by positivity, rfl⟩
  rw [← ec]
  refine ⟨C * (1+R)^m * (A * exp (m^2/(4*c)))^n, by positivity,
    fun x t y hx hat htb => ?_⟩
  have ht := ha.trans_le hat
  have norm : 1 + ‖x - y‖ ≤ (1+R) * ∏ i, (1 + |y i|) := by
    have o : 1 ≤ ∏ i, (1 + |y i|) :=
      by
        exact Finset.one_le_prod₀ fun i _ => by linarith [abs_nonneg (y i)]
    have h : ‖y‖ ≤ ∏ i, (1 + |y i|) - 1 := by
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun j => if j = i then 1 + |y i| else 1)
        (g := fun j => 1 + |y j|) (fun j _ => by split <;> positivity) fun j _ => by
          split
          · next h => rw [h]
          · linarith [abs_nonneg (y j)]
      rw [Finset.prod_ite_eq' Finset.univ i (fun _ => 1 + |y i|)] at this
      simp only [Finset.mem_univ, ite_true] at this
      rw [Real.norm_eq_abs]
      linarith
    have := norm_sub_le x y
    nlinarith
  have g : G (x - y, t) ≤ ∏ i, (A * exp (-(2*c) * y i^2)) := by
    unfold G K
    refine Finset.prod_le_prod₀ (fun i _ => by unfold factor; positivity) fun i _ => ?_
    rw [hA, ec]
    exact factorBound ha ((norm_le_pi_norm x i).trans hx) hat htb
  have gp : 0 < G (x - y, t) := K_pos ht _
  rw [abs_mul, abs_of_pos gp]
  have hP : 0 ≤ ∏ i, (A * exp (-(2*c) * y i^2)) := Finset.prod_nonneg fun i _ => by positivity
  have s1 : |p (x - y, t)| * G (x - y, t) ≤
      (C * (1 + ‖x - y‖)^m) * ∏ i, (A * exp (-(2*c) * y i^2)) :=
    mul_le_mul (H (x - y, t) hat) g gp.le (by positivity)
  have s2 : (C * (1 + ‖x - y‖)^m) * ∏ i, (A * exp (-(2*c) * y i^2)) ≤
      (C * ((1+R) * ∏ i, (1 + |y i|))^m) * ∏ i, (A * exp (-(2*c) * y i^2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) norm m) hC) hP
  refine (s1.trans s2).trans ?_
  rw [collect, major, collect']
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => absorb hc m (y i))
    (by positivity)) (by positivity)

/-- The integrals of `f` against a polynomial times the bell curve. -/
def U (f : X n → ℝ) (p : P n → ℝ) (z : P n) : ℝ :=
  ∫ y, p (z.1 - y, z.2) * G (z.1 - y, z.2) * f y

lemma poly_cont {p : P n → ℝ} (hp : p ∈ poly n) {t : ℝ} (ht : 0 < t) (x : X n) :
    Continuous fun y => p (x - y, t) * G (x - y, t) := by
  obtain ⟨_, _, _, _, H⟩ := step hp
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp (f := fun y : X n => ((x - y, t) : P n)) (H (x-y,t) ht).continuousAt
    (((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt)

lemma U_int {f : X n → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    {p : P n → ℝ} (hp : p ∈ poly n) {t : ℝ} (ht : 0 < t) (x : X n) :
    Integrable fun y => p (x - y, t) * G (x - y, t) * f y := by
  obtain ⟨C, hC, H⟩ := dom hp (norm_nonneg x) ht ht
  refine Integrable.mul_bdd (c := M) ?_ hf.aestronglyMeasurable (Eventually.of_forall hM)
  exact ((major_int (n := n) (show 0 < 1/(16*t) by positivity)).const_mul C).mono'
    (poly_cont hp ht x).aestronglyMeasurable
    (Eventually.of_forall fun y => H x t y le_rfl le_rfl le_rfl)

lemma form_integrable {a : Fin n → X n → ℝ} {b : X n → ℝ} (ha : ∀ i, Integrable (a i))
    (hb : Integrable b) : Integrable fun y => form (fun i => a i y) (b y) :=
  (integrable_finsetSum _ fun i _ => (ha i).smul_const _).add (hb.smul_const _)

lemma form_integral {a : Fin n → X n → ℝ} {b : X n → ℝ} (ha : ∀ i, Integrable (a i))
    (hb : Integrable b) :
    ∫ y, form (fun i => a i y) (b y) = form (fun i => ∫ y, a i y) (∫ y, b y) := by
  unfold form
  rw [integral_add (integrable_finsetSum _ fun i _ => (ha i).smul_const _) (hb.smul_const _),
    integral_finsetSum _ fun i _ => (ha i).smul_const _, integral_smul_const]
  simp_rw [integral_smul_const]

lemma form_norm {a A : Fin n → ℝ} {b B : ℝ} (ha : ∀ i, |a i| ≤ A i) (hb : |b| ≤ B) :
    ‖form a b‖ ≤ ∑ i, A i * ‖(dx i : P n →L[ℝ] ℝ)‖ + B * ‖(dt : P n →L[ℝ] ℝ)‖ := by
  unfold form
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- The derivative of the integrand. -/
lemma shifted {g : P n → ℝ} {a : Fin n → ℝ} {b : ℝ} (w : P n) (y : X n) (v : ℝ)
    (H : HasFDerivAt g (form a b) (w.1 - y, w.2)) :
    HasFDerivAt (fun w : P n => g (w.1 - y, w.2) * v) (form (fun i => a i * v) (b * v)) w := by
  have sh : HasFDerivAt (fun w : P n => ((w.1 - y, w.2) : P n))
      (ContinuousLinearMap.id ℝ (P n)) w := by
    have e : (fun w : P n => ((w.1 - y, w.2) : P n)) = fun w => id w - ((y, 0) : P n) := by
      funext w; simp [Prod.ext_iff]
    rw [e]; exact (hasFDerivAt_id (𝕜 := ℝ) w).sub_const ((y, 0) : P n)
  have h := (HasFDerivAt.comp (f := fun w : P n => ((w.1 - y, w.2) : P n)) w H sh).mul_const v
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    form_apply, form_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- Differentiation under the integral. -/
lemma U_deriv {f : X n → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    {p : P n → ℝ} (hp : p ∈ poly n) {q : Fin n → P n → ℝ} {r : P n → ℝ}
    (hq : ∀ i, q i ∈ poly n) (hr : r ∈ poly n)
    (H : ∀ z : P n, 0 < z.2 →
        HasFDerivAt (fun z => p z * G z) (form (fun i => q i z * G z) (r z * G z)) z)
    (z : P n) (hz : 0 < z.2) :
    HasFDerivAt (U f p) (form (fun i => U f (q i) z) (U f r z)) z := by
  obtain ⟨R, hR, zR⟩ : ∃ R, 0 ≤ R ∧ ‖z.1‖ < R := ⟨‖z.1‖ + 1, by positivity, by linarith⟩
  obtain ⟨a, ha, az⟩ : ∃ a, 0 < a ∧ a < z.2 := exists_between hz
  obtain ⟨b, zb⟩ : ∃ b, z.2 < b := exists_gt _
  have hb : 0 < b := hz.trans zb
  obtain ⟨c, hc, ec⟩ : ∃ c, 0 < c ∧ c = 1/(16*b) := ⟨_, by positivity, rfl⟩
  have bd {g : P n → ℝ} (hg : g ∈ poly n) : ∃ C, ∀ (w : P n) (y : X n),
      ‖w.1‖ < R → a < w.2 → w.2 < b →
      |g (w.1 - y, w.2) * G (w.1 - y, w.2) * f y| ≤ C * M * major c y := by
    obtain ⟨C, hC, h⟩ := dom hg hR ha hb
    refine ⟨C, fun w y h1 h2 h3 => ?_⟩
    have h := h w.1 w.2 y h1.le h2.le h3.le
    rw [← ec] at h
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul h (hM y) (abs_nonneg _) ((abs_nonneg _).trans h)
  choose C Hq using fun i => bd (hq i)
  obtain ⟨C', Hr⟩ := bd hr
  let s : Set (P n) := {w | ‖w.1‖ < R ∧ a < w.2 ∧ w.2 < b}
  have hs : s ∈ 𝓝 z := by
    have o : IsOpen s := (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    exact o.mem_nhds ⟨zR, az, zb⟩
  have i1 (i) := U_int hf hM (hq i) hz z.1
  have i2 := U_int hf hM hr hz z.1
  have eq := form_integral i1 i2
  have fi := form_integrable i1 i2
  unfold U
  rw [← eq]
  have bi : Integrable fun y : X n => ∑ i, C i * M * major c y * ‖(dx i : P n →L[ℝ] ℝ)‖ +
      C' * M * major c y * ‖(dt : P n →L[ℝ] ℝ)‖ :=
    (integrable_finsetSum _ fun i _ => ((major_int hc).const_mul _).mul_const _).add
      (((major_int hc).const_mul _).mul_const _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun w y =>
    p (w.1 - y, w.2) * G (w.1 - y, w.2) * f y)
    (F' := fun w y => form (fun i => q i (w.1 - y, w.2) * G (w.1 - y, w.2) * f y)
      (r (w.1 - y, w.2) * G (w.1 - y, w.2) * f y)) hs ?_
    (U_int hf hM hp hz z.1) fi.aestronglyMeasurable
    (Eventually.of_forall fun y w hw => form_norm (fun i => Hq i w y hw.1 hw.2.1 hw.2.2)
      (Hr w y hw.1 hw.2.1 hw.2.2)) bi
    (Eventually.of_forall fun y w hw => shifted (g := fun z => p z * G z) w y (f y)
      (H (w.1 - y, w.2) (ha.trans hw.2.1)))
  filter_upwards [hs] with w hw
  exact (U_int hf hM hp (ha.trans hw.2.1) w.1).aestronglyMeasurable

/-- ana.pde.heat-kernel.proof, step 2: derivatives of all orders. -/
theorem smooth {f : X n → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (m : ℕ) :
    ∀ {p : P n → ℝ}, p ∈ poly n → ContDiffOn ℝ m (U f p) {z | 0 < z.2} := by
  have o : IsOpen {z : P n | 0 < z.2} := isOpen_lt continuous_const continuous_snd
  induction m with
  | zero =>
    intro p hp
    obtain ⟨q, r, hq, hr, H⟩ := step hp
    exact contDiffOn_zero.mpr fun z hz =>
      (U_deriv hf hM hp hq hr H z hz).continuousAt.continuousWithinAt
  | succ m ih =>
    intro p hp
    obtain ⟨q, r, hq, hr, H⟩ := step hp
    have D := U_deriv hf hM hp hq hr H
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen o).mpr
      ⟨fun z hz => (D z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have c : ContDiffOn ℝ m (fun z => form (fun i => U f (q i) z) (U f r z)) {z | 0 < z.2} := by
      unfold form
      exact (ContDiffOn.sum fun i _ => (ih (hq i)).smul contDiffOn_const).add
        ((ih hr).smul contDiffOn_const)
    exact c.congr fun z hz => (D z hz).fderiv

end
end Arche.Lessons.Pde.HeatSmooth
