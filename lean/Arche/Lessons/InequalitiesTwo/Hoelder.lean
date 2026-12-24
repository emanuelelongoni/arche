import Arche.Lessons.InequalitiesTwo.PowerMeans

namespace Arche.Lessons.InequalitiesTwo.Hoelder
open Real MeasureTheory Filter

variable {p q : ℝ}

/-- Step 1: the comparison of the exponents `0` and `1` for two numbers, with its equality case. -/
theorem two (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s^(1/p) * t^(1/q) ≤ s/p + t/q ∧ (s^(1/p) * t^(1/q) = s/p + t/q ↔ s = t) := by
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  have edge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a/p + b/q ∧ (0 = a/p + b/q → a = b) := by
    have x := div_nonneg ha P.le
    have y := div_nonneg hb Q.le
    refine ⟨add_nonneg x y, fun e => ?_⟩
    have a0 := (div_eq_zero_iff.mp (show a/p = 0 by linarith)).resolve_right P.ne'
    have b0 := (div_eq_zero_iff.mp (show b/q = 0 by linarith)).resolve_right Q.ne'
    rw [a0, b0]
  have p0 : (1/p) ≠ 0 := (one_div_pos.mpr P).ne'
  have q0 : (1/q) ≠ 0 := (one_div_pos.mpr Q).ne'
  rcases hs.eq_or_lt with rfl | S
  · rw [zero_rpow p0, zero_mul]
    exact ⟨(edge 0 t le_rfl ht).1, (edge 0 t le_rfl ht).2, by rintro rfl; simp⟩
  rcases ht.eq_or_lt with rfl | T
  · rw [zero_rpow q0, mul_zero]
    exact ⟨(edge s 0 hs le_rfl).1, (edge s 0 hs le_rfl).2, by rintro rfl; simp⟩
  have m := (PowerMeans.power_means (w := ![1/p, 1/q]) (x := ![s, t])
    (by simp [Fin.forall_fin_two, P, Q]) (by simpa [Fin.sum_univ_two] using h)
    (by simp [Fin.forall_fin_two, S, T])).1 0 1 one_pos
  rw [PowerMeans.M_zero, PowerMeans.M_ne one_ne_zero] at m
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    rpow_one, div_one, Fin.forall_fin_two] at m
  rw [show s/p + t/q = 1/p*s + 1/q*t by ring]
  exact ⟨m.1, m.2.trans ⟨fun e => e.1.2, fun e => ⟨⟨trivial, e⟩, e.symm, trivial⟩⟩⟩

/-- Step 1 for the values of two functions. -/
lemma values (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a^p/p + b^q/q ∧ (a * b = a^p/p + b^q/q ↔ a^p = b^q) := by
  have e := two hp hq h (rpow_nonneg ha p) (rpow_nonneg hb q)
  rwa [one_div, one_div, rpow_rpow_inv ha (by linarith), rpow_rpow_inv hb (by linarith)] at e

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- The product is integrable, because it lies below `f^p/p + g^q/q`. -/
lemma integrable_mul (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    (mf : AEMeasurable f μ) (mg : AEMeasurable g μ) (f0 : 0 ≤ᵐ[μ] f) (g0 : 0 ≤ᵐ[μ] g)
    (hf : Integrable (fun x => f x ^ p) μ) (hg : Integrable (fun x => g x ^ q) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine ((hf.div_const p).add (hg.div_const q)).mono' (mf.mul mg).aestronglyMeasurable ?_
  filter_upwards [f0, g0] with x a b
  rw [norm_of_nonneg (mul_nonneg a b)]
  exact (values hp hq h a b).1

lemma ae_zero (P : 0 < p) (f0 : 0 ≤ᵐ[μ] f) (hf : Integrable (fun x => f x ^ p) μ)
    (z : ∫ x, f x ^ p ∂μ = 0) : f =ᵐ[μ] 0 := by
  have e := (integral_eq_zero_iff_of_nonneg_ae
    (by filter_upwards [f0] with x a using rpow_nonneg a p) hf).mp z
  filter_upwards [e, f0] with x a b
  exact (rpow_eq_zero b P.ne').mp a

/-- Step 3: both norms are one. -/
lemma unit (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    (mf : AEMeasurable f μ) (mg : AEMeasurable g μ) (f0 : 0 ≤ᵐ[μ] f) (g0 : 0 ≤ᵐ[μ] g)
    (hf : Integrable (fun x => f x ^ p) μ) (hg : Integrable (fun x => g x ^ q) μ)
    (F : ∫ x, f x ^ p ∂μ = 1) (G : ∫ x, g x ^ q ∂μ = 1) :
    ∫ x, f x * g x ∂μ ≤ 1 ∧
    (∫ x, f x * g x ∂μ = 1 ↔ (fun x => f x ^ p) =ᵐ[μ] fun x => g x ^ q) := by
  have fg := integrable_mul hp hq h mf mg f0 g0 hf hg
  have sm : Integrable (fun x => f x ^ p / p + g x ^ q / q) μ :=
    (hf.div_const p).add (hg.div_const q)
  let d := fun x => (f x ^ p / p + g x ^ q / q) - f x * g x
  have di : Integrable d μ := sm.sub fg
  have d0 : 0 ≤ᵐ[μ] d := by
    filter_upwards [f0, g0] with x a b
    exact sub_nonneg.mpr (values hp hq h a b).1
  have e : ∫ x, d x ∂μ = 1 - ∫ x, f x * g x ∂μ := by
    simp only [d]
    rw [integral_sub sm fg, integral_add (hf.div_const p) (hg.div_const q), integral_div,
      integral_div, F, G, h]
  refine ⟨by linarith [integral_nonneg_of_ae d0], ?_⟩
  have z := integral_eq_zero_iff_of_nonneg_ae d0 di
  rw [e, sub_eq_zero, eq_comm] at z
  rw [z]
  constructor
  · intro k
    filter_upwards [k, f0, g0] with x k a b
    exact (values hp hq h a b).2.mp (sub_eq_zero.mp k).symm
  · intro k
    filter_upwards [k, f0, g0] with x k a b
    exact sub_eq_zero.mpr ((values hp hq h a b).2.mpr k).symm

/-- The remark after the statement, and step 2: one of the integrals is zero. -/
theorem degenerate (hp : 1 < p) (hq : 1 < q)
    (f0 : 0 ≤ᵐ[μ] f) (g0 : 0 ≤ᵐ[μ] g)
    (hf : Integrable (fun x => f x ^ p) μ) (hg : Integrable (fun x => g x ^ q) μ)
    (z : ∫ x, f x ^ p ∂μ = 0 ∨ ∫ x, g x ^ q ∂μ = 0) :
    (f =ᵐ[μ] 0 ∨ g =ᵐ[μ] 0) ∧ ∫ x, f x * g x ∂μ = 0 ∧
    (∫ x, f x ^ p ∂μ)^(1/p) * (∫ x, g x ^ q ∂μ)^(1/q) = 0 ∧
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ¬(α = 0 ∧ β = 0) ∧
      (fun x => α * f x ^ p) =ᵐ[μ] fun x => β * g x ^ q := by
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  rcases z with z | z
  · have k := ae_zero P f0 hf z
    refine ⟨Or.inl k, ?_, ?_, 1, 0, zero_le_one, le_rfl, by simp, ?_⟩
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [k] with x e; simp [e]
    · rw [z, zero_rpow (one_div_pos.mpr P).ne', zero_mul]
    · filter_upwards [k] with x e; simp [e, zero_rpow P.ne']
  · have k := ae_zero Q g0 hg z
    refine ⟨Or.inr k, ?_, ?_, 0, 1, le_rfl, zero_le_one, by simp, ?_⟩
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [k] with x e; simp [e]
    · rw [z, zero_rpow (one_div_pos.mpr Q).ne', mul_zero]
    · filter_upwards [k] with x e; simp [e, zero_rpow Q.ne']

/-- Step 4: scaling. -/
lemma scaled (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    (mf : AEMeasurable f μ) (mg : AEMeasurable g μ) (f0 : 0 ≤ᵐ[μ] f) (g0 : 0 ≤ᵐ[μ] g)
    (hf : Integrable (fun x => f x ^ p) μ) (hg : Integrable (fun x => g x ^ q) μ)
    {A B : ℝ} (eA : ∫ x, f x ^ p ∂μ = A) (eB : ∫ x, g x ^ q ∂μ = B) (hA : 0 < A) (hB : 0 < B) :
    ∫ x, f x * g x ∂μ ≤ A^(1/p) * B^(1/q) ∧
    (∫ x, f x * g x ∂μ = A^(1/p) * B^(1/q) ↔
      (fun x => f x ^ p / A) =ᵐ[μ] fun x => g x ^ q / B) := by
  have scale {r C a : ℝ} (hr : 1 < r) (hC : 0 < C) (ha : 0 ≤ a) :
      (a / C^(1/r))^r = a^r / C := by
    rw [div_rpow ha (rpow_nonneg hC.le _), one_div, rpow_inv_rpow hC.le (by linarith)]
  have a := rpow_pos_of_pos hA (1/p)
  have b := rpow_pos_of_pos hB (1/q)
  have ef : (fun x => (f x / A^(1/p))^p) =ᵐ[μ] fun x => f x ^ p / A := by
    filter_upwards [f0] with x k using scale hp hA k
  have eg : (fun x => (g x / B^(1/q))^q) =ᵐ[μ] fun x => g x ^ q / B := by
    filter_upwards [g0] with x k using scale hq hB k
  have u := unit (f := fun x => f x / A^(1/p)) (g := fun x => g x / B^(1/q)) (μ := μ) hp hq h
    (mf.div_const _) (mg.div_const _)
    (by filter_upwards [f0] with x k using div_nonneg k a.le)
    (by filter_upwards [g0] with x k using div_nonneg k b.le)
    ((hf.div_const A).congr ef.symm) ((hg.div_const B).congr eg.symm)
    (by rw [integral_congr_ae ef, integral_div, eA, div_self hA.ne'])
    (by rw [integral_congr_ae eg, integral_div, eB, div_self hB.ne'])
  simp_rw [div_mul_div_comm] at u
  rw [integral_div, div_le_one (mul_pos a b), div_eq_one_iff_eq (mul_pos a b).ne'] at u
  exact ⟨u.1, u.2.trans ⟨fun k => ef.symm.trans (k.trans eg), fun k => ef.trans (k.trans eg.symm)⟩⟩

/-- ana.inequalities-two.hoelder.proof. The product is integrable, the inequality holds, and the
condition for equality is necessary and sufficient. -/
theorem hoelder (hp : 1 < p) (hq : 1 < q) (h : 1/p + 1/q = 1)
    (mf : AEMeasurable f μ) (mg : AEMeasurable g μ) (f0 : 0 ≤ᵐ[μ] f) (g0 : 0 ≤ᵐ[μ] g)
    (hf : Integrable (fun x => f x ^ p) μ) (hg : Integrable (fun x => g x ^ q) μ) :
    Integrable (fun x => f x * g x) μ ∧
    ∫ x, f x * g x ∂μ ≤ (∫ x, f x ^ p ∂μ)^(1/p) * (∫ x, g x ^ q ∂μ)^(1/q) ∧
    (∫ x, f x * g x ∂μ = (∫ x, f x ^ p ∂μ)^(1/p) * (∫ x, g x ^ q ∂μ)^(1/q) ↔
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ¬(α = 0 ∧ β = 0) ∧
        (fun x => α * f x ^ p) =ᵐ[μ] fun x => β * g x ^ q) := by
  refine ⟨integrable_mul hp hq h mf mg f0 g0 hf hg, ?_⟩
  have A0 : 0 ≤ ∫ x, f x ^ p ∂μ :=
    integral_nonneg_of_ae (by filter_upwards [f0] with x a using rpow_nonneg a p)
  have B0 : 0 ≤ ∫ x, g x ^ q ∂μ :=
    integral_nonneg_of_ae (by filter_upwards [g0] with x a using rpow_nonneg a q)
  by_cases z : ∫ x, f x ^ p ∂μ = 0 ∨ ∫ x, g x ^ q ∂μ = 0
  · obtain ⟨-, l, r, e⟩ := degenerate hp hq f0 g0 hf hg z
    rw [l, r]
    exact ⟨le_rfl, iff_of_true rfl e⟩
  obtain ⟨zA, zB⟩ := not_or.mp z
  have hA := A0.lt_of_ne' zA
  have hB := B0.lt_of_ne' zB
  obtain ⟨le, eq⟩ := scaled hp hq h mf mg f0 g0 hf hg rfl rfl hA hB
  refine ⟨le, eq.trans ⟨fun k => ?_, ?_⟩⟩
  · refine ⟨1 / ∫ x, f x ^ p ∂μ, 1 / ∫ x, g x ^ q ∂μ, (one_div_pos.mpr hA).le,
      (one_div_pos.mpr hB).le, fun c => (one_div_pos.mpr hA).ne' c.1, ?_⟩
    filter_upwards [k] with x k
    rw [one_div_mul_eq_div, one_div_mul_eq_div, k]
  · rintro ⟨α, β, α0, β0, ne, k⟩
    have i := integral_congr_ae k
    rw [integral_const_mul, integral_const_mul] at i
    have αp : 0 < α := by
      refine α0.lt_of_ne' fun e => ne ⟨e, ?_⟩
      rw [e, zero_mul] at i
      exact (mul_eq_zero.mp i.symm).resolve_right zB
    filter_upwards [k] with x k
    rw [div_eq_div_iff zA zB]
    apply mul_left_cancel₀ αp.ne'
    calc
      _ = (α * f x ^ p) * ∫ x, g x ^ q ∂μ := by ring
      _ = g x ^ q * (β * ∫ x, g x ^ q ∂μ) := by rw [k]; ring
      _ = _ := by rw [← i]; ring

end Arche.Lessons.InequalitiesTwo.Hoelder
