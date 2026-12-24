import Mathlib

/-! nt.explicit.riemann-hypothesis.proof, Steps 2 and 3: from `ψ` to `π` and back. -/

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Real Chebyshev
noncomputable section
namespace Arche.Lessons.ExplicitFormula.PartialSums

/-- The number of the primes `p ≤ x`. -/
def primes (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- The logarithmic integral from `2`. -/
def li (x : ℝ) : ℝ := ∫ u in (2 : ℝ)..x, 1 / Real.log u

variable {x : ℝ}

/-- Partial summation: write `φ(n) = φ(x) - ∫_n^x φ'`, multiply by `c n` and add. -/
lemma partialSum (hx : 2 ≤ x) (c : ℕ → ℝ) {φ φ' : ℝ → ℝ}
    (d : ∀ u, 2 ≤ u → HasDerivAt φ (φ' u) u) (k : ContinuousOn φ' (Ici 2)) :
    IntervalIntegrable (fun u => (∑ n ∈ Finset.Icc 2 ⌊u⌋₊, c n) * φ' u) volume 2 x ∧
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, c n * φ n = (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, c n) * φ x -
      ∫ u in (2 : ℝ)..x, (∑ n ∈ Finset.Icc 2 ⌊u⌋₊, c n) * φ' u := by
  have ii : IntervalIntegrable φ' volume 2 x := ContinuousOn.intervalIntegrable
    (k.mono (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self))
  let G := fun (n : ℕ) (u : ℝ) => c n * (Ici (n : ℝ)).indicator φ' u
  have Gi (n : ℕ) : IntervalIntegrable (G n) volume 2 x := by
    rw [intervalIntegrable_iff] at ii ⊢
    exact (Integrable.indicator ii measurableSet_Ici).const_mul _
  have e : EqOn (fun u => ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, G n u)
      (fun u => (∑ n ∈ Finset.Icc 2 ⌊u⌋₊, c n) * φ' u) (uIcc 2 x) := by
    intro u hu
    rw [uIcc_of_le hx] at hu
    have s : Finset.Icc 2 ⌊u⌋₊ = (Finset.Icc 2 ⌊x⌋₊).filter fun n : ℕ => (n : ℝ) ≤ u := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (by linarith [hu.1] : 0 ≤ u),
        Nat.le_floor_iff (by linarith : 0 ≤ x)]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans hu.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    simp only [G]
    rw [s, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : (n : ℝ) ≤ u
    · rw [indicator_of_mem (show u ∈ Ici (n : ℝ) from h), ite_eq_left h]
    · rw [indicator_of_notMem (show u ∉ Ici (n : ℝ) from h), ite_eq_right h, mul_zero]
  have S : IntervalIntegrable (fun u => ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, G n u) volume 2 x := by
    have := IntervalIntegrable.sum (Finset.Icc 2 ⌊x⌋₊) (fun n _ => Gi n)
    convert! this using 1
    ext u; simp
  refine ⟨S.congr (e.mono uIoc_subset_uIcc), ?_⟩
  rw [← integral_congr e, integral_finsetSum fun n _ => Gi n, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h2, hn⟩ := Finset.mem_Icc.mp hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hn
  have tail : ∫ u in (2 : ℝ)..x, (Ici (n : ℝ)).indicator φ' u = φ x - φ n := by
    have i2 : IntervalIntegrable φ' volume n x := ContinuousOn.intervalIntegrable
      (k.mono (by rw [uIcc_of_le hn]; exact fun u hu => h2.trans hu.1))
    rw [integral_of_le hx, setIntegral_indicator measurableSet_Ici,
      ← integral_eq_sub_of_hasDerivAt (fun u hu => d u (by
        rw [uIcc_of_le hn] at hu; exact h2.trans hu.1)) i2, integral_of_le hn]
    refine setIntegral_congr_set ?_
    have : Ioc (n : ℝ) x = Ioc 2 x ∩ Ioi (n : ℝ) := by rw [Ioc_inter_Ioi, max_eq_right h2]
    rw [this]
    filter_upwards [Ioi_ae_eq_Ici (a := (n : ℝ)) (μ := volume)] with u hu
    exact and_congr_right fun _ => hu.symm
  simp only [G]
  rw [intervalIntegral.integral_const_mul, tail]; ring

lemma thetaSum (x : ℝ) : θ x = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, if n.Prime then Real.log n else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun n h => by simp at h ⊢; omega) fun n h1 h2 => ?_
  exact ite_eq_right fun p => h2 (by simp at h1 ⊢; exact ⟨p.two_le, h1⟩)

lemma primesSum (x : ℝ) : primes x = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, if n.Prime then (1 : ℝ) else 0 := by
  rw [primes, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Finset.card_filter]
  push_cast
  symm
  refine Finset.sum_subset (fun n h => by simp at h ⊢; omega) fun n h1 h2 => ?_
  exact ite_eq_right fun p => h2 (by simp at h1 ⊢; exact ⟨p.two_le, by omega⟩)

lemma logPos {u : ℝ} (hu : 2 ≤ u) : 69/100 < Real.log u :=
  (by linarith [Real.log_two_gt_d9] : (69/100 : ℝ) < Real.log 2).trans_le
    (Real.log_le_log two_pos hu)

lemma logNe {u : ℝ} (hu : 2 ≤ u) : Real.log u ≠ 0 := by
  have := logPos hu
  linarith

lemma logCont : ContinuousOn Real.log (Ici 2) :=
  Real.continuousOn_log.mono fun u hu => by
    have : (2 : ℝ) ≤ u := hu
    simp; linarith

lemma dInvLog {u : ℝ} (hu : 2 ≤ u) :
    HasDerivAt (fun u => 1 / Real.log u) (-(1 / (u * Real.log u ^ 2))) u := by
  have l := logPos hu
  have := (Real.hasDerivAt_log (by linarith : u ≠ 0)).inv (by linarith : Real.log u ≠ 0)
  have e : (fun u => 1 / Real.log u) = Real.log⁻¹ := by ext u; simp
  rw [e]
  convert! this using 1
  field_simp

lemma cInvLog : ContinuousOn (fun u : ℝ => 1 / (u * Real.log u ^ 2)) (Ici 2) := by
  refine continuousOn_const.div (continuousOn_id.mul (logCont.pow 2)) fun u hu => ?_
  have := logPos hu
  have : (2 : ℝ) ≤ u := hu
  exact mul_ne_zero (ne_of_gt (by change 0 < u; linarith)) (pow_ne_zero 2 (logNe hu))

lemma onI {f : ℝ → ℝ} (hx : 2 ≤ x) (h : ContinuousOn f (Ici 2)) :
    IntervalIntegrable f volume 2 x :=
  ContinuousOn.intervalIntegrable (h.mono (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self))

/-- The first equation of Step 2. -/
lemma primesTheta (hx : 2 ≤ x) :
    IntervalIntegrable (fun u => θ u / (u * Real.log u ^ 2)) volume 2 x ∧
    primes x = θ x / Real.log x + ∫ u in (2 : ℝ)..x, θ u / (u * Real.log u ^ 2) := by
  obtain ⟨a, b⟩ := partialSum hx (fun n => if n.Prime then Real.log n else 0)
    (φ := fun u => 1 / Real.log u) (φ' := fun u => -(1 / (u * Real.log u ^ 2)))
    (fun u hu => dInvLog hu) cInvLog.neg
  simp only [← thetaSum] at a b
  have e : (fun u : ℝ => θ u * -(1 / (u * Real.log u ^ 2))) =
      fun u => -(θ u / (u * Real.log u ^ 2)) := by ext u; ring
  rw [e] at a b
  refine ⟨by have := a.neg; convert! this using 1; ext u; simp, ?_⟩
  rw [intervalIntegral.integral_neg] at b
  have : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (if n.Prime then Real.log n else 0) * (1 / Real.log n) =
      primes x := by
    rw [primesSum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := logPos (u := n) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    split_ifs
    · field_simp
    · simp
  rw [← this, b]; ring

/-- The first equation of Step 3. -/
lemma thetaPrimes (hx : 2 ≤ x) :
    IntervalIntegrable (fun u => primes u / u) volume 2 x ∧
    θ x = primes x * Real.log x - ∫ u in (2 : ℝ)..x, primes u / u := by
  obtain ⟨a, b⟩ := partialSum hx (fun n => if n.Prime then (1 : ℝ) else 0)
    (φ := Real.log) (φ' := fun u => u⁻¹)
    (fun u hu => Real.hasDerivAt_log (by linarith)) (continuousOn_id.inv₀ fun u hu => by
      have : (2 : ℝ) ≤ u := hu
      simp only [id]; linarith)
  simp only [← primesSum, ← div_eq_mul_inv] at a b
  refine ⟨a, ?_⟩
  rw [← b, thetaSum]
  exact Finset.sum_congr rfl fun n _ => by split_ifs <;> simp

lemma invLogCont : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Ici 2) :=
  continuousOn_const.div logCont fun _ hu => logNe hu

/-- The second equation of Step 2, an integration by parts. -/
lemma liParts (hx : 2 ≤ x) :
    IntervalIntegrable (fun u : ℝ => 1 / Real.log u ^ 2) volume 2 x ∧
    li x = x / Real.log x - 2 / Real.log 2 + ∫ u in (2 : ℝ)..x, 1 / Real.log u ^ 2 := by
  have i1 := onI hx invLogCont
  have i2 : IntervalIntegrable (fun u : ℝ => 1 / Real.log u ^ 2) volume 2 x := onI hx
    (continuousOn_const.div (logCont.pow 2) fun _ hu =>
      pow_ne_zero 2 (logNe hu))
  refine ⟨i2, ?_⟩
  have := integral_eq_sub_of_hasDerivAt (a := 2) (b := x) (f := fun u : ℝ => u * (1 / Real.log u))
    (f' := fun u => 1 / Real.log u - 1 / Real.log u ^ 2) (fun u hu => by
      rw [uIcc_of_le hx] at hu
      have l := logPos hu.1
      have u0 : (0 : ℝ) < u := by linarith [hu.1]
      have := (hasDerivAt_id u).mul (dInvLog hu.1)
      convert! this using 1
      simp only [id]; field_simp; ring) (i1.sub i2)
  rw [integral_sub i1 i2] at this
  rw [li]
  simp only [mul_one_div] at this
  linarith

lemma liDeriv {u : ℝ} (hu : 2 ≤ u) : HasDerivAt li (1 / Real.log u) u := by
  have m : Measurable fun v : ℝ => 1 / Real.log v := measurable_const.div Real.measurable_log
  exact integral_hasDerivAt_right (onI hu invLogCont) m.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_const.div (Real.continuousAt_log (by linarith)) (logNe hu))

/-- The second equation of Step 3. -/
lemma liLog (hx : 2 ≤ x) : IntervalIntegrable (fun u : ℝ => li u / u) volume 2 x ∧
    x - 2 = li x * Real.log x - ∫ u in (2 : ℝ)..x, li u / u := by
  have i : IntervalIntegrable (fun u : ℝ => li u / u) volume 2 x := onI hx
    (ContinuousOn.div (fun u hu => (liDeriv hu).continuousAt.continuousWithinAt) continuousOn_id
      fun u hu => by have : (2 : ℝ) ≤ u := hu; exact ne_of_gt (by change 0 < u; linarith))
  refine ⟨i, ?_⟩
  have := integral_eq_sub_of_hasDerivAt (a := 2) (b := x) (f := fun u : ℝ => li u * Real.log u)
    (f' := fun u => 1 + li u / u) (fun u hu => by
      rw [uIcc_of_le hx] at hu
      have l := logPos hu.1
      have := (liDeriv hu.1).mul (Real.hasDerivAt_log (by linarith [hu.1] : u ≠ 0))
      convert! this using 1
      field_simp) (intervalIntegrable_const.add i)
  rw [integral_add intervalIntegrable_const i, intervalIntegral.integral_const] at this
  have z : li 2 = 0 := by simp [li]
  rw [z] at this
  simp at this
  linarith

/-- `0 ≤ ψ(x) - ϑ(x) ≤ √x ln x`: only the primes up to `√x` contribute, each at most `ln x`. -/
lemma psiTheta (hx : 2 ≤ x) : 0 ≤ ψ x - θ x ∧ ψ x - θ x ≤ √x * Real.log x := by
  have x0 : 0 ≤ x := by linarith
  let n := ⌊x⌋₊
  have n2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have nx : (n : ℝ) ≤ x := Nat.floor_le x0
  have e : ψ x - θ x = ∑ p ∈ Nat.primesLE n, ((p.log n : ℝ) - 1) * Real.log p := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_sum_mul_log_prime,
      Chebyshev.theta_eq_sum_primesLE, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have basic {p : ℕ} (hp : p ∈ Nat.primesLE n) : p.Prime ∧ p ≤ n ∧ 1 ≤ p.log n := by
    have := Nat.mem_primesLE.mp hp
    exact ⟨this.2, this.1, Nat.log_pos this.2.one_lt this.1⟩
  rw [e]
  refine ⟨Finset.sum_nonneg fun p hp => mul_nonneg ?_ (Real.log_natCast_nonneg _), ?_⟩
  · have := (basic hp).2.2
    have : (1 : ℝ) ≤ p.log n := by exact_mod_cast this
    linarith
  have r : ∑ p ∈ Nat.primesLE n, ((p.log n : ℝ) - 1) * Real.log p =
      ∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ => (p : ℝ) ≤ √x),
        ((p.log n : ℝ) - 1) * Real.log p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs with h
    · rfl
    · obtain ⟨h1, h2, h3⟩ := basic hp
      have : n < p ^ 2 := by
        have : x < (p : ℝ) ^ 2 := (Real.sqrt_lt' (by exact_mod_cast h1.pos)).mp (not_le.mp h)
        exact_mod_cast nx.trans_lt this
      have : p.log n < 2 := Nat.log_lt_of_lt_pow (by omega) this
      have : p.log n = 1 := by omega
      rw [this]; simp
  rw [r]
  have t : ∀ p ∈ (Nat.primesLE n).filter (fun p : ℕ => (p : ℝ) ≤ √x),
      ((p.log n : ℝ) - 1) * Real.log p ≤ Real.log x := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := basic (Finset.mem_filter.mp hp).1
    have a : ((p.log n : ℝ)) * Real.log p ≤ Real.log x := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by exact_mod_cast pow_pos h1.pos _) (le_trans ?_ nx)
      exact_mod_cast Nat.pow_log_le_self p (by omega)
    linarith [Real.log_natCast_nonneg p]
  refine (Finset.sum_le_card_nsmul _ _ _ t).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith [logPos hx])
  have c : ((Nat.primesLE n).filter fun p : ℕ => (p : ℝ) ≤ √x) ⊆ Finset.Icc 1 ⌊√x⌋₊ := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(basic h1).1.pos, Nat.le_floor h2⟩
  have := Finset.card_le_card c
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))

/-- `∫_2^x du/√u ≤ 2√x`. -/
lemma sqrtInt (hx : 2 ≤ x) : IntervalIntegrable (fun u : ℝ => 1 / √u) volume 2 x ∧
    ∫ u in (2 : ℝ)..x, 1 / √u ≤ 2 * √x := by
  have i : IntervalIntegrable (fun u : ℝ => 1 / √u) volume 2 x := onI hx
    (continuousOn_const.div Real.continuous_sqrt.continuousOn fun u hu => by
      have : (2 : ℝ) ≤ u := hu
      positivity)
  refine ⟨i, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt (f := fun u => 2 * √u) (fun u hu => by
    rw [uIcc_of_le hx] at hu
    have u0 : u ≠ 0 := by linarith [hu.1]
    have := (Real.hasDerivAt_sqrt u0).const_mul 2
    convert! this using 1
    ring) i]
  linarith [Real.sqrt_nonneg 2]

lemma sqrtBig (hx : 2 ≤ x) : 1 ≤ √x := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)

/-- Step 2. -/
theorem psiToPrimes (h : ∃ C : ℝ, ∀ x, 2 ≤ x → |ψ x - x| ≤ C * √x * Real.log x ^ 2) :
    ∃ C : ℝ, ∀ x, 2 ≤ x → |primes x - li x| ≤ C * √x * Real.log x := by
  obtain ⟨C, hC⟩ := h
  have C0 : 0 ≤ C := by
    by_contra k
    have := (abs_nonneg _).trans (hC 2 le_rfl)
    have l := logPos le_rfl
    have : 0 < √2 * Real.log 2 ^ 2 := by positivity
    nlinarith
  let D := C + 2
  have R (x : ℝ) (hx : 2 ≤ x) : |θ x - x| ≤ D * √x * Real.log x ^ 2 := by
    obtain ⟨a, b⟩ := psiTheta hx
    have l := logPos hx
    have s := sqrtBig hx
    have : √x * Real.log x ≤ 2 * √x * Real.log x ^ 2 := by
      have : Real.log x ≤ 2 * Real.log x ^ 2 := by nlinarith
      nlinarith
    have t := abs_sub_le (θ x) (ψ x) x
    rw [abs_sub_comm (θ x) (ψ x), abs_of_nonneg a] at t
    have := hC x hx
    simp only [D]
    linarith
  refine ⟨5 * D + 6, fun x hx => ?_⟩
  have D0 : 0 ≤ D := by positivity
  have l := logPos hx
  have s := sqrtBig hx
  have l2 := logPos (le_refl (2 : ℝ))
  obtain ⟨i1, e1⟩ := primesTheta hx
  obtain ⟨i2, e2⟩ := liParts hx
  have e : primes x - li x = (θ x - x) / Real.log x + 2 / Real.log 2 +
      ∫ u in (2 : ℝ)..x, (θ u / (u * Real.log u ^ 2) - 1 / Real.log u ^ 2) := by
    rw [integral_sub i1 i2, e1, e2]; ring
  have b1 : |(θ x - x) / Real.log x| ≤ D * √x * Real.log x := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.log x), div_le_iff₀ (by linarith)]
    linarith [R x hx]
  have b2 : |2 / Real.log 2| ≤ 6 * √x * Real.log x := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]
    have : 69/100 ≤ √x * Real.log x := by nlinarith
    nlinarith
  have b3 : |∫ u in (2 : ℝ)..x, (θ u / (u * Real.log u ^ 2) - 1 / Real.log u ^ 2)| ≤
      D * (2 * √x) := by
    obtain ⟨i3, e3⟩ := sqrtInt hx
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hx (.of_forall fun u hu => ?_) (i3.const_mul D)).trans ?_
    · have u2 : 2 ≤ u := hu.1.le
      have u0 : 0 < u := by linarith
      have lu := logPos u2
      have := R u u2
      rw [show θ u / (u * Real.log u ^ 2) - 1 / Real.log u ^ 2 =
        (θ u - u) / (u * Real.log u ^ 2) by field_simp, norm_div, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      refine this.trans (le_of_eq ?_)
      have q := Real.mul_self_sqrt u0.le
      have q0 : 0 < √u := by positivity
      field_simp
      nlinarith
    · rw [intervalIntegral.integral_const_mul]; gcongr
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have : D * (2 * √x) ≤ 4 * D * √x * Real.log x := by
    have : 0 ≤ D * √x := by positivity
    nlinarith
  linarith

/-- Step 3, first half. -/
theorem primesToPsi (h : ∃ C : ℝ, ∀ x, 2 ≤ x → |primes x - li x| ≤ C * √x * Real.log x) :
    ∃ C : ℝ, ∀ x, 2 ≤ x → |ψ x - x| ≤ C * √x * Real.log x ^ 2 := by
  obtain ⟨C, hC⟩ := h
  have C0 : 0 ≤ C := by
    by_contra k
    have := (abs_nonneg _).trans (hC 2 le_rfl)
    have l := logPos le_rfl
    have : 0 < √2 * Real.log 2 := by positivity
    nlinarith
  refine ⟨5 * C + 8, fun x hx => ?_⟩
  have l := logPos hx
  have s := sqrtBig hx
  obtain ⟨i1, e1⟩ := thetaPrimes hx
  obtain ⟨i2, e2⟩ := liLog hx
  have e : θ x - x = (primes x - li x) * Real.log x -
      (∫ u in (2 : ℝ)..x, (primes u / u - li u / u)) - 2 := by
    rw [integral_sub i1 i2]; linarith
  have b1 : |(primes x - li x) * Real.log x| ≤ C * √x * Real.log x ^ 2 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < Real.log x)]
    have := mul_le_mul_of_nonneg_right (hC x hx) (by linarith : 0 ≤ Real.log x)
    linarith
  have b2 : |∫ u in (2 : ℝ)..x, (primes u / u - li u / u)| ≤ C * Real.log x * (2 * √x) := by
    obtain ⟨i3, e3⟩ := sqrtInt hx
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hx (.of_forall fun u hu => ?_)
      (i3.const_mul (C * Real.log x))).trans ?_
    · have u2 : 2 ≤ u := hu.1.le
      have u0 : 0 < u := by linarith
      have lu := logPos u2
      have ll := Real.log_le_log u0 hu.2
      have := hC u u2
      rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg u0.le, div_le_iff₀ u0]
      have q := Real.mul_self_sqrt u0.le
      have q0 : 0 < √u := by positivity
      calc _ ≤ C * √u * Real.log x := this.trans (by gcongr)
        _ = _ := by
          field_simp
          nlinarith
    · rw [intervalIntegral.integral_const_mul]; gcongr
  obtain ⟨a, b⟩ := psiTheta hx
  have t : |ψ x - x| ≤ |ψ x - θ x| + |θ x - x| := abs_sub_le _ _ _
  rw [abs_of_nonneg a, e] at t
  have t2 := abs_sub ((primes x - li x) * Real.log x -
      (∫ u in (2 : ℝ)..x, (primes u / u - li u / u))) 2
  have t3 := abs_sub ((primes x - li x) * Real.log x)
      (∫ u in (2 : ℝ)..x, (primes u / u - li u / u))
  rw [abs_of_pos (two_pos (α := ℝ))] at t2
  let Y := √x * Real.log x
  have Y1 : 69/100 ≤ Y := by simp only [Y]; nlinarith
  have Y2 : Y * (69/100) ≤ Y * Real.log x := mul_le_mul_of_nonneg_left l.le (by linarith)
  have : C * (Y * (69/100)) ≤ C * (Y * Real.log x) := mul_le_mul_of_nonneg_left Y2 C0
  have c0 : 0 ≤ C * (Y * Real.log x) := le_trans (by positivity) this
  have g : (5 * C + 8) * √x * Real.log x ^ 2 = 5 * (C * (Y * Real.log x)) + 8 * (Y * Real.log x) := by
    simp only [Y]; ring
  have g1 : C * √x * Real.log x ^ 2 = C * (Y * Real.log x) := by simp only [Y]; ring
  have g2 : C * Real.log x * (2 * √x) = 2 * (C * Y) := by simp only [Y]; ring
  have g3 : √x * Real.log x = Y := rfl
  rw [g]; rw [g1] at b1; rw [g2] at b2; rw [g3] at b
  linarith

end Arche.Lessons.ExplicitFormula.PartialSums
