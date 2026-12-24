import Arche.Lessons.Univalent.Defs
import Arche.Lessons.ComplexAnalysis.Schwarz
import Arche.Lessons.Conformal.Star
import Arche.Lessons.Conformal.Injective

/-! ana.univalent.operations: new members of the class `S` from old ones. -/

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.Univalent.Operations

open Arche.Lessons.Univalent.Defs Arche.Lessons.ComplexAnalysis

variable {f : ℂ → ℂ} {z w c a : ℂ}

/-- An injective function on the disc has no critical point. -/
lemma deriv_ne (h : S f) (hz : z ∈ D) : deriv f z ≠ 0 :=
  (Conformal.Injective.injective open_D h.diff h.inj).1 z hz

/-- Step 1. Replace `z` by `μ z` and divide by `μ`. -/
lemma dilate (h : S f) {μ : ℂ} (ne : μ ≠ 0) (le : ‖μ‖ ≤ 1) :
    S (fun z => μ⁻¹ * f (μ * z)) ∧
      ∀ n, coeff (fun z => μ⁻¹ * f (μ * z)) n = μ^(n-1) * coeff f n := by
  have maps : MapsTo (fun z => μ * z) D D := fun z hz => mul_mem_D le hz
  have C (n : ℕ) : coeff (fun z => μ⁻¹ * f (μ * z)) n = μ^(n-1) * coeff f n := by
    refine coeff_unique (b := fun n => μ^(n-1) * coeff f n) one_pos (fun z hz => ?_) n
    refine ((hasSum h.diff (maps hz)).mul_left μ⁻¹).congr_fun fun n => ?_
    cases n with
    | zero => simp [h.coeff_zero]
    | succ n => simp only [Nat.add_sub_cancel, mul_pow, pow_succ]; field_simp
  refine ⟨⟨(h.diff.comp (by fun_prop) maps).const_mul _, ?_, by simp [h.zero], ?_⟩, C⟩
  · intro x hx y hy e
    exact mul_left_cancel₀ ne (h.inj (maps hx) (maps hy) (mul_left_cancel₀ (inv_ne_zero ne) e))
  · rw [← coeff_one, C, h.coeff_one]; simp

/-- Part (a). -/
lemma rotate (h : S f) (hc : ‖c‖ = 1) : S (fun z => conj c * f (c * z)) ∧
    ∀ n, coeff (fun z => conj c * f (c * z)) n = c^(n-1) * coeff f n := by
  have ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have e : conj c = c⁻¹ := eq_inv_of_mul_eq_one_left (conj_mul_self hc)
  rw [e]
  exact dilate h ne hc.le

/-- Part (b). -/
lemma scale (h : S f) {r : ℝ} (hr : 0 < r) (lt : r < 1) : S (fun z => 1 / (r:ℂ) * f (r * z)) ∧
    ∀ n, coeff (fun z => 1 / (r:ℂ) * f (r * z)) n = (r:ℂ)^(n-1) * coeff f n := by
  simp only [one_div]
  exact dilate h (by exact_mod_cast hr.ne') (by simp [abs_of_pos hr, lt.le])

/-- The disc automorphism that moves `0` to `a`. -/
def move (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

lemma move_eq (a : ℂ) : move a = Schwarz.phi (-a) := by
  funext z; simp [move, Schwarz.phi]

lemma move_den (ha : a ∈ D) (hz : z ∈ D) : 1 + conj a * z ≠ 0 := by
  have := den_ne (c := -conj a) (z := z) (by simpa using (mem_D.mp ha).le) hz
  simpa using this

lemma move_sym (ha : a ∈ D) : Schwarz.Sym (move a) :=
  Schwarz.classification.mpr ⟨-a, by simpa [Schwarz.D] using ha, 1, by simp,
    fun z _ => by rw [move_eq, one_mul]⟩

lemma move_deriv (ha : a ∈ D) (hz : z ∈ D) :
    HasDerivAt (move a) ((1 - conj a * a) / (1 + conj a * z)^2) z := by
  have h := ((hasDerivAt_id' z).add_const a).fun_div
    (((hasDerivAt_id' z).const_mul (conj a)).const_add 1) (move_den ha hz)
  have e : (1 * (1 + conj a * z) - (z + a) * (conj a * 1)) = 1 - conj a * a := by ring
  rw [e] at h
  exact h

lemma normSq_eq (a : ℂ) : (1 : ℂ) - ‖a‖^2 = 1 - conj a * a := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

lemma one_sub_ne (ha : a ∈ D) : (1 : ℂ) - ‖a‖^2 ≠ 0 := by
  have h := mem_D.mp ha
  have : (1:ℝ) - ‖a‖^2 ≠ 0 := by nlinarith [norm_nonneg a]
  exact_mod_cast this

/-- The function of part (c). -/
def shifted (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  (f ((z + a) / (1 + conj a * z)) - f a) / ((1 - (‖a‖:ℂ)^2) * deriv f a)

/-- Part (c). -/
lemma recentre (h : S f) (ha : a ∈ D) : S (shifted f a) ∧
    coeff (shifted f a) 2 =
      1/2 * ((1 - (‖a‖:ℂ)^2) * (deriv (deriv f) a / deriv f a) - 2 * conj a) := by
  have sym := move_sym ha
  have n1 := deriv_ne h ha
  have n2 := one_sub_ne ha
  have m0 : move a 0 = a := by simp [move]
  have maps : MapsTo (move a) D D := sym.2.1
  have dv (z) (hz : z ∈ D) : HasDerivAt (shifted f a)
      (deriv f (move a z) * ((1 - conj a * a) / (1 + conj a * z)^2) /
        ((1 - (‖a‖:ℂ)^2) * deriv f a)) z :=
    (((h.diff.differentiableAt (nhds_D (maps hz))).hasDerivAt.comp z
      (move_deriv ha hz)).sub_const (f a)).div_const _
  have second : HasDerivAt (deriv (shifted f a))
      (((deriv (deriv f) a * (1 - conj a * a)) * (1 - conj a * a) +
        deriv f a * (-(2 * conj a) * (1 - conj a * a))) /
        ((1 - (‖a‖:ℂ)^2) * deriv f a)) 0 := by
    have ev : deriv (shifted f a) =ᶠ[𝓝 0] fun z =>
        deriv f (move a z) * ((1 - conj a * a) / (1 + conj a * z)^2) /
        ((1 - (‖a‖:ℂ)^2) * deriv f a) :=
      EqOn.eventuallyEq_of_mem (fun z hz => (dv z hz).deriv) (nhds_D zero_mem)
    refine HasDerivAt.congr_of_eventuallyEq ?_ ev
    have A : HasDerivAt (fun z => deriv f (move a z))
        (deriv (deriv f) a * (1 - conj a * a)) 0 := by
      have p : HasDerivAt (deriv f) (deriv (deriv f) (move a 0)) (move a 0) :=
        ((h.diff.deriv open_D).differentiableAt (nhds_D (maps zero_mem))).hasDerivAt
      have := p.comp 0 (move_deriv ha zero_mem)
      rw [m0] at this
      simpa [Function.comp_def] using this
    have B : HasDerivAt (fun z => (1 - conj a * a) / (1 + conj a * z)^2)
        (-(2 * conj a) * (1 - conj a * a)) 0 := by
      have q : HasDerivAt (fun z : ℂ => (1 + conj a * z)^2) (2 * conj a) 0 := by
        have := (((hasDerivAt_id' (0:ℂ)).const_mul (conj a)).const_add 1).fun_pow 2
        simpa using this
      have := (hasDerivAt_const (0:ℂ) (1 - conj a * a)).fun_div q (by simp)
      convert this using 1
      simp [mul_comm]
    have := (A.fun_mul B).div_const ((1 - (‖a‖:ℂ)^2) * deriv f a)
    simpa [m0] using this
  refine ⟨⟨fun z hz => (dv z hz).differentiableAt.differentiableWithinAt, ?_, by simp [shifted], ?_⟩, ?_⟩
  · intro x hx y hy e
    have e1 : f (move a x) = f (move a y) :=
      sub_left_inj.mp ((div_left_inj₀ (mul_ne_zero n2 n1)).mp e)
    obtain ⟨-, -, k, -, -, left, -⟩ := sym
    exact left.injOn hx hy (h.inj (maps hx) (maps hy) e1)
  · rw [(dv 0 zero_mem).deriv, m0, normSq_eq]
    rw [normSq_eq] at n2
    simp only [mul_zero, add_zero, one_pow, div_one]
    rw [mul_comm]; exact div_self (mul_ne_zero n2 n1)
  · rw [coeff_two, second.deriv]
    rw [normSq_eq] at n2 ⊢
    field_simp
    ring

/-- Part (d). -/
lemma omitted (h : S f) (hw : ∀ z ∈ D, f z ≠ w) : S (fun z => w * f z / (w - f z)) ∧
    coeff (fun z => w * f z / (w - f z)) 2 = coeff f 2 + 1 / w := by
  have w0 : w ≠ 0 := fun e => hw 0 zero_mem (h.zero.trans e.symm)
  have den (z) (hz : z ∈ D) : w - f z ≠ 0 := sub_ne_zero.mpr (hw z hz).symm
  have diff : DifferentiableOn ℂ (fun z => w * f z / (w - f z)) D :=
    (h.diff.const_mul w).fun_div (h.diff.const_sub w) den
  obtain ⟨q, dq, eq, q0⟩ := h.expand
  have at0 := nhds_D zero_mem
  have cont : ContinuousAt (fun z => q z + (1 + z * q z)^2 / (w - f z)) 0 := by
    have cq := (dq.differentiableAt at0).continuousAt
    have cf := (h.diff.differentiableAt at0).continuousAt
    exact cq.add (((continuousAt_const.add (continuousAt_id.mul cq)).pow 2).div
      (continuousAt_const.sub cf) (den 0 zero_mem))
  obtain ⟨r0, r1, r2⟩ := coeff_two_of diff cont (by
    filter_upwards [at0] with z hz
    have := den z hz
    field_simp
    rw [eq z]
    ring)
  refine ⟨⟨diff, ?_, r0, r1⟩, ?_⟩
  · intro x hx y hy e
    have hx' := den x hx
    have hy' := den y hy
    simp only at e
    rw [div_eq_div_iff hx' hy'] at e
    exact h.inj hx hy (mul_left_cancel₀ (pow_ne_zero 2 w0) (by linear_combination e))
  · rw [r2]; simp [q0, h.zero]

lemma sq_mem_D (hz : z ∈ D) : z^2 ∈ D := by
  rw [sq]; exact mul_mem_D (mem_D.mp hz).le hz

/-- Part (e). -/
lemma root (h : S f) : ∃ g, S g ∧ (∀ z ∈ D, g z ^ 2 = f (z^2)) ∧
    (∀ z ∈ D, g (-z) = - g z) ∧ coeff g 2 = 0 ∧ coeff g 3 = coeff f 2 / 2 := by
  obtain ⟨p, dp, ep, p0, cp⟩ := quotient h.diff
  rw [h.one] at p0
  have pn (z) (hz : z ∈ D) : p z ≠ 0 := by
    intro e
    have fz : f z = 0 := by rw [ep z, h.zero, e]; ring
    have : z = 0 := by_contra fun nz => h.ne_zero hz nz fz
    rw [this, p0] at e
    exact one_ne_zero e
  obtain ⟨l, r, -, dr, er⟩ := (Conformal.Star.star open_D zero_mem
    ((convex_ball (0:ℂ) 1).starConvex zero_mem) dp).2 pn
  have r0 : r 0 ^ 2 = 1 := by rw [← (er 0 zero_mem).2, p0]
  -- choose the sign
  have rn : r 0 ≠ 0 := fun e => by simp [e] at r0
  let q := fun z => r z / r 0
  have dq : DifferentiableOn ℂ q D := dr.div_const _
  have q0 : q 0 = 1 := div_self rn
  have eq (z) (hz : z ∈ D) : q z ^ 2 = p z := by
    simp only [q]
    rw [div_pow, r0, div_one, (er z hz).2]
  have q1 : coeff q 1 = coeff f 2 / 2 := by
    have H : HasDerivAt (fun z => q z ^ 2) (deriv p 0) 0 :=
      (dp.differentiableAt (nhds_D zero_mem)).hasDerivAt.congr_of_eventuallyEq
        (EqOn.eventuallyEq_of_mem eq (nhds_D zero_mem))
    have K := (dq.differentiableAt (nhds_D zero_mem)).hasDerivAt.fun_pow 2
    have := H.unique K
    rw [q0, ← coeff_one, ← coeff_one, cp] at this
    rw [this]; norm_num
  let g := fun z => z * q (z^2)
  have dg : DifferentiableOn ℂ g D :=
    differentiableOn_id.mul (dq.comp (by fun_prop) fun z hz => sq_mem_D hz)
  have sq (z) (hz : z ∈ D) : g z ^ 2 = f (z^2) := by
    simp only [g]
    rw [mul_pow, eq _ (sq_mem_D hz), ep (z^2), h.zero, zero_add]
  have odd (z) : g (-z) = - g z := by simp [g]
  have C (n : ℕ) : coeff g n = if Even n then 0 else coeff q (n/2) := by
    refine coeff_unique (b := fun n => if Even n then 0 else coeff q (n/2)) one_pos (fun z hz => ?_) n
    have H := (hasSum dq (sq_mem_D hz)).mul_left z
    have inj : Function.Injective (fun n : ℕ => 2*n+1) := fun a b e => by
      simp only at e; omega
    refine (inj.hasSum_iff ?_).mp (H.congr_fun fun n => ?_)
    · intro n hn
      have : Even n := by
        by_contra o
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp o
        exact hn ⟨k, hk.symm⟩
      simp [this]
    · have o : ¬ Even (2*n+1) := by simp
      have hd : (2*n+1)/2 = n := by omega
      simp only [Function.comp_apply, o, ite_false, hd]
      ring
  refine ⟨g, ⟨dg, ?_, by simp [g], ?_⟩, sq, fun z _ => odd z, by rw [C]; simp, ?_⟩
  · intro x hx y hy e
    have e2 : x^2 = y^2 := h.inj (sq_mem_D hx) (sq_mem_D hy) (by rw [← sq x hx, ← sq y hy, e])
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with e3 | e3
    · exact e3
    · rw [e3, odd] at e
      have gy : g y = 0 := by linear_combination -e/2
      have fy : f (y^2) = 0 := by rw [← sq y hy, gy]; ring
      have y0 : y = 0 := by
        by_contra ny
        exact h.ne_zero (sq_mem_D hy) (pow_ne_zero 2 ny) fy
      rw [e3, y0, neg_zero]
  · rw [← coeff_one, C]; simp [coeff_zero, q0]
  · rw [C]; simpa [show ¬ Even 3 by decide] using q1

/-- ana.univalent.operations.proof. The five constructions, with all coefficients in (a), (b),
the second coefficient in (c), (d) and the coefficients up to the third in (e). -/
theorem operations (h : S f) :
    (∀ c : ℂ, ‖c‖ = 1 → S (fun z => conj c * f (c * z)) ∧
      ∀ n, coeff (fun z => conj c * f (c * z)) n = c^(n-1) * coeff f n) ∧
    (∀ r : ℝ, 0 < r → r < 1 → S (fun z => 1 / (r:ℂ) * f (r * z)) ∧
      ∀ n, coeff (fun z => 1 / (r:ℂ) * f (r * z)) n = (r:ℂ)^(n-1) * coeff f n) ∧
    (∀ a ∈ D, S (fun z => (f ((z + a) / (1 + conj a * z)) - f a) /
        ((1 - (‖a‖:ℂ)^2) * deriv f a)) ∧
      coeff (fun z => (f ((z + a) / (1 + conj a * z)) - f a) /
        ((1 - (‖a‖:ℂ)^2) * deriv f a)) 2 =
        1/2 * ((1 - (‖a‖:ℂ)^2) * (deriv (deriv f) a / deriv f a) - 2 * conj a)) ∧
    (∀ w : ℂ, (∀ z ∈ D, f z ≠ w) → S (fun z => w * f z / (w - f z)) ∧
      coeff (fun z => w * f z / (w - f z)) 2 = coeff f 2 + 1 / w) ∧
    (∃ g, S g ∧ (∀ z ∈ D, g z ^ 2 = f (z^2)) ∧ (∀ z ∈ D, g (-z) = - g z) ∧
      coeff g 2 = 0 ∧ coeff g 3 = coeff f 2 / 2) :=
  ⟨fun _ => rotate h, fun _ => scale h, fun _ => recentre h, fun _ => omitted h, root h⟩

end Arche.Lessons.Univalent.Operations
