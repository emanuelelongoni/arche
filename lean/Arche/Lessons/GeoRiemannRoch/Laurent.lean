import Arche.Lessons.GeoRiemannRoch.Poles

/-! Coefficients of Laurent series, as residues, and the order of a meromorphic function of one
variable. -/

open Set Topology Filter Complex Metric
open scoped Real
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Laurent
open Residues PrincipalParts Poles

variable {a b : ℂ → ℂ} {p : ℂ}

lemma mero_diff (h : MeromorphicAt a p) : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ a z :=
  h.eventually_analyticAt.mono fun _ h => h.differentiableAt

/-- The coefficient of `(z - p)ⁿ` in the Laurent series of `a` at `p`. -/
def cf (a : ℂ → ℂ) (p : ℂ) (n : ℤ) : ℂ := res (fun z => a z * (z - p)^(-n - 1)) p

lemma pow_mero (p : ℂ) (n : ℤ) : MeromorphicAt (fun z => (z - p)^n) p :=
  ((MeromorphicAt.id p).sub (MeromorphicAt.const p p)).zpow n

lemma pow_order (p : ℂ) (n : ℤ) : meromorphicOrderAt (fun z => (z - p)^n) p = n :=
  meromorphicOrderAt_zpow_id_sub_const

lemma cf_congr (h : a =ᶠ[𝓝[≠] p] b) (n : ℤ) : cf a p n = cf b p n :=
  res_congr (by filter_upwards [h] with z hz; rw [hz])

lemma cf_lin (ha : MeromorphicAt a p) (hb : MeromorphicAt b p) (s t : ℂ) (n : ℤ) :
    cf (fun z => s * a z + t * b z) p n = s * cf a p n + t * cf b p n := by
  have := res_lin (mero_diff (ha.mul (pow_mero p (-n-1)))) (mero_diff (hb.mul (pow_mero p (-n-1)))) s t
  refine Eq.trans (congrArg (res · p) ?_) this
  ext z; simp only [Pi.mul_apply]; ring

/-- The formula of Cauchy. -/
lemma res_cauchy (h : AnalyticAt ℂ a p) : res (fun z => a z * (z - p)⁻¹) p = a p := by
  obtain ⟨R, R0, hR⟩ := nhds_basis_closedBall.mem_iff.1 h.eventually_analyticAt
  rw [res_of (v := 2 * π * I * a p), inv_mul_cancel_left₀ two_pi]
  filter_upwards [Ioo_mem_nhdsGT R0] with r hr
  have d : DiffContOnCl ℂ a (ball p r) := DifferentiableOn.diffContOnCl fun z hz =>
    (hR (closedBall_subset_closedBall hr.2.le
      (closure_ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  have := d.circleIntegral_sub_inv_smul (mem_ball_self hr.1)
  simp only [smul_eq_mul] at this
  rw [← this]; congr 1; ext z; ring

/-- Division by a power. -/
lemma factor (ha : MeromorphicAt a p) {n : ℤ} (h : (n : WithTop ℤ) ≤ meromorphicOrderAt a p) :
    ∃ g, AnalyticAt ℂ g p ∧ (a =ᶠ[𝓝[≠] p] fun z => (z - p)^n * g z) ∧ cf a p n = g p ∧
      (g p = 0 ↔ ((n + 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt a p) := by
  have m := ha.mul (pow_mero p (-n))
  have o : meromorphicOrderAt (a * fun z => (z - p)^(-n)) p = meromorphicOrderAt a p + (-n : ℤ) := by
    rw [meromorphicOrderAt_mul ha (pow_mero p (-n))]; congr 1
    exact pow_order p _
  have o' : 0 ≤ meromorphicOrderAt (a * fun z => (z - p)^(-n)) p := by
    rw [o]
    cases h' : meromorphicOrderAt a p with
    | top => simp
    | coe k => rw [h'] at h; norm_cast at h ⊢; omega
  obtain ⟨g, hg, e⟩ := (m.meromorphicOrderAt_nonneg_iff).1 o'
  have e1 : a =ᶠ[𝓝[≠] p] fun z => (z - p)^n * g z := by
    filter_upwards [e, self_mem_nhdsWithin] with z hz ne
    have ne : z - p ≠ 0 := sub_ne_zero.2 ne
    rw [← hz, Pi.mul_apply, mul_left_comm, ← zpow_add₀ ne]; simp
  refine ⟨g, hg, e1, ?_, ?_⟩
  · rw [← res_cauchy hg]
    refine res_congr ?_
    filter_upwards [e1, self_mem_nhdsWithin] with z hz ne
    have ne : z - p ≠ 0 := sub_ne_zero.2 ne
    rw [hz, mul_right_comm, ← zpow_add₀ ne, show n + (-n - 1) = -1 by ring, zpow_neg_one, mul_comm]
  · have o2 := meromorphicOrderAt_congr e
    rw [o, hg.meromorphicOrderAt_eq] at o2
    rw [← not_iff_not, ← ne_eq, ← hg.analyticOrderAt_eq_zero]
    constructor
    · intro h0 h1
      rw [h0] at o2
      cases h' : meromorphicOrderAt a p with
      | top => simp [h'] at o2
      | coe k => rw [h'] at o2 h1; norm_cast at o2 h1; simp at o2; norm_cast at o2; omega
    · intro h1
      by_contra h0
      apply h1
      have : 1 ≤ analyticOrderAt g p := Order.one_le_iff_ne_zero.2 h0
      cases h' : meromorphicOrderAt a p with
      | top => simp
      | coe k =>
        rw [h'] at o2
        cases h2 : analyticOrderAt g p with
        | top => rw [h2] at o2; simp at o2
        | coe j => rw [h2] at o2 this; norm_cast at o2 this ⊢; simp at o2; norm_cast at o2; omega

/-- The coefficients below the order are `0`, and the next one tells whether the order is larger. -/
lemma cf_ord (ha : MeromorphicAt a p) {n : ℤ} (h : (n : WithTop ℤ) ≤ meromorphicOrderAt a p) :
    cf a p n = 0 ↔ ((n + 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt a p := by
  obtain ⟨g, -, -, h1, h2⟩ := factor ha h
  rw [h1, h2]

lemma cf_lt (ha : MeromorphicAt a p) {m n : ℤ} (hm : m < n)
    (h : (n : WithTop ℤ) ≤ meromorphicOrderAt a p) : cf a p m = 0 :=
  (cf_ord ha ((WithTop.coe_le_coe.2 hm.le).trans h)).2 ((WithTop.coe_le_coe.2 hm).trans h)

/-- If the coefficients from `m` to `n - 1` are `0`, the order is at least `n`. -/
lemma climb (ha : MeromorphicAt a p) {m : ℤ} (h : (m : WithTop ℤ) ≤ meromorphicOrderAt a p) (j : ℕ)
    (h0 : ∀ i : ℕ, i < j → cf a p (m + i) = 0) :
    ((m + j : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt a p := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := (cf_ord ha (ih fun i hi => h0 i (by omega))).1 (h0 j (by omega))
    rw [show m + ((j + 1 : ℕ) : ℤ) = m + j + 1 by push_cast; ring]; exact this

lemma cf_an (h : AnalyticAt ℂ b p) (e : a =ᶠ[𝓝[≠] p] b) : cf a p 0 = b p := by
  rw [cf_congr e, cf, ← res_cauchy h]
  congr 1; ext z; simp

lemma reg_iff (ha : MeromorphicAt a p) : Reg a p ↔ 0 ≤ meromorphicOrderAt a p := by
  rw [ha.meromorphicOrderAt_nonneg_iff]; rfl

lemma cf_pow (p : ℂ) (m n : ℤ) : cf (fun z => (z - p)^m) p n = if m = n then 1 else 0 := by
  have o : meromorphicOrderAt (fun z => (z - p)^m) p = m := pow_order p m
  split_ifs with h
  · subst h
    rw [cf, res_congr (b := fun z => 1 * (z - p)⁻¹), res_inv]
    filter_upwards [self_mem_nhdsWithin] with z ne
    have ne : z - p ≠ 0 := sub_ne_zero.2 ne
    rw [← zpow_add₀ ne, one_mul, show m + (-m - 1) = -1 by ring, zpow_neg_one]
  · rcases lt_or_gt_of_ne h with h | h
    · rw [cf, res_of (v := 0), mul_zero]
      filter_upwards [self_mem_nhdsWithin] with r hr
      have : ∀ z ∈ sphere p r, (z - p)^m * (z - p)^(-n-1) = (z - p)^(m - n - 1) := fun z hz => by
        have ne : z - p ≠ 0 := by
          rintro h; rw [mem_sphere, dist_eq_norm, h, norm_zero] at hz; exact (ne_of_gt hr) hz.symm
        rw [← zpow_add₀ ne]; congr 1; ring
      rw [circleIntegral.integral_congr (le_of_lt hr) this]
      exact circleIntegral.integral_sub_zpow_of_ne (by omega) _ _ _
    · exact cf_lt (pow_mero p m) h o.ge

lemma cf_sum {ι : Type*} (T : Finset ι) {a : ι → ℂ → ℂ} (c : ι → ℂ)
    (h : ∀ i ∈ T, MeromorphicAt (a i) p) (n : ℤ) :
    cf (fun z => ∑ i ∈ T, c i * a i z) p n = ∑ i ∈ T, c i * cf (a i) p n := by
  have := res_sum T (a := fun i z => a i z * (z - p)^(-n-1)) (p := p) c fun i hi =>
    mero_diff ((h i hi).mul (pow_mero p (-n-1)))
  refine Eq.trans (congrArg (res · p) ?_) this
  ext z; rw [Finset.sum_mul]; simp only [mul_assoc]

lemma cf_polar {n : ℕ} (c : Fin n → ℂ) (p : ℂ) (j : Fin n) : cf (polar c p) p (-(j.1 + 1 : ℤ)) = c j := by
  have e : polar c p = fun z => ∑ k, c k * (z - p)^(-(k.1 + 1 : ℤ)) := by
    ext z; simp only [polar]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_neg]; congr 2
  rw [e, cf_sum _ _ fun k _ => pow_mero p _]
  simp only [cf_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have : ¬ (-(k.1 + 1 : ℤ) = -(j.1 + 1 : ℤ)) := fun h => hk (Fin.ext (by omega))
    rw [ite_eq_right this, mul_zero]
  · simp

lemma polar_ge {n : ℕ} (c : Fin n → ℂ) (p : ℂ) :
    ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (polar c p) p := by
  have ag : AnalyticAt ℂ (fun z => ∑ k, c k * (z - p)^(n - 1 - k.1)) p :=
    Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
  have e : polar c p =ᶠ[𝓝[≠] p] (fun z => (z - p)^(-n : ℤ)) * fun z =>
      ∑ k, c k * (z - p)^(n - 1 - k.1) := by
    filter_upwards [self_mem_nhdsWithin] with z ne
    have ne : z - p ≠ 0 := sub_ne_zero.2 ne
    simp only [polar, Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (z - p)^n = (z - p)^(n - 1 - k.1) * (z - p)^(k.1 + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [zpow_neg, zpow_natCast, this]; field_simp
  rw [meromorphicOrderAt_congr e, meromorphicOrderAt_mul (pow_mero p _) ag.meromorphicAt,
    pow_order]
  exact le_add_of_nonneg_right ag.meromorphicOrderAt_nonneg

/-- The difference of a function and its principal part is regular. -/
lemma sub_polar {n : ℕ} (ha : MeromorphicAt a p)
    (h : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt a p) :
    Reg (fun z => a z - polar (fun k : Fin n => cf a p (-(k.1 + 1 : ℤ))) p z) p := by
  let c : Fin n → ℂ := fun k => cf a p (-(k.1 + 1 : ℤ))
  have m : MeromorphicAt (fun z => 1 * a z + -1 * polar c p z) p :=
    ((MeromorphicAt.const 1 p).mul ha).add ((MeromorphicAt.const (-1) p).mul (polar_mero c p))
  have e : (fun z => a z - polar c p z) = fun z => 1 * a z + -1 * polar c p z := by ext z; ring
  change Reg (fun z => a z - polar c p z) p
  rw [e, reg_iff m]
  have o : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun z => 1 * a z + -1 * polar c p z) p := by
    rw [← e]
    have e' : (fun z => a z - polar c p z) = a + -polar c p := by
      ext z; simp [sub_eq_add_neg]
    have h2 : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (-polar c p) p := by
      rw [← meromorphicOrderAt_neg]; exact polar_ge c p
    rw [e']
    exact (le_min h h2).trans (meromorphicOrderAt_add ha (polar_mero c p).neg)
  have := climb m o n fun i hi => by
    rw [cf_lin ha (polar_mero c p)]
    have := cf_polar c p ⟨n - 1 - i, by omega⟩
    have k : -(((n - 1 - i : ℕ) : ℤ) + 1) = -n + i := by omega
    simp only [k] at this
    rw [this]; simp only [c, k]; ring
  simpa using this

end Arche.Lessons.GeoRiemannRoch.Laurent
