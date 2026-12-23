import Mathlib
import Arche.Lessons.ComplexAnalysis.Liouville

open Polynomial Filter Metric Bornology
namespace Arche.Lessons.ComplexAnalysis.FundamentalAlgebra

lemma large {p : ℂ[X]} (hp : 0 < p.natDegree) :
    Tendsto (fun z => ‖p.eval z‖) (cobounded ℂ) atTop := by
  have hn : p ≠ 0 := by intro e; simp [e] at hp
  -- Dividing by the highest power leaves the leading coefficient asymptotically.
  have e := isEquivalent_cobounded_leading_monomial (P := p)
  apply e.isBigO_symm.trans_tendsto_norm_atTop
  simp only [norm_mul, norm_pow]
  exact Tendsto.const_mul_atTop (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hn))
    ((tendsto_pow_atTop hp.ne').comp tendsto_norm_cobounded_atTop)

lemma outside {p : ℂ[X]} (hp : 0 < p.natDegree) (B : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∉ closedBall (0:ℂ) R, B < ‖p.eval z‖ := by
  obtain ⟨r, _, h⟩ := hasBasis_cobounded_norm.eventually_iff.mp ((large hp).eventually_gt_atTop B)
  refine ⟨max r 0, le_max_right .., fun z hz => h ?_⟩
  simp at hz
  exact hz.1.le

/-- ana.complex.fundamental-algebra.proof-by-liouville -/
theorem reciprocal {p : ℂ[X]} (hp : 0 < p.natDegree) : ∃ z, p.eval z = 0 := by
  by_contra! h
  let f := fun z => (p.eval z)⁻¹
  have hf : Differentiable ℂ f := p.differentiable.inv h
  obtain ⟨R, hr, ho⟩ := outside hp 1
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hf.continuous.norm.continuousOn
  have bound (z : ℂ) : ‖f z‖ ≤ max ‖f x‖ 1 := by
    by_cases hz : z ∈ closedBall (0:ℂ) R
    · exact le_max_of_le_left (hx hz)
    · apply le_max_of_le_right
      rw [show f z = _ from rfl, norm_inv]
      exact inv_le_one_of_one_le₀ (ho z hz).le
  obtain ⟨z, hz⟩ := ((large hp).eventually_gt_atTop ‖p.eval 0‖).exists
  have eq : p.eval z = p.eval 0 := inv_injective (Liouville.coefficients hf bound z)
  exact hz.ne (congrArg norm eq.symm)

lemma minimum {p : ℂ[X]} (hp : 0 < p.natDegree) :
    ∃ z, ∀ w, ‖p.eval z‖ ≤ ‖p.eval w‖ := by
  classical
  obtain ⟨R, hr, ho⟩ := outside hp ‖p.eval 0‖
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMinOn
    ⟨0, mem_closedBall_self hr⟩ p.continuous.norm.continuousOn
  exact ⟨x, fun w => if hw : w ∈ closedBall (0:ℂ) R then hx hw else
    (hx (mem_closedBall_self hr)).trans (ho w hw).le⟩

lemma firstTerm {p : ℂ[X]} (hp : 0 < p.natDegree) (z : ℂ) :
    ∃ (k : ℕ) (b : ℂ) (q : ℂ[X]), 0 < k ∧ b ≠ 0 ∧
      ∀ w, p.eval (z+w) = p.eval z + b*w^k + w^(k+1)*q.eval w := by
  let s := p.comp (C z + X) - C (p.eval z)
  have hn : s ≠ 0 := by
    intro he
    have e := congrArg natDegree (sub_eq_zero.mp he)
    simp [natDegree_comp] at e
    omega
  have hz : s.IsRoot 0 := by simp [s, IsRoot]
  obtain ⟨u, hu, hnd⟩ := s.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 0
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show (u-C (u.eval 0)).IsRoot 0 by simp [IsRoot])
  refine ⟨s.rootMultiplicity 0, u.eval 0, q, (rootMultiplicity_pos hn).mpr hz,
    fun h => hnd (dvd_iff_isRoot.mpr h), fun w => ?_⟩
  have e := congrArg (eval w) hu
  have d := congrArg (eval w) hq
  simp [s] at e d
  unfold s
  rw [sub_eq_iff_eq_add.mp d] at e
  rw [sub_eq_iff_eq_add.mp e]
  ring

lemma downhill {p : ℂ[X]} (hp : 0 < p.natDegree) (z : ℂ) (hz : p.eval z ≠ 0) :
    ∃ x, ‖p.eval x‖ < ‖p.eval z‖ := by
  obtain ⟨k,b,q,hk,hb,eq⟩ := firstTerm hp z
  let u := (-p.eval z / b) ^ ((k : ℂ)⁻¹)
  have hu : u^k = -p.eval z / b := Complex.cpow_nat_inv_pow _ hk.ne'
  let g := fun t : ℝ => u^(k+1) * q.eval (t*u)
  have cg : Continuous g := continuous_const.mul (q.continuous.comp
    (Complex.continuous_ofReal.mul continuous_const))
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) cg.norm.continuousOn
  have hpos := norm_pos_iff.mpr hz
  obtain ⟨t, ht, hlt⟩ := exists_between (show 0 < min 1 (‖p.eval z‖ / (‖g s‖ + 1)) by positivity)
  have h1 := (lt_min_iff.mp hlt).1.le
  have small := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hlt).2
  have bound : t * ‖g t‖ < ‖p.eval z‖ :=
    lt_trans (mul_lt_mul_of_pos_left (lt_add_of_le_of_pos
      (show ‖g t‖ ≤ ‖g s‖ from hs ⟨ht.le,h1⟩) zero_lt_one) ht) small
  refine ⟨z+t*u, ?_⟩
  have e : p.eval (z+t*u) = ((1-t^k : ℝ):ℂ)*p.eval z + (t:ℂ)^(k+1)*g t := by
    rw [eq, mul_pow, hu, mul_pow]
    unfold g
    push_cast
    field_simp
    ring
  rw [e]
  apply lt_of_le_of_lt (norm_add_le ..)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.le h1)),
    abs_of_pos ht, pow_succ]
  nlinarith only [mul_lt_mul_of_pos_left bound (pow_pos ht k)]

/-- ana.complex.fundamental-algebra.proof-by-descent -/
theorem descent {p : ℂ[X]} (hp : 0 < p.natDegree) : ∃ z, p.eval z = 0 := by
  obtain ⟨z, h⟩ := minimum hp
  refine ⟨z, by_contra fun hn => ?_⟩
  obtain ⟨w, hw⟩ := downhill hp z hn
  exact hw.not_ge (h w)
end Arche.Lessons.ComplexAnalysis.FundamentalAlgebra
