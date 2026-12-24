import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic
import Arche.Lessons.Degree.Degree

open Filter Set
open scoped RealInnerProductSpace
namespace Arche.Lessons.Degree.Coercive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Outward (f : E → E) :=
  ∀ b : ℝ, ∃ r : ℝ, ∀ x : E, r ≤ ‖x‖ → b < ⟪f x,x⟫ / ‖x‖

/-- x.top.degree.coercive.solution, step 1. -/
theorem sphereAvoidance {f : E → E} (hf : Continuous f) (h : Outward f) (p : E) :
    ∃ R : ℝ, 0 < R ∧ ∃ H : ℝ × E → E, Continuous H ∧
      (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = f x - p) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ = R → H (t,x) ≠ 0 := by
  obtain ⟨r, hr⟩ := h ‖p‖
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨R,hR,fun z => (1-z.1) • z.2 + z.1 • (f z.2 - p), by fun_prop,
    by simp, by simp, ?_⟩
  intro t ht x hx
  have hx' : 0 < ‖x‖ := hx.symm ▸ hR
  have a := (lt_div_iff₀ hx').mp (hr x (hx.symm ▸ le_max_left r 1))
  have b : 0 < ⟪f x - p,x⟫ := by
    rw [inner_sub_left]
    exact sub_pos.mpr ((real_inner_le_norm _ _).trans_lt a)
  have c : 0 < ⟪(1-t) • x + t • (f x - p), x⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases ht.1.eq_or_lt with e|e
    · simpa [← e] using pow_pos hx' 2
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
      (mul_pos e b)
  intro he
  change (1-t) • x + t • (f x - p) = 0 at he
  rw [he, inner_zero_left] at c
  exact lt_irrefl _ c

/-- x.top.degree.coercive.solution, step 3. -/
theorem perturbation {g : E → E} {c : ℝ} (hg : Continuous g) (hc : ∀ x, ‖g x‖ ≤ c) :
    Continuous (fun x => x + g x) ∧ Outward (fun x => x + g x) := by
  refine ⟨continuous_id.add hg, fun b => ⟨max (b+c+1) 1, ?_⟩⟩
  intro x hx
  obtain ⟨hu,hv⟩ := max_le_iff.mp hx
  have hp : 0 < ‖x‖ := zero_lt_one.trans_le hv
  have a := real_inner_le_norm (-g x) x
  rw [inner_neg_left, norm_neg] at a
  have lower : ‖x‖^2 - c * ‖x‖ ≤ ⟪x + g x,x⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    linarith [mul_le_mul_of_nonneg_right (hc x) hp.le]
  apply (lt_div_iff₀ hp).mpr
  exact lt_of_lt_of_le (by nlinarith [mul_pos (show 0 < ‖x‖ - (b+c) by linarith) hp]) lower

/-- The condition of the problem: `f x · x / |x| → ∞` for `|x| → ∞`. -/
theorem outward_iff {f : E → E} :
    Tendsto (fun x => ⟪f x,x⟫ / ‖x‖) (Bornology.cobounded E) atTop ↔ Outward f := by
  rw [Filter.HasBasis.tendsto_iff (hasBasis_cobounded_norm) atTop_basis_Ioi]
  simp [Outward]

/-- x.top.degree.coercive.solution, step 2. The value is attained. -/
theorem surjective [FiniteDimensional ℝ E] {f : E → E} (hf : Continuous f)
    (h : Tendsto (fun x => ⟪f x,x⟫ / ‖x‖) (Bornology.cobounded E) atTop) :
    Function.Surjective f := by
  intro p
  obtain ⟨R,hR,H,cH,H0,H1,av⟩ := sphereAvoidance hf (outward_iff.mp h) p
  obtain ⟨deg,hdeg⟩ := Degree.degree E
  obtain ⟨_,one,hom,_,exc⟩ := hdeg (Metric.ball 0 R) Metric.isOpen_ball Metric.isBounded_ball
  have fr {x : E} (hx : x ∈ frontier (Metric.ball (0:E) R)) : ‖x‖ = R := by
    rw [frontier_ball _ hR.ne'] at hx
    simpa using hx
  have eq := hom H (fun _ => 0) cH.continuousOn continuousOn_const
    (fun t ht x hx => av t ht x (fr hx)) 1 (by simp) 0 (by simp)
  simp only [H0,H1] at eq
  rw [one 0 (Metric.mem_ball_self hR)] at eq
  obtain ⟨x,_,hx⟩ := (exc (fun x => f x - p) 0 (hf.sub continuous_const).continuousOn
    (fun x hx => by rw [← H1]; exact av 1 (by simp) x (fr hx))).2 (by rw [eq]; exact one_ne_zero)
  exact ⟨x,sub_eq_zero.mp hx⟩

/-- x.top.degree.coercive.solution. Both parts of the problem. -/
theorem coercive (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (∀ f : E → E, Continuous f →
      Tendsto (fun x => ⟪f x,x⟫ / ‖x‖) (Bornology.cobounded E) atTop → Function.Surjective f) ∧
    ∀ g : E → E, Continuous g → (∃ c, ∀ x, ‖g x‖ ≤ c) → ∀ p, ∃ x, x + g x = p := by
  refine ⟨fun f hf h => surjective hf h, fun g hg ⟨c,hc⟩ p => ?_⟩
  obtain ⟨a,b⟩ := perturbation hg hc
  exact surjective a (outward_iff.mpr b) p

end Arche.Lessons.Degree.Coercive
