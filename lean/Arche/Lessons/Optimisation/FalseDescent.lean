import Mathlib
import Arche.Lessons.Optimisation.Bounds
namespace Arche.Lessons.Optimisation.FalseDescent
noncomputable section
open Filter Topology MeasureTheory
def f (p : ℝ × ℝ) := p.1^2 - p.2^2
def step (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - s * deriv (fun x => f (x,p.2)) p.1,
   p.2 - s * deriv (fun y => f (p.1,y)) p.2)

lemma update (s : ℝ) (p : ℝ × ℝ) :
    step s p = ((1-2*s)*p.1,(1+2*s)*p.2) := by
  have hx := ((hasDerivAt_id' p.1).pow 2).sub_const (p.2^2)
  have hy := ((hasDerivAt_id' p.2).pow 2).const_sub (p.1^2)
  unfold step f
  simp only [Pi.pow_apply] at hx hy
  rw [hx.deriv,hy.deriv]
  ext <;> simp <;> ring

lemma orbit (s : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    (step s)^[n] p = ((1-2*s)^n*p.1,(1+2*s)^n*p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,update]
    simp [pow_succ]; constructor <;> ring

/-- ana.optimisation.false-descent.witness, saddle, escape and exceptional line. -/
theorem saddle (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    ContDiff ℝ ⊤ f ∧ Tendsto (fun n => (step s)^[n] (1,0)) atTop (𝓝 (0,0)) ∧
    ¬ IsLocalMin f (0,0) ∧
    (∀ p : ℝ × ℝ, p.2 ≠ 0 → Tendsto (fun n => |((step s)^[n] p).2|) atTop atTop) ∧
    volume {p : ℝ × ℝ | Tendsto (fun n => (step s)^[n] p) atTop (𝓝 (0,0))} = 0 := by
  have smooth : ContDiff ℝ ⊤ f := by unfold f; fun_prop
  have conv : Tendsto (fun n => (step s)^[n] (1,0)) atTop (𝓝 (0,0)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |1-2*s| < 1 by rw [abs_lt]; constructor <;> linarith)
    simpa [orbit] using h.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
  have bad : ¬ IsLocalMin f (0,0) := by
    intro h
    obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp h
    have u : (0,r/2) ∈ Metric.ball ((0,0) : ℝ × ℝ) r := by
      simp [Metric.mem_ball,Prod.dist_eq,abs_of_pos hr,hr]
    have v : f (0,0) ≤ f (0,r/2) := ball u
    unfold f at v
    dsimp at v
    nlinarith
  have escape : ∀ p : ℝ × ℝ, p.2 ≠ 0 →
      Tendsto (fun n => |((step s)^[n] p).2|) atTop atTop := by
    intro p hp
    simp only [orbit,abs_mul,abs_pow,abs_of_pos (show 0 < 1+2*s by positivity)]
    exact (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1+2*s by linarith)).atTop_mul_const
      (abs_pos.mpr hp)
  refine ⟨smooth,conv,bad,escape,?_⟩
  apply measure_mono_null (t := Set.univ ×ˢ ({0} : Set ℝ))
  · intro p hp
    refine ⟨Set.mem_univ _,?_⟩
    change p.2 = 0
    by_contra hn
    change Tendsto _ _ _ at hp
    exact not_tendsto_nhds_of_tendsto_atTop (escape p hn) _ hp.snd_nhds.abs
  · rw [Measure.volume_eq_prod,Measure.prod_prod]; simp

open Arche.Lessons.Optimisation.Bounds
/-- ana.optimisation.false-descent.witness, correction for convergent iterations. -/
theorem limitGradient {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {G : E → E} (h : COne F G)
    {s : ℝ} (hs : 0 < s) {x : ℕ → E} (rec : ∀ k, x (k+1) = x k - s • G (x k))
    {a : E} (lim : Tendsto x atTop (𝓝 a)) :
    G a = 0 ∧ (Conv F → ∀ y, F a ≤ F y) := by
  have next := lim.comp (tendsto_add_atTop_nat 1)
  have both := lim.sub ((h.cont.tendsto a |>.comp lim).const_smul s)
  have eq : a = a - s • G a := tendsto_nhds_unique next
    (both.congr (fun k => (rec k).symm))
  have z : G a = 0 := (smul_eq_zero.mp (sub_eq_self.mp eq.symm)).resolve_left hs.ne'
  exact ⟨z,fun c => minimum h c a z⟩
