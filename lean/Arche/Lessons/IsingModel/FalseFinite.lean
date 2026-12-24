import Arche.Lessons.IsingModel.Model
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! `prob.ising.false-finite.witness`: a finite sum of exponentials. -/

noncomputable section
namespace Arche.Lessons.IsingModel.FalseFinite
open Finset Filter Topology

section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Ising model on the graph `G` with inverse temperature `β` and `h_x = β h`. -/
def J (β h : ℝ) : Finset V → ℝ := ising (fun x y => if G.Adj x y then β else 0) (fun _ => β * h)

variable [Fintype V]

/-- The mean spin at `x`. -/
def spin (β h : ℝ) (x : V) : ℝ := avg (J G β h) (fun σ => sp (σ x))
end

/-- The refuted claim. -/
def Claim : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
    (β₀ : ℝ), 0 < β₀ ∧
      (¬ AnalyticAt ℝ (fun p : ℝ × ℝ => Real.log (part (J G p.1 p.2))) (β₀, 0) ∨
        ∃ x : V, ¬ ContinuousAt (fun h => spin G β₀ h x) 0)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of the edges with equal spins minus the number of the others. -/
def edges (σ : V → Bool) : ℝ :=
  (∑ x, ∑ y ∈ univ.erase x, if G.Adj x y then sp (σ x) * sp (σ y) else 0) / 2

/-- The weight is the exponential of a polynomial in `β` and `h`. -/
lemma weight_graph (β h : ℝ) (σ : V → Bool) :
    weight (J G β h) σ = Real.exp (β * edges G σ + β * h * ∑ x, sp (σ x)) := by
  rw [J, weight_ising, edges, mul_sum, mul_div_assoc', mul_sum]
  congr 3
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

lemma sum_analytic (f : (V → Bool) → ℝ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => ∑ σ, f σ * weight (J G p.1 p.2) σ) p := by
  simp_rw [weight_graph]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  have a : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) p := analyticAt_fst
  have b : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) p := analyticAt_snd
  exact analyticAt_const.mul
    (((a.mul analyticAt_const).add ((a.mul b).mul analyticAt_const)).rexp)

lemma part_analytic (p : ℝ × ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ => part (J G p.1 p.2)) p := by
  simpa [part] using sum_analytic G (fun _ => 1) p

lemma spin_analytic (x : V) (p : ℝ × ℝ) : AnalyticAt ℝ (fun p : ℝ × ℝ => spin G p.1 p.2 x) p :=
  (sum_analytic G _ p).div (part_analytic G p) (part_pos _).ne'

lemma log_analytic (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => Real.log (part (J G p.1 p.2))) p :=
  AnalyticAt.comp (g := Real.log) (f := fun p : ℝ × ℝ => part (J G p.1 p.2))
    (_root_.analyticAt_log (part_pos _)) (part_analytic G p)

lemma spin_continuous (β : ℝ) (x : V) : Continuous fun h => spin G β h x := by
  have c : Continuous fun p : ℝ × ℝ => spin G p.1 p.2 x :=
    continuous_iff_continuousAt.mpr fun p => (spin_analytic G x p).continuousAt
  have r : Continuous fun h : ℝ => (β, h) := by fun_prop
  generalize spin G = f at c ⊢
  have := c.comp r
  exact this

/-- `σ` and `-σ` have the same weight without field, so the mean spin is zero. -/
lemma spin_zero (β : ℝ) (x : V) : spin G β 0 x = 0 := by
  have flip : Function.Involutive (fun (σ : V → Bool) (x : V) => !σ x) := by
    intro σ; ext x; simp
  have w (σ : V → Bool) : weight (J G β 0) (fun x => !σ x) = weight (J G β 0) σ := by
    simp [weight_graph, edges]
  have : ∑ σ : V → Bool, sp (σ x) * weight (J G β 0) σ =
      -∑ σ : V → Bool, sp (σ x) * weight (J G β 0) σ := by
    refine (Equiv.sum_comp flip.toPerm _).symm.trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Function.Involutive.coe_toPerm, w, sp_not]
    ring
  rw [spin, avg, show ∑ σ : V → Bool, sp (σ x) * weight (J G β 0) σ = 0 by linarith, zero_div]

/-- One vertex. -/
lemma one_vertex (β h : ℝ) :
    part (J (⊥ : SimpleGraph Unit) β h) = 2 * Real.cosh (β * h) ∧
      spin (⊥ : SimpleGraph Unit) β h () = Real.tanh (β * h) := by
  have s (f : (Unit → Bool) → ℝ) : ∑ σ, f σ = f (fun _ => true) + f (fun _ => false) := by
    rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]; rfl
  have z : part (J (⊥ : SimpleGraph Unit) β h) = 2 * Real.cosh (β * h) := by
    rw [part, s, Real.cosh_eq]; simp [weight_graph, edges]
    ring
  refine ⟨z, ?_⟩
  rw [spin, avg, z, s, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have := Real.cosh_pos (β * h)
  simp [weight_graph, edges]
  field_simp
  ring

/-- `prob.ising.false-finite.witness`: the claim is false, all quantities are analytic for every
finite graph, the mean spin vanishes without field, and the formulas for one vertex with the
slope `β`. -/
theorem certificate :
    ¬ Claim ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ p, AnalyticAt ℝ (fun p : ℝ × ℝ => part (J G p.1 p.2)) p) ∧
      (∀ β h, 0 < part (J G β h)) ∧
      (∀ p, AnalyticAt ℝ (fun p : ℝ × ℝ => Real.log (part (J G p.1 p.2))) p) ∧
      ∀ x : V, (∀ p, AnalyticAt ℝ (fun p : ℝ × ℝ => spin G p.1 p.2 x) p) ∧
        (∀ β, Continuous fun h => spin G β h x) ∧ ∀ β, spin G β 0 x = 0) ∧
    ∀ β : ℝ, (∀ h, part (J (⊥ : SimpleGraph Unit) β h) = 2 * Real.cosh (β * h) ∧
        spin (⊥ : SimpleGraph Unit) β h () = Real.tanh (β * h)) ∧
      HasDerivAt (fun h => spin (⊥ : SimpleGraph Unit) β h ()) β 0 := by
  have all (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
      (∀ p, AnalyticAt ℝ (fun p : ℝ × ℝ => part (J G p.1 p.2)) p) ∧
      (∀ β h, 0 < part (J G β h)) ∧
      (∀ p, AnalyticAt ℝ (fun p : ℝ × ℝ => Real.log (part (J G p.1 p.2))) p) ∧
      ∀ x : V, (∀ p, AnalyticAt ℝ (fun p : ℝ × ℝ => spin G p.1 p.2 x) p) ∧
        (∀ β, Continuous fun h => spin G β h x) ∧ ∀ β, spin G β 0 x = 0 := by
    exact ⟨part_analytic G, fun β h => part_pos _, log_analytic G,
      fun x => ⟨spin_analytic G x, fun β => spin_continuous G β x, fun β => spin_zero G β x⟩⟩
  refine ⟨?_, all, fun β => ⟨one_vertex β, ?_⟩⟩
  · rintro ⟨V, _, _, G, _, β, _, h | ⟨x, h⟩⟩
    · exact h (log_analytic G _)
    · exact h (spin_continuous G β x).continuousAt
  · simp_rw [fun h => (one_vertex β h).2, Real.tanh_eq_sinh_div_cosh]
    have l : HasDerivAt (fun h : ℝ => β * h) β 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul β
    exact (l.sinh.div l.cosh (Real.cosh_pos _).ne').congr_deriv (by simp)

/-- What is true: a limit of these analytic mean spins for growing `β` is not continuous. -/
lemma jump : (∀ h : ℝ, Tendsto (fun β => spin (⊥ : SimpleGraph Unit) β h ()) atTop
      (𝓝 (if 0 < h then 1 else if h = 0 then 0 else -1))) ∧
    ¬ ContinuousAt (fun h : ℝ => if 0 < h then (1 : ℝ) else if h = 0 then 0 else -1) 0 := by
  have e (x : ℝ) : Real.tanh x = 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, two_mul x, Real.exp_add,
      Real.exp_neg]
    have := Real.exp_pos x
    field_simp
    ring
  have top : Tendsto Real.tanh atTop (𝓝 1) := by
    have a : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))
    have := (a.inv_tendsto_atTop.const_mul 2).const_sub 1
    simp only [mul_zero, sub_zero] at this
    exact this.congr fun x => (e x).symm
  constructor
  · intro h
    simp_rw [fun β => (one_vertex β h).2]
    split_ifs with a b
    · exact top.comp (tendsto_id.atTop_mul_const a)
    · simp [b]
    · have neg : 0 < -h := by rcases lt_trichotomy h 0 with c | c | c <;> grind
      have := (top.comp (tendsto_id.atTop_mul_const neg)).neg
      refine this.congr fun β => ?_
      simp [Real.tanh_neg]
  · intro c
    have r : Tendsto (fun h : ℝ => if 0 < h then (1 : ℝ) else if h = 0 then 0 else -1)
        (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun h hh => by
        simp [Set.mem_Ioi.mp hh])
    have := tendsto_nhds_unique r (c.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num at this

end Arche.Lessons.IsingModel.FalseFinite
