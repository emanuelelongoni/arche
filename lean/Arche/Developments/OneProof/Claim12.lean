import Arche.Developments.OneProof.Room
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim12

/-!
Certificate for the claim `m12` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
section "An equation you have not seen".
-/

open Filter Topology Metric BoundedContinuousFunction

/-- The distance of `x` to the nearest whole number. -/
noncomputable def s (x : ℝ) : ℝ := infDist x (Set.range ((↑) : ℤ → ℝ))

/-- The infimum is reached: the nearest whole number is `round x`. -/
theorem s_eq (x : ℝ) : s x = |x - round x| := by
  apply le_antisymm
  · exact (infDist_le_dist_of_mem (Set.mem_range_self (round x))).trans (Real.dist_eq _ _).le
  · refine (le_infDist (Set.range_nonempty _)).2 ?_
    rintro _ ⟨z, rfl⟩
    exact round_le x z

theorem s_continuous : Continuous s := continuous_infDist_pt _

theorem s_add_one (x : ℝ) : s (x + 1) = s x := by
  rw [s_eq, s_eq, round_add_one]
  push_cast
  congr 1
  ring

theorem s_bound (x : ℝ) : ‖s x‖ ≤ 1 := by
  rw [s_eq, Real.norm_eq_abs, abs_abs]
  exact (abs_sub_round x).trans (by norm_num)

/-- The step: `(step f)(x) = s(x) + f(2x)/2`. -/
noncomputable def step (f : ℝ → ℝ) (x : ℝ) : ℝ := s x + f (2 * x) / 2

/-- What the equation asks of a function. -/
def Solves (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f (x + 1) = f x) ∧ ∀ x, f x = s x + f (2 * x) / 2

/-- The places of the walk from `0`. -/
theorem walk (k : ℕ) (x : ℝ) :
    step^[k] (fun _ => 0) x = ∑ i ∈ Finset.range k, s (2 ^ i * x) / 2 ^ i := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', step, ih, Finset.sum_range_succ', add_comm,
      Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ, mul_assoc, div_div]
    · simp

/-- The points of the space: the bounded continuous functions with `f(x + 1) = f(x)`, with the
largest gap as distance. (Continuous functions with `f(x + 1) = f(x)` are bounded.) -/
abbrev Points := {f : ℝ →ᵇ ℝ // ∀ x, f (x + 1) = f x}

theorem complete : CompleteSpace Points := by
  have : IsClosed {f : ℝ →ᵇ ℝ | ∀ x, f (x + 1) = f x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
  exact this.completeSpace_coe

/-- The step on the space. -/
noncomputable def T (f : Points) : Points :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (step f.1)
    (by have := s_continuous; unfold step; fun_prop) (1 + ‖f.1‖) fun x => by
      have a := s_bound x
      have b := f.1.norm_coe_le_norm (2 * x)
      have c := norm_nonneg (f.1 (2 * x))
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, Real.norm_ofNat]
      linarith, fun x => by
      change step f.1 (x + 1) = step f.1 x
      rw [step, step, s_add_one, show 2 * (x + 1) = 2 * x + 1 + 1 by ring, f.2, f.2]⟩

/-- The step has the factor `1/2`. -/
theorem half (f g : Points) : dist (T f) (T g) ≤ 1 / 2 * dist f g := by
  refine (dist_le (by positivity)).2 fun x => ?_
  have := dist_coe_le_dist (f := f.1) (g := g.1) (2 * x)
  change dist (step f.1 x) (step g.1 x) ≤ 1 / 2 * dist f.1 g.1
  rw [Real.dist_eq] at this ⊢
  rw [step, step, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_two]
  linarith

/-- The claim `m12`. -/
theorem certificate :
    ∃ f : ℝ → ℝ,
      -- exactly one continuous solution
      Solves f ∧ (∀ g, Solves g → g = f) ∧
      -- the sums `s(x) + s(2x)/2 + ⋯ + s(2ᵏx)/2ᵏ` tend to it uniformly
      TendstoUniformly (fun k x => ∑ i ∈ Finset.range (k + 1), s (2 ^ i * x) / 2 ^ i) f atTop ∧
      -- and they are the places of the walk from `0`
      ∀ k x, step^[k + 1] (fun _ => 0) x =
        ∑ i ∈ Finset.range (k + 1), s (2 ^ i * x) / 2 ^ i := by
  have := complete
  have : Nonempty Points := ⟨⟨0, fun _ => rfl⟩⟩
  obtain ⟨f, fix, uniq, lim⟩ := Room.banach' (by norm_num : (1 / 2 : ℝ) < 1) T half
  refine ⟨f.1, ⟨f.1.continuous, f.2, fun x => ?_⟩, fun g hg => ?_, ?_, fun k => walk (k + 1)⟩
  · exact (DFunLike.congr_fun (congrArg Subtype.val fix) x).symm
  · obtain ⟨C, hC⟩ := (Function.Periodic.isBounded_of_continuous (f := g) (c := 1) hg.2.1
      one_ne_zero hg.1).exists_norm_le
    let G : Points := ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hg.1 C
      fun x => hC _ (Set.mem_range_self x), hg.2.1⟩
    have e : T G = G := Subtype.ext (BoundedContinuousFunction.ext fun x => (hg.2.2 x).symm)
    exact congrArg (fun F : Points => (F.1 : ℝ → ℝ)) (uniq G e)
  · have places (k : ℕ) : ((T^[k] ⟨0, fun _ => rfl⟩ : Points).1 : ℝ → ℝ) =
        step^[k] (fun _ => 0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    have u := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      ((continuous_subtypeVal.tendsto f).comp
        ((tendsto_add_atTop_iff_nat 1).2 (lim ⟨0, fun _ => rfl⟩)))
    intro v hv
    filter_upwards [u v hv] with k hk x
    rw [← walk, ← places]
    exact hk x

end Arche.Developments.OneProof.Claim12
