import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Lower
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Upper
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Routes
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Paths

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Meetings
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal

lemma forward (t : ℕ) (z : V × V) :
    total (t+1) z = D.P 1 (total t) z + reward z := by
  unfold total
  rw [Finset.sum_range_succ', Rule.zero, D.sum 1 _ (fun n => D.P n reward)]
  simp_rw [← Rule.plus, add_comm 1]

lemma at_hit {z : V × V} (h : z ∈ diag) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, 1/23 * w pair diag ∅ n z ≤ total t z := by
  rcases z with ⟨x,y⟩
  change x = y at h
  subst y
  filter_upwards [eventually_ge_atTop (ht x^2 / 8 + 1)] with t ht'
  apply le_trans _ ((Lower.promise x).trans (total_mono (x,x) ht'))
  exact mul_le_of_le_one_right (by norm_num) (w_mem _ _).2

/-- Stop the first-step recursion as soon as the pair hits the diagonal.
For each finite search horizon a sufficiently long finite sum pays for
every possible first hit, by Step 5 at the vertex of that hit. -/
lemma first (n : ℕ) (z : V × V) :
    ∀ᶠ t : ℕ in atTop, 1/23 * w pair diag ∅ n z ≤ total t z := by
  induction n generalizing z with
  | zero =>
    by_cases h : z ∈ diag
    · exact at_hit h _
    filter_upwards with t
    simp only [w,Set.notMem_empty,h,ite_false,mul_zero]
    exact sum_nonneg fun m _ => D.nn m reward_nn z
  | succ n ih =>
    by_cases h : z ∈ diag
    · exact at_hit h _
    have ev := D.eventual 1 (f := fun u => 1/23 * w pair diag ∅ n u) (g := total) ih z
    filter_upwards [eventually_ge_atTop 1,(tendsto_sub_atTop_nat 1).eventually ev] with t ht he
    have e : w pair diag ∅ (n+1) z = D.P 1 (w pair diag ∅ n) z := by
      simp only [w, Set.notMem_empty, h, ite_false]
      rfl
    rw [Rule.mul] at he
    rw [e, ← Nat.sub_add_cancel ht,forward]
    exact he.trans (le_add_of_nonneg_right (reward_nn z))

lemma tail {z : V × V} (fin : Summable (fun n => D.P n reward z)) (N : ℕ) :
    1/23 * D.P N (W pair diag ∅) z ≤ ∑' k, D.P (k+N) reward z := by
  apply le_of_tendsto' ((D.lim N (f := w pair diag ∅) (g := W pair diag ∅) w_lim z).const_mul _)
  intro n
  obtain ⟨t,ht⟩ := (D.eventual N (f := fun u => 1/23 * w pair diag ∅ n u)
    (g := total) (first n) z).exists
  unfold total at ht
  rw [Rule.mul, D.sum N _ (fun i => D.P i reward)] at ht
  simp_rw [← Rule.plus,add_comm N] at ht
  exact ht.trans (((summable_nat_add_iff N).mpr fin).sum_le_tsum (range t)
    (fun k _ => D.nn _ reward_nn z))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {u v : V} {X Y : ℕ → Ω → V}

lemma eventually_apart {z : V × V} {Z : ℕ → Ω → V × V} (H : IsWalk pair z μ Z)
    (fin : Summable (fun n => D.P n reward z)) :
    ∀ᵐ ω ∂μ, {n | Z n ω ∈ diag}.Finite := by
  have := H.prob
  let E := {ω | ¬ {n | Z n ω ∈ diag}.Finite}
  have bound : 1/23 * μ.real E ≤ 0 := by
    refine ge_of_tendsto' (tendsto_sum_nat_add fun n => D.P n reward z) fun N => ?_
    have h : E ⊆ Reach Z diag ∅ N := fun ω hω => (Paths.late Z diag ω).mp hω N
    have b := measureReal_mono (μ := μ) h
    rw [Paths.reach H ppos] at b
    exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 1/23)).trans (tail fin N)
  apply ae_iff.mpr
  change μ E = 0
  exact (measureReal_eq_zero_iff).mp (le_antisymm (by linarith) measureReal_nonneg)

/-- Steps 2 and 6. Different colours cannot meet. For like colours
transfer summability from the origin, then take tails. -/
theorem finite (h : IsWalk comb u μ X) (k : IsWalk comb v μ Y)
    (i : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ) :
    ∀ᵐ ω ∂μ, {n | X n ω = Y n ω}.Finite := by
  by_cases e : Routes.colour u = Routes.colour v
  · exact eventually_apart (Paths.two h k i) (Routes.transfer e Upper.finite)
  filter_upwards [Routes.parity h,Routes.parity k] with ω a b
  refine Set.finite_empty.subset fun n hn => ?_
  have t := a n
  rw [show X n ω = Y n ω from hn,b n] at t
  unfold Routes.colour at e t
  omega

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Meetings
