import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Meetings
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Returns

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Comb
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal

def p (n : ℕ) (x y : V) := C.P n (δ y) x

lemma pos (n : ℕ) (x y : V) : 0 ≤ p n x y := C.nn n (δ_nn y) x

lemma one (x y : V) :
    p 1 y x = ∑ z ∈ nb comb x, (1/(deg comb z:ℝ)) * δ z y := by
  change (∑ z ∈ nb comb y, δ x z) / (deg comb y:ℝ) = _
  simp only [δ,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_nb]
  by_cases h : comb.Adj y x
  · simp [h,h.symm]
  · simp [h,show ¬comb.Adj x y from fun e => h e.symm]

lemma last (n : ℕ) (x y : V) :
    p (n+1) y x = ∑ z ∈ nb comb x, (1/(deg comb z:ℝ)) * p n y z := by
  rw [p,Rule.plus]
  have e : C.P 1 (δ x) = fun w => ∑ z ∈ nb comb x, (1/(deg comb z:ℝ)) * δ z w :=
    funext fun w => one x w
  rw [e,C.sum n _ (fun z w => (1/(deg comb z:ℝ)) * δ z w)]
  exact Finset.sum_congr rfl fun z _ => C.mul _ _ _ _

/-- Reverse a path one edge at a time. Only the degrees at the two
endpoints differ between the forward and backward products. -/
lemma balance (n : ℕ) (x y : V) :
    (deg comb x:ℝ) * p n x y = (deg comb y:ℝ) * p n y x := by
  induction n generalizing x y with
  | zero =>
    by_cases h : x = y
    · subst y; rfl
    simp [p,δ,h,Ne.symm h]
  | succ n ih =>
    rw [last n x y,mul_sum]
    change (deg comb x:ℝ) * ((∑ z ∈ nb comb x, p n z y)/(deg comb x:ℝ)) = _
    have hp : (0:ℝ) < deg comb x := by exact_mod_cast dpos x
    rw [mul_div_cancel₀ _ hp.ne']
    refine Finset.sum_congr rfl fun z _ => ?_
    have hq : (0:ℝ) < deg comb z := by exact_mod_cast dpos z
    rw [mul_left_comm,← ih z y]
    field_simp

lemma compare (n : ℕ) (v z : V) : p n z v ≤ 2 * p n v z := by
  have t := balance n z v
  have a : (2:ℝ) ≤ deg comb z := by rw [degree]; split <;> norm_num
  have b : (deg comb v:ℝ) ≤ 4 := by rw [degree]; split <;> norm_num
  linarith [mul_le_mul_of_nonneg_right a (pos n z v), mul_le_mul_of_nonneg_right b (pos n v z)]

lemma twice (n : ℕ) (v : V) : p (2*n) v v ≤ 2 * D.P n met (v,v) := by
  have e : D.P n met (v,v) = C.P n (fun z => p n v z) v := by
    rw [product]
    have eq (z : V) : (fun y => met (z,y)) = δ z := by
      funext y
      simp only [met,δ,eq_comm (a := z) (b := y)]
    simp_rw [eq]
    rfl
  rw [e,← Rule.mul, two_mul,p,Rule.plus]
  exact C.mono _ (compare n v) v

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {v : V} {X Y : ℕ → Ω → V}

lemma at_home (h : IsWalk comb v μ X) (n : ℕ) :
    μ.real {ω | X n ω = v} = p n v v := by
  refine (Paths.at_time h dpos {v} n).trans ?_
  unfold p
  apply congrArg (fun f => C.P n f v)
  funext y
  by_cases e : y = v <;> simp [e,δ]

lemma odd (h : IsWalk comb v μ X) (n : ℕ) : p (2*n+1) v v = 0 := by
  rw [← at_home h,measureReal_def]
  have hh : ∀ᵐ ω ∂μ, X (2*n+1) ω ≠ v := by
    filter_upwards [Routes.parity h] with ω a e
    have ht := a (2*n+1)
    rw [e] at ht
    omega
  rw [show μ {ω | X (2*n+1) ω = v} = 0 by simpa using ae_iff.mp hh, ENNReal.toReal_zero]

lemma divergent (h : IsWalk comb v μ X) : ¬Summable (fun n => p n v v) := by
  have := h.prob
  have inf : (∫⁻ ω, ({k | X k ω ∈ ({v} : Set V)}.encard : ℝ≥0∞) ∂μ) = ∞ := by
    calc
      _ = ∫⁻ _ω, (∞ : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [Returns.infinite h] with ω ht
        change ({k | X k ω = v}.encard : ℝ≥0∞) = ∞
        rw [Set.encard_eq_top_iff.mpr ht, ENat.toENNReal_top]
      _ = _ := by simp
  rw [Paths.visits h dpos] at inf
  intro s
  apply s.tsum_ofReal_ne_top
  refine Eq.trans (tsum_congr fun n => congrArg ENNReal.ofReal ?_) inf
  exact (at_home h n).symm.trans (Paths.at_time h dpos {v} n)

lemma met_nn (z : V × V) : 0 ≤ met z := by unfold met; split <;> norm_num

theorem mean (h : IsWalk comb v μ X) (k : IsWalk comb v μ Y)
    (i : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ) :
    (∫⁻ ω, ({n | X n ω = Y n ω}.encard : ℝ≥0∞) ∂μ) = ∞ := by
  have eq : (fun z => if z ∈ diag then (1:ℝ) else 0) = met := by
    funext z
    by_cases hz : z.1 = z.2 <;> simp [diag,met,hz]
  change (∫⁻ ω, ({n | Paths.both X Y n ω ∈ diag}.encard : ℝ≥0∞) ∂μ) = ∞
  rw [Paths.visits (Paths.two h k i) ppos diag,eq]
  by_contra ht
  have s : Summable (fun n => D.P n met (v,v)) := by
    simpa only [ENNReal.toReal_ofReal (D.nn _ met_nn _)] using ENNReal.summable_toReal ht
  apply divergent h
  apply Summable.even_add_odd
  · exact Summable.of_nonneg_of_le (fun n => pos _ v v) (fun n => twice n v) (s.mul_left 2)
  · simpa only [odd h] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))

/-- Two walkers on the comb. The last part counts the actual equalities
of the two paths, with the time-zero meeting included. -/
theorem certificate :
    (∀ (v : V) (X : ℕ → Ω → V), IsWalk comb v μ X →
      ∀ᵐ ω ∂μ, {n | X n ω = v}.Infinite) ∧
    (∀ (v w : V) (X Y : ℕ → Ω → V), IsWalk comb v μ X → IsWalk comb w μ Y →
      IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ →
      ∀ᵐ ω ∂μ, {n | X n ω = Y n ω}.Finite) ∧
    (∀ (v : V) (X Y : ℕ → Ω → V), IsWalk comb v μ X → IsWalk comb v μ Y →
      IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ →
      (∫⁻ ω, ({n | X n ω = Y n ω}.encard : ℝ≥0∞) ∂μ) = ∞) :=
  ⟨fun _ _ => Returns.infinite, fun _ _ _ _ => Meetings.finite, fun _ _ _ => mean⟩

example : p 1 (0,0) (1,0) = 1/4 := by
  rw [p,Cstep]
  norm_num [δ]
example : D.P 1 reward ((0,0),(0,0)) = 1/4 := by
  rw [product]
  norm_num [Cstep, reward, ht, weight]

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Comb
