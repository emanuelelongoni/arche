import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Phases
import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Remainder

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Jumps
open Arche.Lessons.FourierPointwise.Shared
open MeasureTheory Filter Topology Set
open scoped Real

/-- N + 1 closed intervals in one period. The two endpoints represent one cut. -/
structure Cuts where
  N : ℕ
  t : ℕ → ℝ
  start : t 0 = 0
  stop : t (N+1) = 1
  inc : StrictMonoOn t (Iic (N+1))

abbrev Pieces := ℕ → ℝ → ℂ

namespace Cuts

variable (p : Cuts)

def indices := Finset.range (p.N+1)
def panel (i : ℕ) := Icc (p.t i) (p.t (i+1))

lemma lt {i : ℕ} (hi : i ∈ p.indices) : p.t i < p.t (i+1) := by
  have h := Finset.mem_range.mp hi
  exact p.inc h.le h (Nat.lt_succ_self _)

def Regular (F : Pieces) := ∀ i ∈ p.indices, ContinuousOn (F i) (p.panel i)

def Diff (F G : Pieces) := ∀ i ∈ p.indices, ∀ x ∈ Ioo (p.t i) (p.t (i+1)),
  HasDerivAt (F i) (G i x) x

def Represents (f : ℝ → ℂ) (F : Pieces) :=
  ∀ i ∈ p.indices, EqOn f (F i) (Ioo (p.t i) (p.t (i+1)))

def total (F : Pieces) (n : ℤ) :=
  ∑ i ∈ p.indices, ∫ x in p.t i..p.t (i+1), F i x * wave (-n) x

def jump (F : Pieces) (i : ℕ) :=
  F i (p.t i) - if i = 0 then F p.N 1 else F (i-1) (p.t i)

def HasJump (F : Pieces) := ∃ i ∈ p.indices, p.jump F i ≠ 0

def boundary (F : Pieces) (n : ℤ) :=
  ∑ i ∈ p.indices, p.jump F i * wave (-n) (p.t i)

def k : ℂ := 2 * π * Complex.I

lemma combine {f : ℝ → ℂ} {F : Pieces} (h : p.Represents f F) (c : p.Regular F) (n : ℤ) :
    p.total F n = coeff f n := by
  have eq (i : ℕ) (hi : i ∈ p.indices) :
      EqOn (fun x => f x * wave (-n) x) (fun x => F i x * wave (-n) x)
        (Set.uIoo (p.t i) (p.t (i+1))) := by
    rw [Set.uIoo_of_le (p.lt hi).le]
    exact fun x hx => congrArg (· * wave (-n) x) (h i hi hx)
  have int (i : ℕ) (hi : i < p.N+1) : IntervalIntegrable (fun x => f x * wave (-n) x)
      volume (p.t i) (p.t (i+1)) := by
    have mem : i ∈ p.indices := Finset.mem_range.mpr hi
    rw [intervalIntegrable_congr_uIoo (eq i mem)]
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (p.lt mem).le]
    exact (c i mem).mul (wave_cont _).continuousOn
  have e := intervalIntegral.sum_integral_adjacent_intervals (a := p.t) int
  rw [p.start,p.stop] at e
  exact (Finset.sum_congr rfl fun i hi => (intervalIntegral.integral_congr_uIoo (eq i hi)).symm).trans e

lemma parts {F G : Pieces} (c : p.Regular F) (d : p.Regular G) (h : p.Diff F G)
    (n : ℤ) (i : ℕ) (hi : i ∈ p.indices) :
    k * n * (∫ x in p.t i..p.t (i+1), F i x * wave (-n) x) =
    (∫ x in p.t i..p.t (i+1), G i x * wave (-n) x) +
    (F i (p.t i) * wave (-n) (p.t i) - F i (p.t (i+1)) * wave (-n) (p.t (i+1))) := by
  have dw (x : ℝ) : HasDerivAt (wave (-n)) (-(k * n) * wave (-n) x) x := by
    have e := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (k * ((-n : ℤ) : ℂ))).cexp
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at e
    rw [mul_comm, show -(k * n) = k * ((-n : ℤ) : ℂ) by simp]
    exact e
  have le := (p.lt hi).le
  have gi : ContinuousOn (G i) (Set.uIcc (p.t i) (p.t (i+1))) := by
    rw [Set.uIcc_of_le le]
    exact d i hi
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := F i) (v := wave (-n)) (u' := G i) (v' := fun x => -(k*n) * wave (-n) x)
    (by rw [Set.uIcc_of_le le]; exact c i hi) (wave_cont _).continuousOn
    (by rw [min_eq_left le,max_eq_right le]; exact h i hi) (fun x _ => dw x)
    gi.intervalIntegrable ((continuous_const.mul (wave_cont _)).intervalIntegrable _ _)
  simp_rw [mul_left_comm (F i _) (-(k*n)), intervalIntegral.integral_const_mul] at e
  linear_combination -e

lemma main {F G : Pieces} (c : p.Regular F) (d : p.Regular G) (h : p.Diff F G) (n : ℤ) :
    k * n * p.total F n = p.total G n + p.boundary F n := by
  unfold total boundary
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_congr (s₁ := p.indices) rfl (p.parts c d h n), Finset.sum_add_distrib]
  congr 1
  unfold jump indices
  simp only [sub_mul, Finset.sum_sub_distrib]
  apply congrArg (fun z : ℂ => (∑ i ∈ Finset.range (p.N+1), F i (p.t i) * wave (-n) (p.t i)) - z)
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i =>
    (if i = 0 then F p.N 1 else F (i-1) (p.t i)) * wave (-n) (p.t i))]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, p.start, p.stop, wave_at, mul_one]
  rw [show wave (-n) 1 = 1 by simpa using wave_per (-n) 0, mul_one]

lemma nonzero {F : Pieces} (h : p.HasJump F) : ¬ Tendsto (p.boundary F) atTop (𝓝 0) := by
  refine Phases.indexed p.indices p.t ?_ ?_ (p.jump F) h
  · intro i hi
    have e := Finset.mem_range.mp hi
    exact ⟨p.start ▸ (p.inc.monotoneOn (Nat.zero_le _) e.le (Nat.zero_le i)),
      p.stop ▸ p.inc e.le (Set.mem_Iic.mpr le_rfl) e⟩
  · exact p.inc.injOn.mono fun i hi => (Finset.mem_range.mp hi).le

lemma decays (F : Pieces) : Tendsto (p.total F) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum p.indices
    (fun i hi => Remainder.decay _ _ (p.lt hi).le (F i))

def OrderSize (a : ℤ → ℂ) :=
  (∃ C : ℝ, ∀ n : ℤ, ‖a n‖ ≤ C) ∧ ¬ Tendsto a atTop (𝓝 0)

lemma scale {a b : ℤ → ℂ} {z : ℂ} (hz : z ≠ 0) (e : ∀ n, z * a n = b n)
    (hb : OrderSize b) : OrderSize a := by
  obtain ⟨⟨C,h⟩,l⟩ := hb
  refine ⟨⟨C / ‖z‖, fun n => ?_⟩, fun t => l ?_⟩
  · rw [le_div_iff₀ (norm_pos_iff.mpr hz), mul_comm, ← norm_mul, e]
    exact h n
  · simpa only [mul_zero] using (t.const_mul z).congr e

lemma detected {F G : Pieces} (c : p.Regular F) (d : p.Regular G) (h : p.Diff F G)
    (j : p.HasJump F) : OrderSize (fun n => (n : ℂ) * p.total F n) := by
  apply scale (z := k) (b := fun n => p.total G n + p.boundary F n)
    (by simp [k,Real.pi_ne_zero]) (fun n => by rw [← mul_assoc, p.main c d h])
  constructor
  · refine ⟨(∑ i ∈ p.indices, ∫ x in p.t i..p.t (i+1), ‖G i x‖) +
        ∑ i ∈ p.indices, ‖p.jump F i‖, fun n => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
        Remainder.bound _ _ (p.lt hi).le _ (d i hi) n)
    · unfold boundary
      simpa only [norm_mul, wave_norm, mul_one] using
        norm_sum_le p.indices (fun i => p.jump F i * wave (-n) (p.t i))
  · intro t
    apply p.nonzero j
    simpa only [add_sub_cancel_left, sub_zero] using t.sub (p.decays G)


lemma glue {f : ℝ → ℂ} {F : Pieces} (per : Function.Periodic f 1) (cf : Continuous f)
    (rep : p.Represents f F) (c : p.Regular F) (n : ℤ) : p.boundary F n = 0 := by
  have eq (i : ℕ) (hi : i ∈ p.indices) : EqOn f (F i) (p.panel i) :=
    (rep i hi).of_subset_closure cf.continuousOn (c i hi) Ioo_subset_Icc_self (by
      rw [closure_Ioo (p.lt hi).ne]; exact Subset.rfl)
  have last : p.N ∈ p.indices := Finset.mem_range.mpr (Nat.lt_succ_self _)
  apply Finset.sum_eq_zero
  intro i hi
  rw [jump, ← eq i hi (left_mem_Icc.mpr (p.lt hi).le)]
  cases i with
  | zero =>
    have e := eq p.N last (right_mem_Icc.mpr (p.lt last).le)
    rw [p.stop] at e
    simp [p.start, ← e, show f 1 = f 0 by simpa using per 0]
  | succ i =>
    have mem : i ∈ p.indices := Finset.mem_range.mpr
      (lt_trans (Nat.lt_succ_self _) (Finset.mem_range.mp hi))
    simp [← eq i mem (right_mem_Icc.mpr (p.lt mem).le)]

/-- F, G, H give the continuous extensions of the function and its first
two derivatives on each closed panel. Values of f at the cuts may be arbitrary. -/
theorem certificate {f : ℝ → ℂ} {F G H : Pieces} (per : Function.Periodic f 1)
    (rep : p.Represents f F) (c : p.Regular F) (d : p.Regular G) (e : p.Regular H)
    (df : p.Diff F G) (dg : p.Diff G H) :
    (p.HasJump F → OrderSize (fun n : ℤ => (n:ℂ) * coeff f n)) ∧
    (Continuous f → p.HasJump G → OrderSize (fun n : ℤ => (n:ℂ)^2 * coeff f n)) := by
  have eq : p.total F = coeff f := funext (p.combine rep c)
  constructor
  · rw [← eq]
    exact p.detected c d df
  · intro cf j
    apply scale (z := k) (by simp [k,Real.pi_ne_zero]) _ (p.detected d e dg j)
    intro n
    have r := p.main c d df n
    rw [eq, p.glue per cf rep c n, add_zero] at r
    rw [← r]
    ring

end Cuts
end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Jumps
