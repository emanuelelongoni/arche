import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Averages
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Sequences

/-! The metres up and down are the mean absolute slope. The cost of the
next halving is controlled by a discrete summation-by-parts identity. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Ridge

open Filter Topology Finset
open Shared Averages

local notation "E" => avg (1/2)
local notation "M" => size (1/2)

def rise (r : ℝ) (n : ℕ) :=
  ∑ j ∈ range (2^n), |roof r (node n (j+1)) - roof r (node n j)|

lemma variation (r : ℝ) (n : ℕ) : rise r n = size r n := by
  rw [rise, size, avg, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [Shared.slope, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^n),
    mul_div_cancel_left₀ _ (by positivity)]

lemma split (n : ℕ) (g : ℝ → ℝ) :
    E (n+1) g = E n (fun x => (g (x+1) + g (x-1))/2) := by
  simpa only [show (2:ℝ)*(1/2) = 1 by norm_num, one_pow] using
    Averages.next (r := 1/2) (by norm_num) (by norm_num) n g

/-- Average x f(x) by singling out one of the n+1 equal steps. -/
lemma parts (n : ℕ) (f : ℝ → ℝ) :
    E (n+1) (fun x => x*f x) = (n+1:ℝ) * E n (fun x => (f (x+1) - f (x-1))/2) := by
  induction n generalizing f with
  | zero =>
    rw [split, avg_zero, avg_zero]
    push_cast
    ring
  | succ n ih =>
    let g (x : ℝ) := (f (x+1) + f (x-1))/2
    let d (x : ℝ) := (f (x+1) - f (x-1))/2
    have e (x : ℝ) : ((x+1)*f (x+1) + (x-1)*f (x-1))/2 = x*g x + d x := by
      unfold g d; ring
    have swap : E n (fun x => (g (x+1) - g (x-1))/2) = E (n+1) d := by
      rw [split]
      congr 1
      funext x
      unfold g d
      ring_nf
    rw [split (n+1)]
    simp_rw [e]
    rw [avg_add, ih g, swap, Nat.cast_succ]
    change _ = _ * E (n+1) d
    ring

lemma square (n : ℕ) : second (1/2) n = n := by
  induction n with
  | zero => simp [second, avg_zero]
  | succ n ih =>
    rw [second_next (by norm_num) (by norm_num), ih]
    norm_num

lemma upper (n : ℕ) : M n ≤ Real.sqrt n := by
  let c := M n
  have cmp (x : ℝ) : 2*c * |x| ≤ x^2 + c^2 := by
    nlinarith only [sq_nonneg (|x|-c), sq_abs x]
  have h := avg_mono (r := 1/2) (n := n) cmp
  rw [avg_mul, avg_add, avg_const] at h
  change 2*c*c ≤ second (1/2) n + c^2 at h
  rw [square] at h
  apply Real.le_sqrt_of_sq_le
  change c^2 ≤ _
  nlinarith

def direction (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma abs_dir (x : ℝ) : x * direction x = |x| := by
  unfold direction
  split
  · rw [mul_one, abs_of_nonneg (by assumption)]
  · rw [abs_of_neg (by linarith)]; ring

lemma gain (x : ℝ) :
    |x| ≤ (|x+1| + |x-1|)/2 ∧
    (|x+1| + |x-1|)/2 ≤ |x| + (direction (x+1) - direction (x-1))/2 := by
  simp only [direction, abs_eq_max_neg, max_def]
  split_ifs <;> constructor <;> linarith

lemma mono (n : ℕ) : M n ≤ M (n+1) := by
  rw [size, size, split]
  exact avg_mono fun x => (gain x).1

lemma addition (n : ℕ) : M (n+1) - M n ≤ 1 / Real.sqrt ((n:ℝ)+1) := by
  have h := avg_mono (r := 1/2) (n := n) fun x => (gain x).2
  rw [avg_add, ← split n (fun x => |x|)] at h
  have p := parts n direction
  simp_rw [abs_dir] at p
  have pos : 0 < (n:ℝ)+1 := by positivity
  have sp := Real.sqrt_pos.mpr pos
  have h' := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h) pos.le
  rw [← p] at h'
  have u := upper (n+1)
  rw [Nat.cast_add, Nat.cast_one] at u
  apply le_of_mul_le_mul_left _ pos
  exact (h'.trans u).trans_eq (by
    rw [mul_one_div, eq_div_iff sp.ne']
    exact Real.mul_self_sqrt pos.le)

lemma additions :
    Tendsto (fun n => M (n+1) - M n) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (a.const_div_atTop 1) (fun n => sub_nonneg.mpr (mono n)) addition

/-- A left half followed by a right half restores the initial slope. -/
lemma flat (q : ℕ) :
    ∃ j ∈ range (2^(2*q)), Shared.slope (1/2) (2*q) j = 0 := by
  induction q with
  | zero => exact ⟨0, by decide, start _⟩
  | succ q ih =>
    obtain ⟨j, hj, hz⟩ := ih
    rw [show 2*(q+1) = 2*q+1+1 by omega]
    refine ⟨2*(2*j)+1, ?_, ?_⟩
    · rw [mem_range] at hj ⊢
      rw [pow_succ, pow_succ]
      omega
    · rw [right (by norm_num) (by norm_num), left (by norm_num) (by norm_num), hz]
      norm_num

lemma strict (q : ℕ) : M (2*q) < M (2*q+1) := by
  rw [size, size, split, avg, avg]
  apply div_lt_div_of_pos_right _ (by positivity)
  obtain ⟨j, hj, hz⟩ := flat q
  exact sum_lt_sum (fun _ _ => (gain _).1) ⟨j, hj, by rw [hz]; norm_num⟩

/-- The ridge is sampled at 4^q equal strides, as in the reading. -/
def walk (q : ℕ) := rise (1/2) (2*q)

lemma walk_eq (q : ℕ) : walk q = M (2*q) := variation _ _

lemma grows_walk : Tendsto walk atTop atTop := by
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  exact ((grows (r := 1/2) le_rfl (by norm_num)).comp t).congr'
    (Eventually.of_forall fun q => (walk_eq q).symm)

lemma walk_steps : (∀ q, walk q < walk (q+1)) ∧
    Tendsto (fun q => walk (q+1) - walk q) atTop (𝓝 0) := by
  constructor
  · intro q
    rw [walk_eq, walk_eq, show 2*(q+1) = 2*q+1+1 by omega]
    exact (strict q).trans_le (mono _)
  · have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
    have d := (additions.comp ((tendsto_add_atTop_nat 1).comp t)).add (additions.comp t)
    rw [add_zero] at d
    refine d.congr' (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply, walk_eq, show 2*(q+1) = 2*q+1+1 by omega]
    ring

/-- Neither proposed conclusion follows. The actual ridge walk, with
every stride quartered from one measurement to the next, is unbounded. -/
theorem shrinking_additions :
    Sequences.SmallSteps Sequences.up ∧
    (∀ n, Sequences.diff Sequences.up n =
      1 / (Sequences.up (n+1) + Sequences.up n)) ∧
    Tendsto Sequences.up atTop atTop ∧
    Sequences.SmallSteps Sequences.below ∧
    (∀ n, 1 ≤ n → Sequences.below n < 1) ∧
    Sequences.SmallSteps walk ∧ Tendsto walk atTop atTop :=
  ⟨Sequences.root_steps, Sequences.rationalize, Sequences.rises,
    Sequences.bounded_steps, Sequences.below_one,
    ⟨fun n _ => walk_steps.1 n, walk_steps.2⟩, grows_walk⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Ridge
