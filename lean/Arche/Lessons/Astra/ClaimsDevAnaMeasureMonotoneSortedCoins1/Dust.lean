import Arche.Lessons.RiemannIntegral.Defs

/-! The Smith–Volterra–Cantor dust and the lower and upper sums of its indicator. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Dust
open MeasureTheory Set Filter Topology
open Arche.Lessons.RiemannIntegral.Defs
noncomputable section

/-- Width of one remaining interval and length removed at step n. -/
def w (n : ℕ) : ℝ := ((1/2 : ℝ)^n + (1/4 : ℝ)^n)/2
def gap (n : ℕ) : ℝ := (1/4 : ℝ)^n

lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity
lemma gp (n : ℕ) : 0 < gap n := by unfold gap; positivity
lemma shrink (n : ℕ) : w n = 2 * w (n+1) + gap (n+1) := by
  unfold w gap
  rw [pow_succ, pow_succ]
  ring

/-- After removing the open middle, the next right interval starts at this offset. -/
def offset (n : ℕ) := w (n+1) + gap (n+1)

def starts : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => starts n ∪ (starts n).image (fun x => x + offset n)

def cell (n : ℕ) (x : ℝ) := Icc x (x + w n)
def stage (n : ℕ) := ⋃ x ∈ starts n, cell n x
def F := ⋂ n, stage n

lemma split_cell (n : ℕ) (x : ℝ) :
    cell (n+1) x ∪ cell (n+1) (x + offset n) =
      cell n x \ Ioo (x + w (n+1)) (x + w (n+1) + gap (n+1)) := by
  ext y
  simp only [cell, offset, mem_union, mem_sdiff, mem_Icc, mem_Ioo]
  have := gp (n+1)
  have := wp (n+1)
  rw [shrink n]
  grind

lemma next_stage (n : ℕ) :
    stage (n+1) =
      ⋃ x ∈ starts n, cell n x \ Ioo (x + w (n+1)) (x + w (n+1) + gap (n+1)) := by
  simp_rw [← split_cell]
  ext y
  simp only [stage, starts, mem_iUnion, Finset.mem_union, Finset.mem_image, mem_union]
  grind

lemma decreasing : Antitone stage := by
  apply antitone_nat_of_succ_le
  intro n
  rw [next_stage]
  exact iUnion₂_mono fun x _ => sdiff_subset

lemma first : stage 0 = Icc 0 1 := by norm_num [stage, starts, cell, w]
lemma sub (n : ℕ) : stage n ⊆ Icc 0 1 := first ▸ decreasing (Nat.zero_le n)

lemma sep (n : ℕ) (x y : ℝ) (hx : x ∈ starts n) (hy : y ∈ starts n)
    (lt : x < y) : x + w n + gap n ≤ y := by
  induction n generalizing x y with
  | zero => simp [starts] at hx hy; linarith
  | succ n ih =>
    have rel := shrink n
    have gg : gap (n+1) ≤ gap n := by
      unfold gap
      rw [pow_succ]
      linarith [gp n, show 0 < (1/4 : ℝ)^n by positivity]
    have pos := wp (n+1)
    have g := gp (n+1)
    simp only [starts, Finset.mem_union, Finset.mem_image, offset] at hx hy
    rcases hx with hx | ⟨u,hu,rfl⟩ <;> rcases hy with hy | ⟨v,hv,rfl⟩
    · linarith [ih x y hx hy lt]
    · rcases le_or_gt x v with h | h
      · linarith
      · linarith [ih v x hv hx h]
    · linarith [ih u y hu hy (by linarith)]
    · linarith [ih u v hu hv (by linarith)]

theorem count (n : ℕ) : (starts n).card = 2^n := by
  induction n with
  | zero => simp [starts]
  | succ n ih =>
    have dis : Disjoint (starts n) ((starts n).image fun x => x + offset n) := by
      rw [Finset.disjoint_left]
      intro y hy H
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp H
      have h := sep n x _ hx hy (by unfold offset; linarith [wp (n+1),gp (n+1)])
      unfold offset at h
      linarith [gp n, wp (n+1), shrink n]
    rw [starts, Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (fun x y h => add_right_cancel h), ih, pow_succ]
    ring

lemma cells_disjoint (n : ℕ) : PairwiseDisjoint (↑(starts n) : Set ℝ) (cell n) := by
  intro x hx y hy ne
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  rcases ne.lt_or_gt with h|h
  · linarith [sep n x y hx hy h, gp n, hz.2, hz'.1]
  · linarith [sep n y x hy hx h, gp n, hz'.2, hz.1]

lemma measurable_stage (n : ℕ) : MeasurableSet (stage n) :=
  (starts n).measurableSet_biUnion (fun _ _ => measurableSet_Icc)

lemma size (n : ℕ) : volume.real (stage n) = (1 + (1/2 : ℝ)^n)/2 := by
  unfold stage
  rw [measureReal_biUnion_finset (cells_disjoint n) (fun _ _ => measurableSet_Icc)
    (fun _ _ => measure_Icc_lt_top.ne)]
  have he (x : ℝ) : volume.real (cell n x) = w n := by
    rw [cell, Real.volume_real_Icc_of_le (by linarith [wp n])]
    ring
  simp only [he, Finset.sum_const, nsmul_eq_mul, count, Nat.cast_pow, Nat.cast_ofNat, w]
  rw [← mul_div_assoc, mul_add, ← mul_pow, ← mul_pow]
  norm_num

#check ENNReal.tendsto_toReal
#check integral_indicator_one
#check setIntegral_indicator
#check measureReal_mono
