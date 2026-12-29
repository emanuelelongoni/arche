import Arche.Lessons.Astra.AnaGridComputation3.Smooth
import Arche.Lessons.Astra.AnaGridComputation3.Amp
import Arche.Lessons.Astra.AnaGridComputation3.Grid

noncomputable section
namespace Arche.Lessons.Astra.AnaGridComputation3.Escape
open Grid Smooth Filter Real
open scoped ContDiff

def tailWave (i : ℕ) (x : ℝ) := ∑' j, wave (j+i) x

lemma bound (x : ℝ) (i : ℕ) : ‖wave i x‖ ≤ weight i := by
  rw [wave, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by unfold weight; positivity)]
  exact mul_le_of_le_one_right (by unfold weight; positivity) (Real.abs_cos_le_one _)

lemma series (x : ℝ) : Summable (fun i => wave i x) :=
  Summable.of_norm_bounded summable_weight (bound x)

lemma splitOff (i : ℕ) : tailWave i = fun x => wave i x + tailWave (i+1) x := by
  funext x
  have hh := (summable_nat_add_iff i).mpr (series x)
  simpa [tailWave, Nat.add_assoc, Nat.add_comm 1] using hh.tsum_eq_zero_add

lemma flipWave (i : ℕ) (x : ℝ) : wave i (x+half i) = -1 * wave i x := by
  unfold wave
  rw [phase]
  ring

lemma periodicWave (i j : ℕ) (h : i ≤ j) (x : ℝ) :
    wave j (x+(half i+half i)) = wave j x := by
  induction h using Nat.decreasingInduction generalizing x with
  | self => rw [← add_assoc, flipWave, flipWave]; ring
  | of_succ i hi ih => rw [← twice i, ← add_assoc, ih, ih]

lemma per (i : ℕ) (x : ℝ) : tailWave (i+1) (x+half i) = 1 * tailWave (i+1) x := by
  rw [one_mul, ← twice i]
  exact tsum_congr fun j => periodicWave _ (j+(i+1)) (by omega) x

variable (r h : ℝ) (n : ℕ) (B : ℝ)

lemma decomp (i : ℕ) (x : ℝ) : evolve r h n (tailWave i) x =
    evolve r h n (wave i) x + evolve r h n (tailWave (i+1)) x := by
  rw [splitOff i, Grid.add]

lemma cut (hb : ∀ x, |evolve r h n start x| ≤ B) (i : ℕ) (x : ℝ) :
    |evolve r h n (tailWave i) x| ≤ B := by
  induction i generalizing x with
  | zero => exact hb x
  | succ i ih =>
    have h₁ := abs_le.mp (ih x)
    have h₂ := abs_le.mp (ih (x + half i))
    rw [decomp] at h₁
    rw [decomp, translate r h n _ _ _ (flipWave i), translate r h n _ _ _ (per i)] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma isolate (hb : ∀ x, |evolve r h n start x| ≤ B) (i : ℕ) (x : ℝ) :
    |evolve r h n (wave i) x| ≤ 2*B := by
  have h₁ := abs_le.mp (cut r h n B hb i x)
  have h₂ := abs_le.mp (cut r h n B hb (i+1) x)
  rw [decomp] at h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩


lemma bounded (x : ℝ) : |start x| ≤ ∑' i, weight i := by
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (series x).norm).trans
    ((series x).norm.tsum_le_tsum (bound x) summable_weight)

theorem certificate (hr : 0 < r) (hr' : r ≤ 1) :
    ContDiff ℝ ∞ start ∧ Function.Periodic start (2*π) ∧
    ∀ M : ℝ, ∀ᶠ i : ℕ in atTop,
      let N : ℕ := 2^(i+2)
      let dx := 2*π / (N : ℝ)
      let k := r*dx
      ∃ m : ℕ, m*k ≤ 2*π ∧ ∃ x : ℝ, M < |evolve r dx m start x - start (x-m*k)| := by
  refine ⟨smooth, ?_, ?_⟩
  · intro x
    rw [show 2*π = half 0 + half 0 by simp [half, two_mul]]
    exact tsum_congr fun j => periodicWave 0 j (Nat.zero_le _) x
  intro M
  let C := |M| + ∑' i, weight i
  have hc : 0 ≤ C := add_nonneg (abs_nonneg _) (tsum_nonneg fun i => by unfold weight; positivity)
  filter_upwards [(Amp.growth r hr).eventually (eventually_gt_atTop (4*C))] with i hi
  let N : ℕ := 2^(i+2)
  have dx : 2*π / (N : ℝ) = half (i+1) := by
    unfold N half
    push_cast
    rw [pow_succ 2 (i+1)]
    field_simp
  dsimp only
  refine ⟨N, ?_, ?_⟩
  · change (N : ℝ) * (r * (2*π / (N : ℝ))) ≤ _
    have hn : (0:ℝ) < N := by unfold N; positivity
    field_simp
    nlinarith [Real.pi_pos]
  rw [dx]
  by_contra! hbad
  have hb (x : ℝ) : |evolve r (half (i+1)) N start x| ≤ C := by
    have hh := abs_le.mp (hbad x)
    unfold C N
    have bd := abs_le.mp (bounded (x - (↑(2^(i+2) : ℕ) * (r * half (i+1)))))
    exact abs_le.mpr ⟨by linarith [le_abs_self M], by linarith [le_abs_self M]⟩
  have sq (x : ℝ) : evolve r (half (i+1)) N (wave i) x ^ 2 ≤ (2*C)^2 :=
    sq_le_sq.mpr ((isolate r _ N C hb i x).trans (le_abs_self _))
  have ee := add_le_add (sq 0) (sq (half (i+1)))
  have ee := (energy r N i (weight i)).symm.trans_le ee
  have en : N = 2^(i+1) * 2 := pow_succ _ _
  rw [en, pow_mul, ← mul_pow] at ee
  change 4*C < weight i * (1+r^2)^(2^(i+1) : ℕ) at hi
  nlinarith

end Arche.Lessons.Astra.AnaGridComputation3.Escape
