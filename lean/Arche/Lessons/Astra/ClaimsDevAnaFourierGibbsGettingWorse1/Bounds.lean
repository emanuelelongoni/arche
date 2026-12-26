import Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Profile
import Arche.Lessons.FourierPointwise.Jump
import Arche.Lessons.FourierPointwise.FejerLebesgue
open MeasureTheory Filter Topology Set
open scoped Real
open Arche.Lessons.FourierPointwise Shared Jump Kernel Gibbs
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Bounds

theorem jump {c : ℝ} {g : ℝ → ℝ} {f : ℝ → ℂ}
    (hf : Function.Periodic f 1) (hfg : ∀ x ∈ Ioo c (c+1), f x = (g x : ℂ))
    (hd : ContDiffOn ℝ 1 g (Icc c (c+1))) :
    Tendsto (fun N : ℕ => S f N (c + 1/(2*N))) atTop
      (𝓝 ((g c + (G - 1/2) * (g c - g (c+1)) : ℝ) : ℂ)) := by
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hg : ∀ x ∈ Icc c (c+1), ∀ y ∈ Icc c (c+1), |g x - g y| ≤ L * |x - y| :=
    fun _ hx _ hy => by simpa [Real.dist_eq] using hL.dist_le_mul _ hx _ hy
  have per : Function.Periodic (fun x => (h g c x : ℂ)) 1 := fun x => by simp only [h_per g c x]
  have uni := (Absolutely.absolutely per (L := L + |g c - g (c+1)|) (α := 1) (by norm_num) fun x y => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.rpow_one]; exact h_lip hg x y).2
  have cont : Continuous fun x => (h g c x : ℂ) := Complex.continuous_ofReal.comp (h_cont hg)
  have dz : Tendsto (fun N : ℕ => 1 / (2*N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have xs : Tendsto (fun N : ℕ => c + 1 / (2*N : ℝ)) atTop (𝓝 c) := by simpa using dz.const_add c
  have a := uni.tendsto_comp cont.continuousAt xs
  have b := ((Complex.continuous_ofReal.tendsto _).comp Profile.first).const_mul ((g c - g (c+1) : ℝ) : ℂ)
  have hc : h g c c = g c - (g c - g (c+1)) / 2 := by simp [h, rest]; ring
  have lim : Tendsto (fun N : ℕ => S f N (c + 1/(2*N))) atTop
      (𝓝 ((g c + (Gibbs.G - 1/2) * (g c - g (c+1)) : ℝ) : ℂ)) := by
    have := a.add b
    rw [hc] at this
    refine (this.congr fun N => ?_).trans (le_of_eq ?_)
    · rw [S_split hf hfg hg, add_sub_cancel_left,partialSum]; rfl
    · congr 1; push_cast; ring

  exact lim

lemma half (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    |∑ k ∈ Finset.range N, s k x| ≤ N/2 := by
  let B := fun t => ∑ k ∈ Finset.range N, D k t
  have pos (t) : 0 ≤ B t := by rw [show B t = _ from FejerLebesgue.square N t]; positivity
  have hi (y : ℝ) : (∫ t in (0:ℝ)..y, B t) = ∑ k ∈ Finset.range N, P k y :=
    intervalIntegral.integral_finsetSum fun k _ => (D_cont k).intervalIntegrable _ _
  have lo := intervalIntegral.integral_nonneg (μ := volume) hx (fun t _ => pos t)
  have up := intervalIntegral.integral_mono_interval (μ := volume) le_rfl hx hu
    (Filter.Eventually.of_forall pos) (Continuous.intervalIntegrable (u := B) (by unfold B; fun_prop) 0 (1/2))
  rw [hi] at lo
  rw [hi,hi] at up
  simp only [P,D_half,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at up
  simp only [s_eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold P at lo ⊢
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem average (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    |(∑ k ∈ Finset.range N, s k x) / N| ≤ 1/2 := by
  have pos : (0:ℝ) < N := by exact_mod_cast hN
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,show (1:ℝ)/2*N = N/2 by ring]
  have eq (n : ℕ) : s n x = s n (Int.fract x) := by
    have := ((s_per n).int_mul ⌊x⌋) (Int.fract x)
    rw [← this]; congr 1; rw [← Int.self_sub_floor]; ring
  simp only [eq]
  rcases le_total (Int.fract x) (1/2) with h|h
  · exact half N (Int.fract_nonneg x) h
  · have low := half N (sub_nonneg.mpr (Int.fract_lt_one x).le)
      (show 1 - Int.fract x ≤ 1/2 by linarith)
    simpa only [s_odd,Finset.sum_neg_distrib,abs_neg] using low
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Bounds
