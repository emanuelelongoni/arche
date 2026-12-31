import Arche.Lessons.LebesgueMeasure.Staircase

open Set Filter Topology MeasureTheory
open Arche.Lessons.LebesgueMeasure.Staircase

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Strict

lemma low {x : ℝ} (h : x ≤ 0) : stair x = 0 := by
  rcases h.eq_or_lt with rfl|hx
  · exact witness.2.2.2.1
  have e : vals x = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨u,hu,_⟩
    exact hx.not_ge (le_trans (Real.ofDigits_nonneg (tern u)) hu)
  simp [stair,e]

lemma high {x : ℝ} (h : 1 ≤ x) : stair x = 1 := by
  have e : vals x = vals 1 := by
    unfold vals
    congr 1
    ext u
    simp only [mem_ofPred_eq]
    exact iff_of_true ((Real.ofDigits_le_one (tern u)).trans h) (Real.ofDigits_le_one (tern u))
  exact (congrArg sSup e).trans witness.2.2.2.2.1

def clip (x : ℝ) := max 0 (min x 1)

lemma clipped (x : ℝ) : stair x = stair (clip x) := by
  rcases le_total x 0 with h|h
  · rw [low h,low (by unfold clip; simp [h])]
  rcases le_total x 1 with b|b
  · simp [clip,h,b]
  · rw [high b,high (by unfold clip; simp [b])]

lemma inside (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 := by simp [clip]

lemma cont : Continuous stair := by
  rw [show stair = stair ∘ clip from funext clipped]
  exact witness.1.comp_continuous (by unfold clip; fun_prop) inside

lemma mono : Monotone stair := by
  intro x y h
  rw [clipped x,clipped y]
  exact witness.2.1 (inside _) (inside _) (by unfold clip; gcongr)

def idx : ℕ ≃ ℚ × ℕ := (Denumerable.eqv _).symm

def r (n : ℕ) : ℝ := (idx n).1
def a (n : ℕ) : ℝ := (idx n).2 + 1

lemma ap (n : ℕ) : 0 < a n := by unfold a; positivity

def w (n : ℕ) := (1/2:ℝ)^n
def term (n : ℕ) (x : ℝ) := w n * stair (a n * x + -r n)
def F (x : ℝ) := ∑' n, term n x
def P (N : ℕ) (x : ℝ) := ∑ n ∈ Finset.range N, term n x

lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity

lemma bound (n : ℕ) (x : ℝ) : ‖term n x‖ ≤ w n := by
  have h : stair (a n * x + -r n) ∈ Icc (0:ℝ) 1 := by
    rw [clipped]
    exact witness.2.2.1 ▸ (mem_image_of_mem stair (inside _))
  rw [term,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wp n).le h.1)]
  exact mul_le_of_le_one_right (wp n).le h.2

lemma ws : Summable w :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma ts (x : ℝ) : Summable (fun n => term n x) := ws.of_norm_bounded (fun n => bound n x)

lemma tm (n : ℕ) : Monotone (term n) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (mono (add_le_add_left (mul_le_mul_of_nonneg_left h
    (ap n).le) _)) (wp n).le

lemma fc : Continuous F :=
  continuous_tsum (fun n => continuous_const.mul (cont.comp (by fun_prop :
    Continuous (fun x : ℝ => a n * x + -r n)))) ws bound

lemma strict : StrictMono F := by
  intro x y h
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(y-x))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hm
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (show (m+1:ℝ)*x < (m+1:ℝ)*y - 1 by linarith)
  obtain ⟨n,hn⟩ := idx.surjective (q,m)
  have le : a n * x + -r n ≤ 0 := by simp only [a,r,hn]; linarith
  have ge : 1 ≤ a n * y + -r n := by simp only [a,r,hn]; linarith
  refine (ts x).tsum_lt_tsum (i := n) (fun j => tm j h.le) ?_ (ts y)
  simp only [term,low le,high ge,mul_zero,mul_one]
  exact wp n

lemma flat (n : ℕ) : ∀ᵐ x, HasDerivAt (term n) 0 x := by
  have st : ∀ᵐ x, HasDerivAt stair 0 x := witness.2.2.2.2.2.2.1
  have scaled : ∀ᵐ x, HasDerivAt stair 0 (a n*x + -r n) := by
    rw [ae_iff] at st ⊢
    change volume ((fun x => a n*x) ⁻¹' ((fun x => x + -r n) ⁻¹'
      {z : ℝ | ¬ HasDerivAt stair 0 z})) = 0
    rw [Real.volume_preimage_mul_left (ap n).ne',measure_preimage_add_right,st,mul_zero]
  filter_upwards [scaled] with x hx
  have h : HasDerivAt (fun y => a n*y + -r n) (a n) x := by
    simpa using (((hasDerivAt_id' x).const_mul (a n)).add_const (-r n))
  unfold term
  simpa [Function.comp_def] using! (hx.comp x h).const_mul (w n)

lemma finite_flat (N : ℕ) : ∀ᵐ x, HasDerivAt (P N) 0 x := by
  filter_upwards [ae_all_iff.mpr flat] with x hx
  unfold P
  simpa using! HasDerivAt.fun_sum (A := term) (A' := fun _ => (0:ℝ))
    (u := Finset.range N) (fun i _ => hx i)

lemma tail_mono (N : ℕ) : Monotone (F - P N) := by
  intro x y h
  have le := ((ts y).sub (ts x)).sum_le_tsum (Finset.range N)
    (fun i _ => sub_nonneg.mpr (tm i h))
  simp only [Finset.sum_sub_distrib,(ts y).tsum_sub (ts x)] at le
  simp only [Pi.sub_apply,F,P]
  linarith

lemma same (N : ℕ) : deriv F =ᵐ[volume] deriv (F - P N) := by
  filter_upwards [strict.monotone.ae_differentiableAt,finite_flat N] with x hx hp
  have h := (hx.hasDerivAt.sub hp).deriv
  simpa [sub_zero] using h.symm

lemma zero_integral :
    (∫ x in Icc (0:ℝ) 1, deriv F x) = 0 := by
  have bound (N : ℕ) :
      (∫ x in Icc (0:ℝ) 1, deriv F x) ≤ (F - P N) 1 - (F - P N) 0 := by
    have a := ((tail_mono N).monotoneOn (uIcc 0 1)).intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr (tail_mono N zero_le_one)),
      intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at a
    rw [integral_congr_ae (ae_restrict_of_ae (same N))]
    exact a.2
  have lim (x : ℝ) : Tendsto (fun N => (F - P N) x) atTop (𝓝 0) := by
    have h : Tendsto (fun N => P N x) atTop (𝓝 (F x)) := (ts x).hasSum.tendsto_sum_nat
    simpa using (tendsto_const_nhds (x := F x)).sub h
  have e := (lim 1).sub (lim 0)
  rw [sub_zero] at e
  exact le_antisymm (ge_of_tendsto e (Eventually.of_forall bound))
    (integral_nonneg (fun _ => strict.monotone.deriv_nonneg))

theorem certificate :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧
      ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), HasDerivAt f 0 x := by
  have hi := (strict.monotone.monotoneOn (uIcc 0 1)).intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hi
  have e := (integral_eq_zero_iff_of_nonneg (fun _ => strict.monotone.deriv_nonneg) hi).mp
    zero_integral
  refine ⟨F,fc,strict,?_⟩
  filter_upwards [ae_restrict_of_ae strict.monotone.ae_differentiableAt,e] with x hx he
  change deriv F x = 0 at he
  rw [← he]
  exact hx.hasDerivAt

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Strict
end
