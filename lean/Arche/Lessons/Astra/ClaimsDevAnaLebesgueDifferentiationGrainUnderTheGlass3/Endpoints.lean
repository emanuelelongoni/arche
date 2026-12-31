import Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Cells
import Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Window
import Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Squeeze

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Endpoints
open MeasureTheory Set Filter Topology
noncomputable section

variable (p : Params)

lemma zero (n : ℕ) : 0 ∈ p.starts n := by
  induction n with
  | zero => simp [Params.starts]
  | succ n ih => rw [Params.starts]; exact Finset.mem_union_left _ ih

lemma length : volume.real p.F = p.L := by
  have eq : p.cell 0 0 = Icc 0 1 := by simp [Params.cell, Params.w, p.sum]
  have z := p.inside (zero p 0)
  rw [eq, inter_eq_self_of_subset_left p.sub_F, pow_zero, mul_one] at z
  exact z

lemma right (n : ℕ) (hn : 1 ≤ n) : p.w 1 - p.w n ∈ p.starts n := by
  induction n, hn using Nat.le_induction with
  | base => rw [sub_self]; exact zero p _
  | succ n _ ih =>
    rw [Params.starts]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨_, ih, by unfold Params.offset; linarith [p.shrink n]⟩

lemma gap : ∀ y ∈ p.F, y ≤ p.w 1 ∨ p.w 1 + p.a ≤ y := by
  intro y hy
  have h := mem_iInter.mp hy 1
  rw [show 1 = (0:ℕ)+1 by rfl, p.next_stage] at h
  obtain ⟨u,hu,_,out⟩ := mem_iUnion₂.mp h
  simp [Params.starts] at hu
  subst u
  simp [Params.gap] at out
  grind

lemma ratio : Tendsto (fun n : ℕ => p.D*p.a^n / p.w (n+1)) atTop (𝓝 0) := by
  have ap := p.ap
  have dp := p.dp
  have lp := p.lp
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*p.a by positivity) p.lt
  have big := lim.const_mul (2*p.D / p.L)
  rw [mul_zero] at big
  refine squeeze_zero (fun n => div_nonneg (by positivity) (p.wp _).le) (fun n => ?_) big
  calc
    _ ≤ p.D*p.a^n / (p.L * (1/2:ℝ)^(n+1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        unfold Params.w
        exact le_add_of_nonneg_right (by positivity))
    _ = _ := by
      rw [pow_succ, div_pow, mul_pow, one_pow]
      field_simp


def density (A : Set ℝ) (x : ℝ) :=
  Tendsto (fun r : ℝ => volume.real (A ∩ Ioo (x-r) (x+r)) / (2*r)) (𝓝[>] 0) (𝓝 (1/2))

lemma atEnd (ha : (1/8 : ℝ) ≤ p.a) (x : ℝ) (hx : x = 0 ∨ x = p.w 1) :
    density p.F x := by
  have small : Tendsto p.w atTop (𝓝 0) := by
    have e := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have f := tendsto_pow_atTop_nhds_zero_of_lt_one p.ap.le (show p.a < 1 by linarith [p.lt])
    simpa only [mul_zero,add_zero] using! (e.const_mul p.L).add (f.const_mul p.D)
  have shift : Tendsto (fun n : ℕ => n+3) atTop atTop := tendsto_add_atTop_nat 3
  apply Squeeze.half (fun n => p.w (n+3)) (fun n => p.D*p.a^(n+3))
    (fun r => volume.real (p.F ∩ Ioo (x-r) (x+r))) (fun _ => p.wp _) (small.comp shift)
  · simpa only [Function.comp_def, show ∀ n : ℕ, n+1+3 = n+3+1 by intro n; omega] using (ratio p).comp shift
  intro n _ r hr hw
  refine Window.bounds _ _ (p.w (n+3)) _ _ hr hw ?_
  have eq (y : ℝ) (hy : y ∈ p.starts (n+3)) :
      volume.real (p.F ∩ p.cell (n+3) y) = p.w (n+3) - p.D*p.a^(n+3) := by
    rw [p.inside hy, Params.w, add_sub_cancel_right]
  rcases hx with rfl | rfl
  · exact Or.inl ⟨eq 0 (zero p _), fun y hy => (p.sub_F hy).1⟩
  · right
    have he := eq _ (right p (n+3) (by omega))
    rw [Params.cell, sub_add_cancel] at he
    refine ⟨he, fun y hy => (gap p y hy).imp_right fun h => ?_⟩
    have ub (m : ℕ) : p.w m ≤ (1/2 : ℝ)^m := by
      induction m with
      | zero => simp [Params.w,p.sum]
      | succ m ih => rw [pow_succ]; linarith [p.shrink m,p.gp (m+1)]
    have b := pow_le_one₀ (show (0:ℝ) ≤ 1/2 by norm_num) (n := n) (by norm_num)
    have le := ub (n+3)
    rw [pow_add] at le
    linarith

def quarter : Params := ⟨1/4, 1/2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num,
  by norm_num, by norm_num⟩
def eighth : Params := ⟨1/8, 5/6, 1/6, by norm_num, by norm_num, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

lemma both (ha : (1/8 : ℝ) ≤ p.a) :
    density p.F 0 ∧ density p.F ((1-p.a)/2) := by
  refine ⟨atEnd p ha _ (.inl rfl), atEnd p ha _ (.inr ?_)⟩
  have e := p.shrink 0
  rw [show p.w 0 = 1 by simp [Params.w,p.sum], Params.gap, pow_one] at e
  linarith

theorem certificate :
    volume.real quarter.F = 1/2 ∧ volume.real eighth.F = 5/6 ∧
    (density quarter.F 0 ∧ density quarter.F ((1-1/4)/2)) ∧
    (density eighth.F 0 ∧ density eighth.F ((1-1/8)/2)) :=
  ⟨length quarter, length eighth, both quarter (by norm_num [quarter]), both eighth le_rfl⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Endpoints
