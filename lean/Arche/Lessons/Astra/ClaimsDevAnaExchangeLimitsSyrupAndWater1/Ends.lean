import Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Ends

open Shared Filter
open scoped Topology

/-- Double one ingredient at each step, the other at every second step. -/
lemma endpoints : Possible 0 ∧ Possible 1 := by
  let fast (i : ℕ) := (2:ℝ)^i
  let slow (i : ℕ) := (2:ℝ)^(i/2)
  let ratio (i : ℕ) := (2:ℝ)^(i-i/2)
  have hf : Tendsto fast atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hs : Tendsto slow atTop atTop := hf.comp (show Tendsto (fun i : ℕ => i/2) atTop atTop by
    exact tendsto_atTop.2 fun n => (eventually_ge_atTop (2*n)).mono fun i h => by omega)
  have hr : Tendsto ratio atTop atTop := hf.comp
    (show Tendsto (fun i : ℕ => i-i/2) atTop atTop by
      exact tendsto_atTop.2 fun n => (eventually_ge_atTop (2*n)).mono fun i h => by omega)
  have step (i : ℕ) : slow (i+1) = slow i ∨ slow (i+1) = 2*slow i := by
    rcases (by omega : (i+1)/2 = i/2 ∨ (i+1)/2 = i/2+1) with e|e
    · left; simp [slow,e]
    · right; simp [slow,e,pow_succ']
  have fastStep (i : ℕ) : fast (i+1) = 2*fast i := pow_succ' _ _
  have eq (i : ℕ) : fast i = slow i * ratio i := by
    unfold fast slow ratio
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  constructor
  · refine ⟨slow,fun i => 3*fast i,⟨by norm_num [slow],by norm_num [fast],?_,hs,
      hf.const_mul_atTop (by norm_num)⟩,?_⟩
    · intro i
      dsimp only
      rw [fastStep,show 3*(2*fast i) = 2*(3*fast i) by ring]
      exact (step i).elim (fun h => .inr (.inl ⟨h,rfl⟩)) (fun h => .inr (.inr ⟨h,rfl⟩))
    · have ht : Tendsto (fun i => 1 + 3 * ratio i) atTop atTop :=
        tendsto_atTop_mono (fun i => le_add_of_nonneg_left zero_le_one)
          (hr.const_mul_atTop (by norm_num : (0:ℝ) < 3))
      refine ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht).congr' (Eventually.of_forall ?_)
      intro i
      change (1:ℝ) / (1 + 3*ratio i) = slow i / (slow i + 3*fast i)
      rw [eq]
      have : 0 < slow i := by unfold slow; positivity
      have : 0 < ratio i := by unfold ratio; positivity
      field_simp
  · refine ⟨fast,fun i => 3*slow i,⟨by norm_num [fast],by norm_num [slow],?_,hf,
      hs.const_mul_atTop (by norm_num)⟩,?_⟩
    · intro i
      dsimp only
      rw [fastStep]
      rcases step i with h|h
      · exact .inl ⟨rfl,by rw [h]⟩
      · exact .inr (.inr ⟨rfl,by rw [h]; ring⟩)
    · have ht : Tendsto (fun i => 1 + 3 / ratio i) atTop (𝓝 (1:ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).add
          ((tendsto_const_nhds (x := (3:ℝ))).div_atTop hr)
      have ht' : Tendsto (fun i => 1 / (1 + 3 / ratio i)) atTop (𝓝 (1:ℝ)) := by
        simpa only [div_one, Pi.div_def] using (tendsto_const_nhds (x := (1:ℝ))).div ht one_ne_zero
      refine ht'.congr' (Eventually.of_forall ?_)
      intro i
      change (1:ℝ) / (1 + 3/ratio i) = fast i / (fast i + 3*slow i)
      rw [eq]
      have : 0 < slow i := by unfold slow; positivity
      have : 0 < ratio i := by unfold ratio; positivity
      field_simp

end Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Ends
