import Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Shared
import Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Ends
import Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Examples
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Jug

open Filter
open scoped Topology
open Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Shared

lemma ratio {m n : ℕ → ℝ} (h : Valid m n) (i : ℕ) :
    0 < m i ∧ ∃ d : ℤ, n i = 3 * (2:ℝ)^d * m i := by
  induction i with
  | zero => simp [h.1,h.2.1]; exact ⟨0, by norm_num⟩
  | succ i ih =>
    obtain ⟨p,d,r⟩ := ih
    rcases h.2.2.1 i with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · rw [a,b,r]
      refine ⟨by positivity,d-1,?_⟩
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
      ring
    · rw [a,b,r]
      refine ⟨p,d+1,?_⟩
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      ring
    · rw [a,b,r]
      exact ⟨by positivity,d,by ring⟩

lemma value {m n : ℕ → ℝ} (h : Valid m n) (i : ℕ) :
    ∃ d, share m n i = level d := by
  obtain ⟨p,d,r⟩ := ratio h i
  refine ⟨d, ?_⟩
  unfold share level
  rw [r,show m i + 3 * 2^d * m i = (1 + 3 * 2^d) * m i by ring]
  field_simp


noncomputable def odds (x : ℝ) := (1 / x - 1) / 3

lemma necessary (L : ℝ) (a : Possible L) :
    L = 0 ∨ L = 1 ∨ ∃ d, L = level d := by
  obtain ⟨m,n,h,t⟩ := a
  have b : L ∈ Set.Icc (0:ℝ) 1 := by
    apply isClosed_Icc.mem_of_tendsto t
    filter_upwards with i
    obtain ⟨d,r⟩ := value h i
    rw [r,level]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp; positivity)⟩
  by_cases hz : L = 0
  · exact Or.inl hz
  by_cases ho : L = 1
  · exact Or.inr (Or.inl ho)
  have lp := lt_of_le_of_ne b.1 (Ne.symm hz)
  have lo := lt_of_le_of_ne b.2 ho
  have op : 0 < odds L :=
    div_pos (sub_pos.mpr ((lt_div_iff₀ lp).mpr (by simpa using lo))) (by norm_num)
  have lb := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ot : Tendsto (fun i => odds (share m n i)) atTop (𝓝 (odds L)) :=
    ((tendsto_const_nhds.div t hz).sub_const 1).div_const 3
  have mem : Real.log (odds L) / Real.log 2 ∈ Set.range ((↑) : ℤ → ℝ) := by
    apply Real.isClosed_range_intCast.mem_of_tendsto ((ot.log op.ne').div_const _)
    filter_upwards with i
    obtain ⟨d,r⟩ := value h i
    refine ⟨d,?_⟩
    have eq : odds (level d) = 2^d := by simp [odds,level]
    rw [r,eq,Real.log_zpow,mul_div_cancel_right₀ _ lb.ne']
  obtain ⟨d,hd⟩ := mem
  have e : odds L = 2^d := by
    refine Real.log_injOn_pos (show odds L ∈ Set.Ioi 0 from op) (show (2:ℝ)^d ∈ Set.Ioi 0 from by exact show (0:ℝ) < 2^d by positivity) ?_
    rw [Real.log_zpow,(eq_div_iff lb.ne').mp hd]
  refine Or.inr (Or.inr ⟨d,?_⟩)
  rw [level,←e,odds]
  field_simp
  ring

theorem certificate :
    (∀ L, Possible L ↔ L = 0 ∨ L = 1 ∨ ∃ d : ℤ, L = level d) ∧
    ∃ m n, Valid m n ∧ ¬ ∃ L, Tendsto (share m n) atTop (𝓝 L) := by
  refine ⟨fun L => ⟨necessary L, ?_⟩, Examples.oscillate⟩
  rintro (rfl|rfl|⟨d,rfl⟩)
  · exact Ends.endpoints.1
  · exact Ends.endpoints.2
  · exact Examples.interior d

end Arche.Lessons.Astra.ClaimsDevAnaExchangeLimitsSyrupAndWater1.Jug
