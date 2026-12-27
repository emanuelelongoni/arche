import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.More
open Filter Set Topology

/-- Indexed from 1. -/
noncomputable def seq (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then 1/2 else 0

private lemma fresh (x : ℕ → ℝ) (N : ℕ) (u v : ℝ) (h : u < v) :
    ∃ q : ℚ, u < q ∧ (q : ℝ) < v ∧ ∀ n < N, x n ≠ q := by
  induction N generalizing v with
  | zero =>
    obtain ⟨q,hq,hv⟩ := exists_rat_btwn h
    exact ⟨q,hq,hv,by simp⟩
  | succ N ih =>
    obtain ⟨q,hq,hv,avoid⟩ := ih v h
    by_cases he : x N = q
    · obtain ⟨r,hr,hrq,avoid'⟩ := ih q hq
      refine ⟨r,hr,hrq.trans hv,fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | rfl
      · exact avoid' n hl
      · exact he ▸ hrq.ne'
    · refine ⟨q,hq,hv,fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | rfl
      · exact avoid n hl
      · exact he

theorem more (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ((∃ᶠ n : ℕ in atTop, (1:ℝ)/n ∈ Icc u v) ↔ u = 0) ∧
    ((∃ᶠ n : ℕ in atTop, seq n ∈ Icc u v) ↔
      (0:ℝ) ∈ Icc u v ∨ (1/2:ℝ) ∈ Icc u v ∨ (1:ℝ) ∈ Icc u v) ∧
    ∀ x : ℕ → ℝ, (∀ q : ℚ, q ∈ Ioo 0 1 → ∃ n, x n = q) → ∃ᶠ n : ℕ in atTop, x n ∈ Icc u v := by
  have inv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hf
    by_contra h
    obtain ⟨n,hn,hlt⟩ := (hf.and_eventually (inv.eventually (gt_mem_nhds (lt_of_le_of_ne hu (Ne.symm h))))).exists
    exact (not_lt.mpr hn.1) hlt
  · rintro rfl
    apply Eventually.frequently
    filter_upwards [inv.eventually (gt_mem_nhds huv)] with n hn
    exact ⟨by positivity, le_of_lt hn⟩
  · intro hf
    obtain ⟨n,hn⟩ := hf.exists
    unfold seq at hn
    split_ifs at hn <;> tauto
  · intro h
    rw [frequently_atTop]
    intro N
    rcases h with h|h|h
    · exact ⟨3*N,by omega,by simpa [seq] using h⟩
    · exact ⟨3*N+2,by omega,by simpa [seq,show (3*N+2)%3 = 2 by omega] using h⟩
    · exact ⟨3*N+1,by omega,by simpa [seq,show (3*N+1)%3 = 1 by omega] using h⟩
  · intro x hx
    rw [frequently_atTop]
    intro N
    obtain ⟨q,hq,hq',avoid⟩ := fresh x N u v huv
    obtain ⟨n,hn⟩ := hx q ⟨by exact_mod_cast hu.trans_lt hq, by exact_mod_cast hq'.trans_le hv⟩
    exact ⟨n,le_of_not_gt (fun h => avoid n h hn),hn.symm ▸ (show (q:ℝ) ∈ Icc u v from ⟨hq.le,hq'.le⟩)⟩

end Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.More
