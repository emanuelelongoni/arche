import Mathlib

open Filter Topology Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Powers

def admissible (a : ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ ∀ x ∈ Icc (0 : ℝ) a, x ^ n ≤ 1 / 100}

private theorem bound {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : 1 ≤ n) (hs : a ^ n ≤ 1 / 100) (hl : 1 / 100 < a ^ (n-1)) :
    IsLeast (admissible a) n := by
  refine ⟨⟨hn, fun x hx => (pow_le_pow_left₀ hx.1 hx.2 _).trans hs⟩, ?_⟩
  intro m hm
  by_contra! h
  exact hl.not_ge ((pow_le_pow_of_le_one ha ha' (show m ≤ n-1 by omega)).trans
    (hm.2 a ⟨ha, le_rfl⟩))

theorem steps_for_powers :
    IsLeast (admissible (1/10)) 2 ∧ IsLeast (admissible (1/2)) 7 ∧
    IsLeast (admissible (9/10)) 44 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply bound <;> norm_num

open Classical in
def lim (x : ℝ) : ℝ := if x = 1 then 1 else 0

def late : Set ℝ := {x | ∃ k : ℕ, 1 ≤ k ∧ x = 1 - 1 / (k : ℝ)}

def UniformPowers (S : Set ℝ) : Prop :=
  TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) lim atTop S

private theorem late_sub : late ⊆ Ico (0 : ℝ) 1 := by
  rintro _ ⟨k,hk,rfl⟩
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num)),
    sub_lt_self _ (by positivity)⟩

private theorem slow : ¬ UniformPowers late := by
  intro hu
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (1/2) (by norm_num)).exists
  have ht : Tendsto (fun k : ℕ => 1 - 1 / (k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp := (ht.pow n).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1^n by simp; norm_num))
  obtain ⟨k,hk,hp'⟩ := ((eventually_ge_atTop 1).and hp).exists
  have hmem : 1 - 1 / (k : ℝ) ∈ late := ⟨k,hk,rfl⟩
  have hf := hn _ hmem
  rw [lim, ite_eq_right (late_sub hmem).2.ne, Real.dist_eq, zero_sub, abs_neg] at hf
  exact (not_lt.mpr (le_abs_self _)) (hf.trans hp')

private theorem fast : UniformPowers (Icc (0:ℝ) (9/10) ∪ {1}) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 9 / 10 by norm_num) (by norm_num)).eventually (gt_mem_nhds he)] with n hn
  rintro x (hx | hx)
  · have h : x ≠ 1 := ne_of_lt (hx.2.trans_lt (by norm_num))
    rw [lim, ite_eq_right h, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hx.1 _)]
    exact (pow_le_pow_left₀ hx.1 hx.2 n).trans_lt hn
  · obtain rfl : x = 1 := hx
    simpa [lim]

theorem uniform_on_which :
    (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 (lim x))) ∧
    UniformPowers (Icc 0 (9/10)) ∧ ¬ UniformPowers (Ico 0 1) ∧
    UniformPowers {0, 1/2, 1} ∧ UniformPowers (Icc 0 (1/2) ∪ {1}) ∧ ¬ UniformPowers late := by
  refine ⟨?_, fast.mono subset_union_left, fun h => slow (h.mono late_sub),
    fast.mono ?_, fast.mono ?_, slow⟩
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | h
    · simp [lim]
    · rw [lim, ite_eq_right h.ne]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 h
  · intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num [mem_Icc]
  · exact union_subset_union (Icc_subset_Icc le_rfl (by norm_num)) (Subset.refl _)

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Powers
end
