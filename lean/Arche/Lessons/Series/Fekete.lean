import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Series.Fekete

noncomputable def ratios (a : ℕ → ℝ) := (fun n : ℕ => a n / n) '' Set.Ici 1

private lemma pieces (a : ℕ → ℝ)
    (h : ∀ i j, 1 ≤ i → 1 ≤ j → a (i+j) ≤ a i + a j)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → a n / n ≤ a m / m + 2*C/n := by
  obtain ⟨p, hp, hmax⟩ := exists_max_image (Icc 1 m) (fun i => |a i|)
    ⟨m, mem_Icc.mpr ⟨hm, le_rfl⟩⟩
  refine ⟨|a p|, fun n hn => ?_⟩
  let q := (n-1)/m
  let r := (n-1)%m+1
  have hr : 1 ≤ r := Nat.succ_pos _
  have hrm : r ≤ m := Nat.mod_lt _ hm
  have eq : n = q*m+r := by
    unfold q r
    rw [Nat.mul_comm, ← add_assoc, Nat.div_add_mod]
    omega
  have blocks (k : ℕ) : a (k*m+r) ≤ k*a m+a r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, add_right_comm, Nat.cast_succ]
      exact (h _ _ (by omega) hm).trans (by linarith)
  have he : (n : ℝ) = q*(m : ℝ)+r := by exact_mod_cast eq
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have lower := (abs_le.mp (hmax m (mem_Icc.mpr ⟨hm, le_rfl⟩))).1
  have upper := (abs_le.mp (hmax r (mem_Icc.mpr ⟨hr, hrm⟩))).2
  have rem : -(↑r * (a m / m)) ≤ |a p| := by
    rw [← mul_div_assoc, ← neg_div, div_le_iff₀ mp]
    have rr : (r : ℝ) ≤ m := by exact_mod_cast hrm
    nlinarith [mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right rr (abs_nonneg (a p))]
  have main : (q : ℝ)*a m = n*(a m/m) - r*(a m/m) := by
    rw [he]
    field_simp
    ring
  have b := blocks q
  rw [← eq] at b
  rw [div_le_iff₀ np, add_mul, div_mul_cancel₀ _ np.ne']
  linarith

/-- ana.series.fekete.proof, including escape to minus infinity. -/
theorem fekete (a : ℕ → ℝ)
    (h : ∀ i j, 1 ≤ i → 1 ≤ j → a (i+j) ≤ a i + a j) :
    (BddBelow (ratios a) → Tendsto (fun n : ℕ => a n/n) atTop (𝓝 (sInf (ratios a)))) ∧
    (¬ BddBelow (ratios a) → Tendsto (fun n : ℕ => a n/n) atTop atBot) := by
  have step1 := pieces a h
  have eventuallyBelow (t : ℝ) (ht : ∃ x ∈ ratios a, x < t) :
      ∀ᶠ n : ℕ in atTop, a n/n < t := by
    obtain ⟨_, ⟨m, hm, rfl⟩, lt⟩ := ht
    obtain ⟨C, bound⟩ := step1 m hm
    have lim : Tendsto (fun n : ℕ => a m/m + 2*C/n) atTop (𝓝 (a m/m)) := by
      simpa using (tendsto_const_nhds (x := a m/(m : ℝ))).add
        ((tendsto_const_nhds (x := 2*C)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1, lim.eventually (gt_mem_nhds lt)] with n hn l
    exact (bound n hn).trans_lt l
  constructor
  · intro hb
    refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => eventuallyBelow t
      (exists_lt_of_csInf_lt ⟨_, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ht)⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ht.trans_le (csInf_le hb ⟨n, hn, rfl⟩)
  · intro hu
    apply tendsto_atBot.mpr
    intro t
    have ex : ∃ x ∈ ratios a, x < t := by
      by_contra! hh
      exact hu ⟨t, fun x hx => hh x hx⟩
    exact (eventuallyBelow t ex).mono fun _ ht => ht.le

end Arche.Lessons.Series.Fekete
