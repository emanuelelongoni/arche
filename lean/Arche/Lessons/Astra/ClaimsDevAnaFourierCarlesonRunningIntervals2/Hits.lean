import Mathlib
open Filter
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Hits

/-- A lap crosses the origin exactly at integer distances.
The left endpoint belongs to the moving interval, the right endpoint does not. -/
def Hit (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ m : ℤ, harmonic (k-1) ≤ m ∧ (m : ℚ) < harmonic k

lemma viaCeil (k : ℕ) : Hit k ↔ 1 ≤ k ∧ (⌈harmonic (k-1)⌉ : ℚ) < harmonic k := by
  constructor
  · rintro ⟨h,m,hm,h'⟩
    exact ⟨h,lt_of_le_of_lt (by exact_mod_cast Int.ceil_le.mpr hm) h'⟩
  · rintro ⟨h,e⟩
    exact ⟨h,_,Int.le_ceil _,e⟩

lemma increasing : StrictMono harmonic := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [harmonic_succ]
  exact lt_add_of_pos_right _ (by positivity)

lemma later (N : ℕ) : ∃ k > N, Hit k := by
  let m := ⌈harmonic N⌉
  have lim : Tendsto (fun k : ℕ => Real.log (k+1 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have ex : ∃ k, (m : ℚ) < harmonic k := by
    obtain ⟨k,hk⟩ := (lim.eventually (eventually_gt_atTop (m:ℝ))).exists
    refine ⟨k,?_⟩
    have b := log_add_one_le_harmonic k
    push_cast at b
    exact_mod_cast hk.trans_le b
  have big := increasing.lt_iff_lt.mp ((Int.le_ceil (harmonic N)).trans_lt (Nat.find_spec ex))
  exact ⟨Nat.find ex,big,by omega,m,le_of_not_gt (Nat.find_min ex (by omega)),Nat.find_spec ex⟩

lemma gap (j k : ℕ) (hj : Hit j) (hk : Hit k) (h : j < k) : 2*j ≤ k := by
  obtain ⟨j1,m,a,b⟩ := hj
  obtain ⟨_,l,c,d⟩ := hk
  have ml : m < l := by exact_mod_cast b.trans_le ((increasing.monotone (by omega : j ≤ k-1)).trans c)
  have ml' : (m : ℚ)+1 ≤ l := by exact_mod_cast (show m+1 ≤ l by omega)
  have bd (i : ℕ) (hi : j-1 ≤ i) :
      harmonic i ≤ harmonic (j-1) + ((i:ℚ)+1-j)/j := by
    induction i,hi using Nat.le_induction with
    | base => rw [Nat.cast_sub j1]; push_cast; simp
    | succ i hi ih =>
      rw [harmonic_succ]
      have cmp : ((↑(i+1):ℚ))⁻¹ ≤ 1/(j:ℚ) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast (show j ≤ i+1 by omega))
      push_cast at cmp ⊢
      apply (add_le_add ih cmp).trans
      exact le_of_eq (by ring)
  have e : 1 < ((k:ℚ)+1-j)/j := by linarith [bd k (by omega)]
  rw [lt_div_iff₀ (by positivity)] at e
  have : (2:ℚ)*j < k+1 := by linarith
  exact_mod_cast (show 2*j ≤ k by exact Nat.le_of_lt_succ (by exact_mod_cast this))

theorem certificate :
    (∀ k ≤ 11, Hit k ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 11) ∧
    harmonic 3 = 11/6 ∧ harmonic 4 = 25/12 ∧
    harmonic 10 = 7381/2520 ∧ harmonic 11 = 83711/27720 ∧
    (∀ N, ∃ k > N, Hit k) ∧ ∀ j k, Hit j → Hit k → j < k → 2*j ≤ k := by
  refine ⟨?_,by norm_num [harmonic,Finset.sum_range_succ],
    by norm_num [harmonic,Finset.sum_range_succ], by norm_num [harmonic,Finset.sum_range_succ],
    by norm_num [harmonic,Finset.sum_range_succ],later,gap⟩
  intro k hk
  rw [viaCeil]
  interval_cases k <;> norm_num [harmonic,Finset.sum_range_succ]

end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Hits
