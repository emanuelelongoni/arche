import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Continuity

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Series

open Set Filter Tails Continuity
open scoped Topology
noncomputable section

private abbrev R : ℝ := 94.95
private def term (w : ℕ → ℝ) (z : ℝ) (n : ℕ) := j z n * w n
private def flux (w : ℕ → ℝ) (z : ℝ) (n : ℕ) := ((n:ℝ)+1) * term w z (n+1)
private def slope (w : ℕ → ℝ) (z : ℝ) (n : ℕ) := -j z n * w (n+1)
private def A (w : ℕ → ℝ) (z : ℝ) := ∑' n, term w z n
private def B (w : ℕ → ℝ) (z : ℝ) := ∑' n, flux w z n
private def one : ℕ → ℝ := fun _ => 1
private def harm (n : ℕ) : ℝ := harmonic n
def F := B one
def G := B harm

private lemma identity (w : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    flux w z n = z * (slope w z n / ((n:ℝ)+1)) := by
  simp only [flux, term, slope, j, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ (-z) n]
  have : (0:ℝ) < n.factorial := by positivity
  field_simp

private lemma dt (w : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (fun x => term w x (n+1)) (slope w z n / ((n:ℝ)+1)) z := by
  have d := ((((hasDerivAt_id' z).neg.pow (n+1)).div_const
    (((n+1).factorial:ℝ)^2)).mul_const (w (n+1)))
  convert d using 1
  · rfl
  simp only [slope, j, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Pi.neg_apply, Nat.add_sub_cancel]
  have : (0:ℝ) < n.factorial := by positivity
  field_simp

private lemma df (w : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (fun x => flux w x n) (slope w z n) z := by
  convert (dt w n z).const_mul ((n:ℝ)+1) using 1
  · rfl
  field_simp

private def maj (w : ℕ → ℝ) (n : ℕ) : ℝ := ‖slope w R n‖

private lemma le (w : ℕ → ℝ) (n : ℕ) (z : ℝ) (e : z ∈ Icc 0 R) :
    ‖slope w z n‖ ≤ maj w n := by
  simp only [maj, slope, j, norm_mul, norm_neg, norm_div, norm_pow]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (by rw [Real.norm_of_nonneg e.1, Real.norm_of_nonneg (by norm_num [R] : 0 ≤ R)]
        exact e.2) _) (by positivity)) (norm_nonneg _)

private lemma le' (w : ℕ → ℝ) (n : ℕ) (z : ℝ) (e : z ∈ Icc 0 R) :
    ‖slope w z n / ((n:ℝ)+1)‖ ≤ maj w n := by
  rw [norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n + 1)]
  exact (div_le_self (norm_nonneg _) (by simp)).trans (le w n z e)

private lemma leFlux (w : ℕ → ℝ) (n : ℕ) (z : ℝ) (e : z ∈ Icc 0 R) :
    ‖flux w z n‖ ≤ R * maj w n := by
  rw [identity, norm_mul, Real.norm_of_nonneg e.1]
  exact mul_le_mul e.2 (le' w n z e) (norm_nonneg _) (by norm_num [R])

private lemma cont (w : ℕ → ℝ) (sm : Summable (maj w)) : ContinuousOn (B w) (Icc 0 R) := by
  exact continuousOn_tsum (f := fun n x => flux w x n)
    (fun n z _ => (df w n z).continuousAt.continuousWithinAt)
    (sm.mul_left R) (leFlux w)

private lemma system (w : ℕ → ℝ) (sm : Summable (maj w))
    (su : ∀ z ∈ Ioo 0 R, Summable (term w z)) (z : ℝ) (hz : z ∈ Ioo 0 R) :
    HasDerivAt (A w) (B w z / z) z ∧
    HasDerivAt (B w) (∑' n, slope w z n) z := by
  constructor
  · have d := hasDerivAt_tsum_of_isPreconnected
      (g := fun n x => term w x (n+1)) (g' := fun n x => slope w x n / ((n:ℝ)+1))
      sm isOpen_Ioo isPreconnected_Ioo (fun n y _ => dt w n y)
      (fun n y e => le' w n y (Ioo_subset_Icc_self e)) hz
      ((summable_nat_add_iff 1).mpr (su z hz)) hz
    have eq : B w z / z = ∑' n, slope w z n / ((n:ℝ)+1) := by
      rw [B, ← tsum_div_const]
      apply tsum_congr
      intro n
      rw [identity, mul_div_cancel_left₀ _ hz.1.ne']
    rw [eq]
    apply (d.const_add (w 0)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    rw [A, (su y hy).tsum_eq_zero_add]
    simp [term, j]
  · exact hasDerivAt_tsum_of_isPreconnected
      (g := fun n x => flux w x n) (g' := fun n x => slope w x n)
      sm isOpen_Ioo isPreconnected_Ioo (fun n y _ => df w n y)
      (fun n y e => le w n y (Ioo_subset_Icc_self e)) hz
      (.of_norm_bounded (sm.mul_left R)
        (fun n => leFlux w n z (Ioo_subset_Icc_self hz))) hz

private lemma major : Summable (maj one) ∧ Summable (maj harm) := by
  obtain ⟨u,v⟩ := tails R (by norm_num [R]) (by norm_num [R])
  constructor
  · change Summable (fun n => maj one n)
    simpa [maj,slope,one] using u.1.norm
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (v.1.norm.add u.1.norm)
  intro n
  simp only [slope,harm,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
    neg_mul,norm_neg, h]
  rw [mul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_mul, norm_inv, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ↑(n+1))]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))

theorem continuous : ContinuousOn F (Icc 0 94.95) ∧ ContinuousOn G (Icc 0 94.95) :=
  ⟨cont one major.1,cont harm major.2⟩

theorem initial : J 0 = 1 ∧ H 0 = 0 ∧ F 0 = 0 ∧ G 0 = 0 := by
  have a (n : ℕ) (hn : n ≠ 0) : j 0 n = 0 := by simp [j,zero_pow hn]
  have b (w) : B w 0 = 0 := by simp [B,identity]
  refine ⟨?_,?_,b one,b harm⟩
  · rw [J,tsum_eq_single 0 a]
    simp [j]
  · rw [H,tsum_eq_single 0 (fun n hn => by simp [h,a n hn])]
    simp [h]

theorem derivs (z : ℝ) (hz : 0 < z) (hz' : z < 94.95) :
    HasDerivAt J (F z / z) z ∧ HasDerivAt F (-J z) z ∧
    HasDerivAt H (G z / z) z ∧ HasDerivAt G (-H z + F z / z) z := by
  have mem : z ∈ Ioo 0 R := ⟨hz,hz'⟩
  have s (x) (hx : x ∈ Ioo 0 R) : Summable (j x) ∧ Summable (h x) := by
    obtain ⟨a,b⟩ := tails x hx.1 (lt_trans hx.2 (by norm_num [R]))
    exact ⟨a.1,b.1⟩
  have one_eq (x) : term one x = j x := by funext n; simp [term, one]
  obtain ⟨aj,bj⟩ := system one major.1 (fun x hx => by rw [one_eq]; exact (s x hx).1) z mem
  obtain ⟨ah,bh⟩ := system harm major.2 (fun x hx => (s x hx).2) z mem
  have ae : A one = J := by funext x; rw [A,one_eq,J]
  rw [ae] at aj
  have neg : (∑' n, slope one z n) = -J z := by simp [slope,one,J,tsum_neg]
  rw [neg] at bj
  refine ⟨aj,bj,ah,?_⟩
  have eq (n) : slope harm z n = -h z n + flux one z n / z := by
    rw [identity, mul_div_cancel_left₀ _ hz.ne']
    simp [slope, one, h, harm, harmonic_succ,div_eq_mul_inv]
    ring
  have sf : Summable (flux one z) :=
    .of_norm_bounded (major.1.mul_left R) (fun n => leFlux one n z (Ioo_subset_Icc_self mem))
  have rhs : (∑' n, slope harm z n) = -H z + F z / z := by
    simp_rw [eq]
    rw [((s z mem).2.neg).tsum_add (sf.div_const z), tsum_neg, tsum_div_const]
    rfl
  rw [rhs] at bh
  exact bh

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Series
