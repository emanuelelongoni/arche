import Mathlib

open Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Derivatives.Nowhere

def s (x : ℝ) := |x - round x|
def term (x : ℝ) (k : ℕ) := s (2^k*x) / 2^k
def T (x : ℝ) := ∑' k, term x k

lemma lip (x y : ℝ) : |s x - s y| ≤ |x-y| := by
  have aux (a b : ℝ) : s a ≤ |a-b| + s b :=
    (round_le a (round b)).trans (abs_sub_le _ _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith [aux x y], by
    have h := aux y x
    rw [abs_sub_comm y x] at h
    linarith⟩

lemma bound (x : ℝ) (k : ℕ) : term x k ≤ (1/2:ℝ)^k * (1/2) := by
  unfold term s
  rw [one_div, inv_pow, mul_comm ((2:ℝ)^k)⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by simpa [one_div] using abs_sub_round (2^k*x)) (by positivity)

lemma conv (x : ℝ) : Summable (term x) :=
  Summable.of_nonneg_of_le (fun k => by unfold term s; positivity) (bound x)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _)

lemma tail (x : ℝ) (n : ℕ) :
    ∑' k, term x (k+n) ∈ Set.Icc (0:ℝ) ((1/2:ℝ)^n) := by
  refine ⟨tsum_nonneg (fun k => by unfold term s; positivity), ?_⟩
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  calc
    _ ≤ ∑' k : ℕ, (1/2:ℝ)^k * ((1/2:ℝ)^n * (1/2)) :=
      ((summable_nat_add_iff n).mpr (conv x)).tsum_le_tsum
        (fun k => by simpa only [pow_add, mul_assoc] using bound x (k+n)) (hg.mul_right _)
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

-- 1. The finite sum is n-Lipschitz and the tails lie in the same short interval.
lemma cont : Continuous T := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually (gt_mem_nhds hε))).exists
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨(ε-(1/2:ℝ)^n)/n, div_pos (sub_pos.mpr hn') np, ?_⟩
  intro y hy
  rw [Real.dist_eq, lt_div_iff₀ np] at hy
  rw [Real.dist_eq, T, T, ← (conv y).sum_add_tsum_nat_add n,
    ← (conv x).sum_add_tsum_nat_add n, add_sub_add_comm, ← sum_sub_distrib]
  apply lt_of_le_of_lt (abs_add_le _ _)
  have ht := abs_sub_le_iff.mpr (show (∑' k, term y (k+n)) - (∑' k, term x (k+n)) ≤
      (1/2:ℝ)^n ∧ (∑' k, term x (k+n)) - (∑' k, term y (k+n)) ≤ (1/2:ℝ)^n from
    ⟨sub_le_self _ (tail x n).1 |>.trans (tail y n).2,
     sub_le_self _ (tail y n).1 |>.trans (tail x n).2⟩)
  have hs : |∑ k ∈ range n, (term y k - term x k)| ≤ n * |y-x| := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range n, |y-x| := by
        apply sum_le_sum
        intro k _
        unfold term
        rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^k),
          div_le_iff₀ (by positivity)]
        exact (lip _ _).trans (by rw [← mul_sub, abs_mul, abs_of_pos (by positivity), mul_comm])
      _ = _ := by simp
  linarith

-- 2. Bound the two remainders, allowing either endpoint to equal x.
lemma chords {f : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ f x)
    (a b : ℕ → ℝ) (ha : ∀ n, a n ≤ x) (hb : ∀ n, x ≤ b n)
    (hp : ∀ n, a n < b n) (hw : Tendsto (fun n => b n-a n) atTop (𝓝 0)) :
    Tendsto (fun n => (f (b n)-f (a n))/(b n-a n)) atTop (𝓝 (deriv f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp
    (h.hasDerivAt.isLittleO.bound (half_pos he))
  filter_upwards [hw.eventually (gt_mem_nhds hd)] with n hn
  have l := ha n
  have r := hb n
  change b n - a n < δ at hn
  have A := hδ (y := a n) (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr l)]; linarith)
  have B := hδ (y := b n) (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr r)]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul] at A B
  rw [abs_of_nonpos (sub_nonpos.mpr l)] at A
  rw [abs_of_nonneg (sub_nonneg.mpr r)] at B
  have p := sub_pos.mpr (hp n)
  rw [Real.dist_eq, div_sub' p.ne', abs_div, abs_of_pos p, div_lt_iff₀ p]
  obtain ⟨a₁,a₂⟩ := abs_le.mp A
  obtain ⟨b₁,b₂⟩ := abs_le.mp B
  exact abs_lt.mpr ⟨by nlinarith [mul_pos he p], by nlinarith [mul_pos he p]⟩

-- 3. Closed dyadic cells, selected using the half-open convention.
def a (x : ℝ) (n : ℕ) := (⌊2^n*x⌋ : ℝ) / 2^n
def b (x : ℝ) (n : ℕ) := ((⌊2^n*x⌋ : ℝ)+1) / 2^n

lemma left (x : ℝ) (n : ℕ) : a x n ≤ x := by
  rw [a, div_le_iff₀ (by positivity), mul_comm]
  exact Int.floor_le _
lemma right (x : ℝ) (n : ℕ) : x < b x n := by
  rw [b, lt_div_iff₀ (by positivity), mul_comm]
  exact Int.lt_floor_add_one _
lemma width (x : ℝ) (n : ℕ) : b x n - a x n = (1/2:ℝ)^n := by
  rw [b, a, ← sub_div, one_div, inv_pow]
  simp [one_div]

lemma integerEnd (x : ℝ) {n k : ℕ} (h : n ≤ k) :
    term (a x n) k = 0 ∧ term (b x n) k = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have aux (j : ℤ) : term ((j:ℝ)/2^n) (n+d) = 0 := by
    have e : (2:ℝ)^(n+d) * (j/2^n) = ((2^d*j : ℤ) : ℝ) := by
      push_cast
      rw [pow_add]
      field_simp
    rw [term, s, e, round_intCast]; simp
  exact ⟨aux _, by simpa [b] using aux (⌊2^n*x⌋+1)⟩

-- A coarser half-integer grid boundary cannot cut a finer cell.
lemma grid {x y : ℝ} {k n : ℕ} (h : k < n)
    (hy : y ∈ Set.Icc (a x n) (b x n)) (j : ℤ) :
    ((j:ℝ) ≤ 2*(2^k*x) → (j:ℝ) ≤ 2*(2^k*y)) ∧
    (2*(2^k*x) < (j:ℝ) → 2*(2^k*y) ≤ (j:ℝ)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  let J : ℤ := 2^d*j
  have e (u : ℝ) : (2:ℝ)^(k.succ+d)*u = 2^d*(2*(2^k*u)) := by
    rw [pow_add, pow_succ]; ring
  have E : (J:ℝ) = 2^d*j := by simp [J]
  obtain ⟨l,r⟩ := hy
  rw [a, div_le_iff₀ (by positivity), mul_comm y, e y] at l
  rw [b, le_div_iff₀ (by positivity), mul_comm y, e y] at r
  constructor
  · intro hj
    have t : J ≤ ⌊2^(k.succ+d)*x⌋ := Int.le_floor.mpr (by rw [E, e]; gcongr)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
    rw [← E]
    exact le_trans (by exact_mod_cast t) l
  · intro hj
    have t : ⌊2^(k.succ+d)*x⌋ + 1 ≤ J :=
      Int.add_one_le_of_lt (Int.floor_lt.mpr (by rw [E, e]; gcongr))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d)
    rw [← E]
    exact r.trans (by exact_mod_cast t)

lemma tent (u : ℝ) (j : ℤ) (l : (j:ℝ) ≤ u) (r : u ≤ j+1) :
    s u = min (u-j) (j+1-u) := by
  apply le_antisymm
  · refine le_min ((round_le u j).trans ?_) ((round_le u (j+1)).trans ?_)
    · exact (abs_of_nonneg (sub_nonneg.mpr l)).le
    · push_cast
      rw [abs_of_nonpos (sub_nonpos.mpr r)]
      linarith
  · unfold s
    rcases le_or_gt (round u) j with h|h
    · exact (min_le_left _ _).trans ((sub_le_sub_left (by exact_mod_cast h) u).trans
        (le_abs_self _))
    · have t : (j:ℝ)+1 ≤ round u := by exact_mod_cast Int.add_one_le_of_lt h
      exact (min_le_right _ _).trans (by linarith [neg_le_abs (u - round u)])

lemma straight (x : ℝ) (k : ℕ) :
    ∃ e : ℝ, |e| = 1 ∧ ∀ n > k, term (b x n) k - term (a x n) k =
      e * (b x n-a x n) := by
  let j := ⌊2^k*x⌋
  have l : (j:ℝ) ≤ 2^k*x := Int.floor_le _
  have r : 2^k*x < (j:ℝ)+1 := Int.lt_floor_add_one _
  have cell {n : ℕ} (h : k < n) {y : ℝ} (hy : y ∈ Set.Icc (a x n) (b x n)) :
      s (2^k*y) = min (2^k*y-j) (j+1-2^k*y) := by
    apply tent
    · have t := (grid h hy (2*j)).1
      push_cast at t
      linarith [t (by linarith)]
    · have t := (grid h hy (2*j+2)).2
      push_cast at t
      linarith [t (by linarith)]
  have ends (n : ℕ) := (left x n).trans (right x n).le
  by_cases mid : 2*(2^k*x) < (2:ℝ)*j+1
  · refine ⟨1, abs_one, ?_⟩
    intro n h
    have line {y : ℝ} (hy : y ∈ Set.Icc (a x n) (b x n)) :
        s (2^k*y) = 2^k*y-j := by
      have t := (grid h hy (2*j+1)).2
      push_cast at t
      rw [cell h hy, min_eq_left (by linarith [t mid])]
    rw [term, term, line (Set.right_mem_Icc.mpr (ends n)), line (Set.left_mem_Icc.mpr (ends n))]
    field_simp
    ring
  · refine ⟨-1, by norm_num, ?_⟩
    intro n h
    have line {y : ℝ} (hy : y ∈ Set.Icc (a x n) (b x n)) :
        s (2^k*y) = j+1-2^k*y := by
      have t := (grid h hy (2*j+1)).1
      push_cast at t
      rw [cell h hy, min_eq_right (by linarith [t (le_of_not_gt mid)])]
    rw [term, term, line (Set.right_mem_Icc.mpr (ends n)), line (Set.left_mem_Icc.mpr (ends n))]
    field_simp
    ring

def D (x : ℝ) (n : ℕ) := (T (b x n)-T (a x n))/(b x n-a x n)

lemma jump (x : ℝ) (n : ℕ) : |D x (n+1)-D x n| = 1 := by
  choose e he line using straight x
  have formula (m : ℕ) : D x m = ∑ k ∈ range m, e k := by
    have A : T (a x m) = ∑ k ∈ range m, term (a x m) k :=
      tsum_eq_sum (fun k hk => (integerEnd x (le_of_not_gt (mt mem_range.mpr hk))).1)
    have B : T (b x m) = ∑ k ∈ range m, term (b x m) k :=
      tsum_eq_sum (fun k hk => (integerEnd x (le_of_not_gt (mt mem_range.mpr hk))).2)
    have p := sub_pos.mpr ((left x m).trans_lt (right x m))
    rw [D, A, B, div_eq_iff p.ne', ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun k hk => line k m (mem_range.mp hk)
  rw [formula, formula, sum_range_succ, add_sub_cancel_left, he]

/-- ana.deriv.nowhere.proof. The convergent zigzag series is continuous and
has no derivative, since its shrinking dyadic chords have unit slope jumps. -/
theorem nowhere : (∀ x, Summable (term x)) ∧ Continuous T ∧ ∀ x, ¬ DifferentiableAt ℝ T x := by
  refine ⟨conv, cont, ?_⟩
  intro x h
  -- 4. Consecutive slopes would have the same limit.
  have hd : Tendsto (D x) atTop (𝓝 (deriv T x)) :=
    chords h (a x) (b x) (left x) (fun n => (right x n).le)
      (fun n => (left x n).trans_lt (right x n))
      (by simp_rw [width]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hl := ((hd.comp (tendsto_add_atTop_nat 1)).sub hd).abs
  simp only [Function.comp_def, jump, sub_self, abs_zero] at hl
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)

end Arche.Lessons.Derivatives.Nowhere
