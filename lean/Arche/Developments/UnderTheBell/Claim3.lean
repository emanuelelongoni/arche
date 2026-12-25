import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Set Function Finset

namespace Arche.Developments.UnderTheBell.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.integral.gaussian.under-the-bell`, the argument with small
boxes of the section "A loaf cut in two directions".

The rectangle is `[a, b] × [c, d]`. It is cut by numbers `a = x 0 ≤ x 1 ≤ … ≤ x m = b` and
`c = y 0 ≤ y 1 ≤ … ≤ y n = d` into `m * n` boxes.
-/

/-- `x 0, …, x n` cut the interval from `a` to `b` into `n` pieces. -/
def Cut (a b : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop :=
  x 0 = a ∧ x n = b ∧ ∀ i < n, x i ≤ x (i + 1)

/-- The box number `(i, j)`. -/
def box (x y : ℕ → ℝ) (i j : ℕ) : Set (ℝ × ℝ) := Set.Icc (x i) (x (i + 1)) ×ˢ Set.Icc (y j) (y (j + 1))

/-- The area of the box number `(i, j)`. -/
def area (x y : ℕ → ℝ) (i j : ℕ) : ℝ := (x (i + 1) - x i) * (y (j + 1) - y j)

/-- The smallest value of `f` on a set (it is attained on every box, see the certificate). -/
noncomputable def least (f : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : ℝ := sInf (uncurry f '' S)

/-- The largest value of `f` on a set (it is attained on every box, see the certificate). -/
noncomputable def largest (f : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : ℝ := sSup (uncurry f '' S)

/-- Smallest value times area, summed over all boxes. -/
noncomputable def lower (f : ℝ → ℝ → ℝ) (m n : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range n, least f (box x y i j) * area x y i j

/-- Largest value times area, summed over all boxes. -/
noncomputable def upper (f : ℝ → ℝ → ℝ) (m n : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range n, largest f (box x y i j) * area x y i j

theorem Cut.mono {a b : ℝ} {n : ℕ} {x : ℕ → ℝ} (h : Cut a b n x) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.2.2 k (by omega))

theorem Cut.sub {a b : ℝ} {n : ℕ} {x : ℕ → ℝ} (h : Cut a b n x) {i : ℕ} (hi : i < n) :
    Set.Icc (x i) (x (i + 1)) ⊆ Set.Icc a b := by
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [← h.1]; exact h.mono (Nat.zero_le _) hi.le
  · rw [← h.2.1]; exact h.mono hi le_rfl

theorem Cut.sum {a b : ℝ} {n : ℕ} {x : ℕ → ℝ} (h : Cut a b n x) :
    ∑ i ∈ range n, (x (i + 1) - x i) = b - a := by
  rw [sum_range_sub, h.1, h.2.1]

/-- On one box: `m ≤ f ≤ M` is integrated over `y` and then over `x`. -/
theorem one_box {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F)) {p q r s m M : ℝ} (hpq : p ≤ q)
    (hrs : r ≤ s) (h : ∀ u ∈ Set.Icc p q, ∀ v ∈ Set.Icc r s, m ≤ F u v ∧ F u v ≤ M) :
    m * ((q - p) * (s - r)) ≤ ∫ u in p..q, ∫ v in r..s, F u v ∧
      ∫ u in p..q, ∫ v in r..s, F u v ≤ M * ((q - p) * (s - r)) := by
  have c1 : Continuous fun u => ∫ v in r..s, F u v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF r s
  have c2 (u : ℝ) : Continuous (F u) := hF.comp (by fun_prop : Continuous fun v => (u, v))
  constructor
  · have := intervalIntegral.integral_mono_on hpq (intervalIntegrable_const (c := m * (s - r)))
      (c1.intervalIntegrable (μ := MeasureTheory.volume) p q) (fun u hu => by
        have := intervalIntegral.integral_mono_on hrs (intervalIntegrable_const (c := m))
          ((c2 u).intervalIntegrable (μ := MeasureTheory.volume) r s) (fun v hv => (h u hu v hv).1)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on hpq
      (c1.intervalIntegrable (μ := MeasureTheory.volume) p q)
      (intervalIntegrable_const (c := M * (s - r))) (fun u hu => by
        have := intervalIntegral.integral_mono_on hrs
          ((c2 u).intervalIntegrable (μ := MeasureTheory.volume) r s)
          (intervalIntegrable_const (c := M)) (fun v hv => (h u hu v hv).2)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- The iterated integral is the sum of the iterated integrals over the boxes. -/
theorem sum_boxes {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F)) {a b c d : ℝ} {m n : ℕ}
    {x y : ℕ → ℝ} (hx : Cut a b m x) (hy : Cut c d n y) :
    ∫ u in a..b, ∫ v in c..d, F u v =
      ∑ i ∈ range m, ∑ j ∈ range n, ∫ u in x i..x (i + 1), ∫ v in y j..y (j + 1), F u v := by
  have c1 (r s : ℝ) : Continuous fun u => ∫ v in r..s, F u v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF r s
  have c2 (u : ℝ) : Continuous (F u) := hF.comp (by fun_prop : Continuous fun v => (u, v))
  rw [← hx.1, ← hx.2.1,
    ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => (c1 c d).intervalIntegrable _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (c1 _ _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← hy.1, ← hy.2.1,
    ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => (c2 u).intervalIntegrable _ _)]

/-- Both orders lie between the two sums, for a function that is continuous everywhere. -/
theorem between {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F)) {a b c d : ℝ} {m n : ℕ}
    {x y : ℕ → ℝ} (hx : Cut a b m x) (hy : Cut c d n y) {l g : ℕ → ℕ → ℝ}
    (h : ∀ i < m, ∀ j < n, ∀ u ∈ Set.Icc (x i) (x (i + 1)), ∀ v ∈ Set.Icc (y j) (y (j + 1)),
      l i j ≤ F u v ∧ F u v ≤ g i j) :
    (∑ i ∈ range m, ∑ j ∈ range n, l i j * area x y i j ≤ ∫ u in a..b, ∫ v in c..d, F u v ∧
      ∫ u in a..b, ∫ v in c..d, F u v ≤ ∑ i ∈ range m, ∑ j ∈ range n, g i j * area x y i j) ∧
    (∑ i ∈ range m, ∑ j ∈ range n, l i j * area x y i j ≤ ∫ v in c..d, ∫ u in a..b, F u v ∧
      ∫ v in c..d, ∫ u in a..b, F u v ≤ ∑ i ∈ range m, ∑ j ∈ range n, g i j * area x y i j) := by
  have hG : Continuous (uncurry fun v u => F u v) := hF.comp continuous_swap
  rw [sum_boxes hF hx hy, sum_boxes hG hy hx, sum_comm (s := range n)]
  have A {i j : ℕ} (hi : i ∈ range m) (hj : j ∈ range n) :=
    one_box hF (hx.2.2 i (mem_range.1 hi)) (hy.2.2 j (mem_range.1 hj))
      (h i (mem_range.1 hi) j (mem_range.1 hj))
  have B {i j : ℕ} (hi : i ∈ range m) (hj : j ∈ range n) :=
    one_box hG (hy.2.2 j (mem_range.1 hj)) (hx.2.2 i (mem_range.1 hi))
      (fun v hv u hu => h i (mem_range.1 hi) j (mem_range.1 hj) u hu v hv)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  · exact (A hi hj).1
  · exact (A hi hj).2
  · rw [area, mul_comm (x (i + 1) - x i)]; exact (B hi hj).1
  · rw [area, mul_comm (x (i + 1) - x i)]; exact (B hi hj).2

/-- The cut into `n` equal pieces. -/
noncomputable def equal (a b : ℝ) (n : ℕ) (i : ℕ) : ℝ := a + i * ((b - a) / n)

theorem equal_cut {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) : Cut a b n (equal a b n) := by
  have : (n : ℝ) ≠ 0 := by positivity
  refine ⟨by simp [equal], by unfold equal; field_simp; ring, fun i _ => ?_⟩
  have h0 : 0 ≤ (b - a) / n := div_nonneg (by linarith) (by positivity)
  unfold equal
  push_cast
  linarith

/-- The claim `m3`. -/
theorem certificate {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    -- on each box of each cutting there is a smallest and a largest value
    (∀ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x → Cut c d n y → ∀ i < m, ∀ j < n,
      IsLeast (uncurry f '' box x y i j) (least f (box x y i j)) ∧
      IsGreatest (uncurry f '' box x y i j) (largest f (box x y i j))) ∧
    -- both iterated integrals lie between the two sums, for each cutting
    (∀ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x → Cut c d n y →
      (lower f m n x y ≤ ∫ u in a..b, ∫ v in c..d, f u v ∧
        ∫ u in a..b, ∫ v in c..d, f u v ≤ upper f m n x y) ∧
      (lower f m n x y ≤ ∫ v in c..d, ∫ u in a..b, f u v ∧
        ∫ v in c..d, ∫ u in a..b, f u v ≤ upper f m n x y)) ∧
    -- if all boxes are small enough, the two sums are as close as one likes
    (∀ ε > 0, ∃ δ > 0, ∀ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x → Cut c d n y →
      (∀ i < m, x (i + 1) - x i < δ) → (∀ j < n, y (j + 1) - y j < δ) →
      upper f m n x y - lower f m n x y < ε) ∧
    -- and there are cuttings into boxes as small as one likes
    (∀ δ > 0, ∃ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x ∧ Cut c d n y ∧
      (∀ i < m, x (i + 1) - x i < δ) ∧ ∀ j < n, y (j + 1) - y j < δ) ∧
    -- so the two iterated integrals agree
    ∫ u in a..b, ∫ v in c..d, f u v = ∫ v in c..d, ∫ u in a..b, f u v := by
  have ext : ∀ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x → Cut c d n y → ∀ i < m, ∀ j < n,
      IsLeast (uncurry f '' box x y i j) (least f (box x y i j)) ∧
      IsGreatest (uncurry f '' box x y i j) (largest f (box x y i j)) := by
    intro m n x y hx hy i hi j hj
    have k : IsCompact (uncurry f '' box x y i j) :=
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hf.mono (Set.prod_mono (hx.sub hi) (hy.sub hj)))
    have ne : (uncurry f '' box x y i j).Nonempty :=
      ((Set.nonempty_Icc.2 (hx.2.2 i hi)).prod (Set.nonempty_Icc.2 (hy.2.2 j hj))).image _
    exact ⟨k.isLeast_sInf ne, k.isGreatest_sSup ne⟩
  -- `F` is `f`, continued outside the rectangle by the values at the edge
  let F : ℝ → ℝ → ℝ := fun u v => f (projIcc a b hab u) (projIcc c d hcd v)
  have hF : Continuous (uncurry F) := by
    refine hf.comp_continuous (f := fun p : ℝ × ℝ =>
      ((projIcc a b hab p.1 : ℝ), (projIcc c d hcd p.2 : ℝ))) (by fun_prop) fun p => ?_
    exact ⟨(projIcc a b hab p.1).2, (projIcc c d hcd p.2).2⟩
  have eF : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc c d, F u v = f u v := by
    intro u hu v hv
    simp only [F, projIcc_of_mem _ hu, projIcc_of_mem _ hv]
  have e1 : ∫ u in a..b, ∫ v in c..d, F u v = ∫ u in a..b, ∫ v in c..d, f u v := by
    refine intervalIntegral.integral_congr fun u hu => intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hab] at hu
    rw [uIcc_of_le hcd] at hv
    exact eF u hu v hv
  have e2 : ∫ v in c..d, ∫ u in a..b, F u v = ∫ v in c..d, ∫ u in a..b, f u v := by
    refine intervalIntegral.integral_congr fun v hv => intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hab] at hu
    rw [uIcc_of_le hcd] at hv
    exact eF u hu v hv
  have btw : ∀ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x → Cut c d n y →
      (lower f m n x y ≤ ∫ u in a..b, ∫ v in c..d, f u v ∧
        ∫ u in a..b, ∫ v in c..d, f u v ≤ upper f m n x y) ∧
      (lower f m n x y ≤ ∫ v in c..d, ∫ u in a..b, f u v ∧
        ∫ v in c..d, ∫ u in a..b, f u v ≤ upper f m n x y) := by
    intro m n x y hx hy
    rw [← e1, ← e2]
    refine between hF hx hy fun i hi j hj u hu v hv => ?_
    rw [eF u (hx.sub hi hu) v (hy.sub hj hv)]
    obtain ⟨p, q⟩ := ext m n x y hx hy i hi j hj
    exact ⟨p.2 ⟨(u, v), ⟨hu, hv⟩, rfl⟩, q.2 ⟨(u, v), ⟨hu, hv⟩, rfl⟩⟩
  have close : ∀ ε > 0, ∃ δ > 0, ∀ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x → Cut c d n y →
      (∀ i < m, x (i + 1) - x i < δ) → (∀ j < n, y (j + 1) - y j < δ) →
      upper f m n x y - lower f m n x y < ε := by
    intro ε hε
    set A := (b - a) * (d - c) with hA
    have A0 : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
    have uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 uc (ε / (A + 1)) (by positivity)
    refine ⟨δ, hδ, fun m n x y hx hy mx my => ?_⟩
    have key : upper f m n x y - lower f m n x y ≤ ε / (A + 1) * A := by
      have s : ∑ i ∈ range m, ∑ j ∈ range n, ε / (A + 1) * area x y i j = ε / (A + 1) * A := by
        simp only [area, ← mul_sum, ← sum_mul, hx.sum, hy.sum, hA]
      rw [← s, upper, lower, ← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      rw [← sub_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sub_nonneg.2 (hx.2.2 i hi))
        (sub_nonneg.2 (hy.2.2 j hj)))
      obtain ⟨⟨⟨p, hp, ep⟩, -⟩, ⟨q, hq, eq⟩, -⟩ := ext m n x y hx hy i hi j hj
      rw [← ep, ← eq]
      have h := H q ⟨hx.sub hi hq.1, hy.sub hj hq.2⟩ p ⟨hx.sub hi hp.1, hy.sub hj hp.2⟩ (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨(Real.dist_le_of_mem_Icc hq.1 hp.1).trans_lt (mx i hi),
          (Real.dist_le_of_mem_Icc hq.2 hp.2).trans_lt (my j hj)⟩)
      exact (le_abs_self _).trans h.le
    refine key.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have small : ∀ δ > 0, ∃ (m n : ℕ) (x y : ℕ → ℝ), Cut a b m x ∧ Cut c d n y ∧
      (∀ i < m, x (i + 1) - x i < δ) ∧ ∀ j < n, y (j + 1) - y j < δ := by
    have one : ∀ {p q : ℝ}, p ≤ q → ∀ δ > 0, ∃ (n : ℕ) (x : ℕ → ℝ), Cut p q n x ∧
        ∀ i < n, x (i + 1) - x i < δ := by
      intro p q hpq δ hδ
      obtain ⟨n, hn⟩ := exists_nat_gt ((q - p) / δ)
      have h0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hn
      refine ⟨n, equal p q n, equal_cut hpq (by exact_mod_cast h0), fun i _ => ?_⟩
      have : equal p q n (i + 1) - equal p q n i = (q - p) / n := by
        unfold equal; push_cast; ring
      rw [this, div_lt_iff₀ h0]
      rw [div_lt_iff₀ hδ] at hn
      linarith
    intro δ hδ
    obtain ⟨m, x, hx, sx⟩ := one hab δ hδ
    obtain ⟨n, y, hy, sy⟩ := one hcd δ hδ
    exact ⟨m, n, x, y, hx, hy, sx, sy⟩
  refine ⟨ext, btw, close, small, ?_⟩
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := close ε hε
  obtain ⟨m, n, x, y, hx, hy, sx, sy⟩ := small δ hδ
  have h1 := h m n x y hx hy sx sy
  obtain ⟨⟨p, q⟩, r, s⟩ := btw m n x y hx hy
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Arche.Developments.UnderTheBell.Claim3
