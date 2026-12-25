import Arche.Developments.EverySetDecided.Claim3
import Mathlib.Data.PNat.Interval

set_option autoImplicit false

namespace Arche.Developments.EverySetDecided.Claim6

/-!
Certificate for the claim `m6` of `dev.top.filters.compact-tests.every-set-decided`, stated in the
problem "A limit for every bounded sequence".

The bounded sequences `BSeq`, their sums and products, the sequence `zeroOne` (`0, 1, 0, 1, …`) and
the rules `Usual`, `Sums` and `Products` are those of `Claim1`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra)
open Claim1

/-- The limit along `𝓤` as in the problem. -/
def IsLim (𝓤 : Set (Set ℕ+)) (x : ℕ+ → ℝ) (L : ℝ) : Prop := ∀ ε > 0, {n | |x n - L| < ε} ∈ 𝓤

/-- `lim` is the limit along `𝓤`: its value at `x` is the only number that is a limit of `x`. -/
def IsLimitAlong (𝓤 : Set (Set ℕ+)) (lim : BSeq → ℝ) : Prop :=
  ∀ (x : BSeq) (L : ℝ), IsLim 𝓤 x.1 L ↔ L = lim x

/-- The sequence `x₂, x₃, x₄, …`. -/
def shift (x : BSeq) : BSeq := ⟨fun n => x.1 (n + 1), by
  obtain ⟨M, hM⟩ := x.2
  exact ⟨M, fun n => hM (n + 1)⟩⟩

/-- The averages `(x₁ + … + xₙ) / n`. -/
noncomputable def mean (x : BSeq) : BSeq := ⟨fun n => (∑ k ∈ Finset.Icc 1 n, x.1 k) / n, by
  obtain ⟨M, hM⟩ := x.2
  refine ⟨M, fun n => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 n.pos
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hM k).trans ?_)
  simp [mul_comm]⟩

/-- The limit does not change when the sequence is moved by one place. -/
def ShiftInvariant (lim : BSeq → ℝ) : Prop := ∀ x, lim (shift x) = lim x

section
variable {𝓤 : Set (Set ℕ+)}

/-- There is exactly one limit along each ultrafilter. -/
theorem exists_limitAlong (hU : IsUltra 𝓤) : ∃ lim, IsLimitAlong 𝓤 lim := by
  choose lim h1 h2 using fun x : BSeq => Claim3.unique_limit hU x.2
  refine ⟨lim, fun x L => ⟨fun h => h2 x L ((Claim3.limit_iff hU _ _).2 h), ?_⟩⟩
  rintro rfl
  exact (Claim3.limit_iff hU _ _).1 (h1 x)

/-- The set of the good places misses only finitely many. -/
theorem isLim_of_tends (hc : ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤) {x : ℕ+ → ℝ} {a : ℝ}
    (h : Tends x a) : IsLim 𝓤 x a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact hc _ ((finite_Iio N).subset fun n hn => not_le.1 fun hle => hn (hN n hle))

theorem isLim_add (hU : IsUltra 𝓤) {x y : ℕ+ → ℝ} {L L' : ℝ} (hx : IsLim 𝓤 x L)
    (hy : IsLim 𝓤 y L') : IsLim 𝓤 (fun n => x n + y n) (L + L') := by
  intro ε hε
  refine hU.larger _ (hU.inter _ (hx _ (half_pos hε)) _ (hy _ (half_pos hε))) _ ?_
  rintro n ⟨h1, h2⟩
  have h1' := abs_lt.1 (show |x n - L| < ε / 2 from h1)
  have h2' := abs_lt.1 (show |y n - L'| < ε / 2 from h2)
  change |x n + y n - (L + L')| < ε
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The limit of a sequence with `|yₙ| ≤ M` satisfies `|L'| ≤ M`. -/
theorem isLim_bound (hU : IsUltra 𝓤) {y : ℕ+ → ℝ} {L' M : ℝ} (hM : ∀ n, |y n| ≤ M)
    (hy : IsLim 𝓤 y L') : |L'| ≤ M := by
  by_contra hlt
  obtain ⟨n, hn⟩ := pointExists hU.proper (hy _ (sub_pos.2 (not_le.1 hlt)))
  have h1 : |y n - L'| < |L'| - M := hn
  have h2 := abs_sub_abs_le_abs_sub L' (y n)
  rw [abs_sub_comm] at h2
  linarith [hM n]

/-- `|xy - LL'| ≤ |x| |y - L'| + |L'| |x - L| ≤ 2Mε`. -/
theorem isLim_mul (hU : IsUltra 𝓤) {x y : ℕ+ → ℝ} {L L' M : ℝ} (hxM : ∀ n, |x n| ≤ M)
    (hyM : ∀ n, |y n| ≤ M) (hx : IsLim 𝓤 x L) (hy : IsLim 𝓤 y L') :
    IsLim 𝓤 (fun n => x n * y n) (L * L') := by
  have hL := isLim_bound hU hyM hy
  have hM : 0 ≤ M := (abs_nonneg _).trans hL
  intro δ hδ
  obtain ⟨ε, hε, hlt⟩ : ∃ ε > 0, 2 * M * ε < δ := by
    refine ⟨δ / (2 * M + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  refine hU.larger _ (hU.inter _ (hx ε hε) _ (hy ε hε)) _ ?_
  rintro n ⟨h1, h2⟩
  have h1' : |x n - L| ≤ ε := le_of_lt h1
  have h2' : |y n - L'| ≤ ε := le_of_lt h2
  change |x n * y n - L * L'| < δ
  calc |x n * y n - L * L'| = |x n * (y n - L') + L' * (x n - L)| := by ring_nf
    _ ≤ |x n| * |y n - L'| + |L'| * |x n - L| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ M * ε + M * ε := by
      have := hxM n
      gcongr
    _ = 2 * M * ε := by ring
    _ < δ := hlt

theorem common_bound (x y : BSeq) : ∃ M : ℝ, (∀ n, |x.1 n| ≤ M) ∧ ∀ n, |y.1 n| ≤ M := by
  obtain ⟨M, hM⟩ := x.2
  obtain ⟨K, hK⟩ := y.2
  exact ⟨max M K, fun n => (hM n).trans (le_max_left _ _), fun n => (hK n).trans (le_max_right _ _)⟩

/-- The limit along an ultrafilter obeys the rules. -/
theorem rules (hU : IsUltra 𝓤) (hc : ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤) {lim : BSeq → ℝ}
    (h : IsLimitAlong 𝓤 lim) : Usual lim ∧ Sums lim ∧ Products lim := by
  refine ⟨fun x a ha => ((h x a).1 (isLim_of_tends hc ha)).symm, fun x y => ?_, fun x y => ?_⟩
  · exact ((h (plus x y) _).1 (isLim_add hU ((h x _).2 rfl) ((h y _).2 rfl))).symm
  · obtain ⟨M, hx, hy⟩ := common_bound x y
    exact ((h (times x y) _).1 (isLim_mul hU hx hy ((h x _).2 rfl) ((h y _).2 rfl))).symm

end

/-! ### Averages -/

theorem sum_succ (x : ℕ+ → ℝ) (n : ℕ+) :
    ∑ k ∈ Finset.Icc 1 (n + 1), x k = ∑ k ∈ Finset.Icc 1 n, x k + x (n + 1) := by
  have e : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    have h1 : (1 : ℕ+) ≤ k := bot_le
    simp only [Finset.mem_Icc, Finset.mem_insert, h1, true_and]
    rw [le_iff_eq_or_lt, PNat.lt_add_one_iff]
  rw [e, Finset.sum_insert, add_comm]
  simp only [Finset.mem_Icc, not_and, not_le]
  exact fun _ => PNat.lt_add_right n 1

/-- Moving the sequence changes the sum by `xₙ₊₁ - x₁`. -/
theorem sum_shift (x : ℕ+ → ℝ) (n : ℕ+) :
    ∑ k ∈ Finset.Icc 1 n, x (k + 1) = ∑ k ∈ Finset.Icc 1 n, x k + (x (n + 1) - x 1) := by
  induction n using PNat.recOn with
  | one => simp
  | succ n ih =>
    rw [sum_succ (fun k => x (k + 1)), ih, sum_succ]
    ring

/-- A bounded quantity divided by `n` tends to `0`. -/
theorem tends_div {x : ℕ+ → ℝ} {M : ℝ} (h : ∀ n, |x n| ≤ M) : Tends (fun n => x n / n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  refine ⟨N.succPNat, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 n.pos
  have h1 : (N : ℝ) ≤ n := Nat.cast_le.2 ((Nat.le_succ N).trans hn)
  rw [sub_zero, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  have h2 := (div_lt_iff₀ hε).1 hN
  nlinarith [h n]

/-- The averages of a convergent sequence converge to the same limit. -/
theorem mean_tends {x : BSeq} {a : ℝ} (h : Tends x.1 a) : Tends (mean x).1 a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  -- up to `n` the deviations have a sum of at most `C + n ε / 2`
  let C : ℝ := ∑ k ∈ Finset.Icc 1 N, |x.1 k - a|
  have hC : ∀ n : ℕ+, |∑ k ∈ Finset.Icc 1 n, (x.1 k - a)| ≤ C + n * (ε / 2) := by
    intro n
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ k ∈ Finset.Icc 1 n, |x.1 k - a| ≤
        (if k ∈ Finset.Icc 1 N then |x.1 k - a| else 0) + ε / 2 := by
      intro k _
      split_ifs with hk
      · linarith
      · have : N ≤ k := by
          rw [Finset.mem_Icc, not_and] at hk
          exact (not_le.1 (hk bot_le)).le
        linarith [hN k this]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, PNat.card_Icc, ← Finset.sum_filter]
    have h2 : ∑ k ∈ (Finset.Icc 1 n).filter (· ∈ Finset.Icc 1 N), |x.1 k - a| ≤ C :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2)
        fun _ _ _ => abs_nonneg _
    simpa using h2
  obtain ⟨K, hK⟩ := tends_div (x := fun _ => C) (M := |C|) (fun _ => le_rfl) (ε / 2) (half_pos hε)
  refine ⟨K, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 n.pos
  have e : (mean x).1 n - a = (∑ k ∈ Finset.Icc 1 n, (x.1 k - a)) / n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, PNat.card_Icc]
    simp only [mean]
    field_simp
    simp
  rw [e, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
  have h3 : C / n < ε / 2 := by
    have := hK n hn
    rw [sub_zero] at this
    exact (le_abs_self _).trans_lt this
  rw [div_lt_iff₀ hn0] at h3
  linarith [hC n]

theorem mean_plus (x y : BSeq) : mean (plus x y) = plus (mean x) (mean y) := by
  refine Subtype.ext (funext fun n => ?_)
  simp only [mean, plus, Finset.sum_add_distrib, add_div]

/-- The averages of the shifted sequence differ by `(xₙ₊₁ - x₁) / n`. -/
theorem mean_shift (x : BSeq) (n : ℕ+) :
    (mean (shift x)).1 n = (mean x).1 n + (x.1 (n + 1) - x.1 1) / n := by
  simp only [mean, shift]
  rw [sum_shift, add_div]

theorem zeroOne_shift : Tends (plus zeroOne (shift zeroOne)).1 1 := by
  intro ε hε
  refine ⟨1, fun n _ => ?_⟩
  have e : (plus zeroOne (shift zeroOne)).1 n = 1 := by
    by_cases hn : Even (n : ℕ) <;> simp [plus, shift, zeroOne, ind, hn, Nat.even_add_one]
  rw [e, sub_self, abs_zero]
  exact hε

/-- The limit of the averages. -/
theorem mean_rules {𝓤 : Set (Set ℕ+)} (hU : IsUltra 𝓤) (hc : ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤)
    {lim : BSeq → ℝ} (h : IsLimitAlong 𝓤 lim) :
    Usual (fun x => lim (mean x)) ∧ Sums (fun x => lim (mean x)) ∧
      ShiftInvariant (fun x => lim (mean x)) ∧ lim (mean zeroOne) = 1 / 2 := by
  obtain ⟨h1, h2, _⟩ := rules hU hc h
  have usual : Usual fun x => lim (mean x) := fun x a ha => h1 _ _ (mean_tends ha)
  have sums : Sums fun x => lim (mean x) := fun x y => by
    simp only [mean_plus]
    exact h2 _ _
  have inv : ShiftInvariant fun x => lim (mean x) := fun x => by
    obtain ⟨M, hM⟩ := x.2
    have hd : Tends (fun n : ℕ+ => (x.1 (n + 1) - x.1 1) / n) 0 :=
      tends_div (M := M + M) fun n => (abs_sub _ _).trans (add_le_add (hM _) (hM _))
    have h3 := isLim_add hU ((h (mean x) _).2 rfl) (isLim_of_tends hc hd)
    rw [add_zero] at h3
    refine ((h (mean (shift x)) _).1 ?_).symm
    have e : (mean (shift x)).1 = fun n => (mean x).1 n + (x.1 (n + 1) - x.1 1) / n :=
      funext (mean_shift x)
    rw [e]
    exact h3
  refine ⟨usual, sums, inv, ?_⟩
  have e1 := usual _ _ zeroOne_shift
  have e2 := sums zeroOne (shift zeroOne)
  have e3 := inv zeroOne
  simp only at e1 e2 e3
  linarith

/-- The claim `m6`. -/
theorem certificate :
    -- the limit along an ultrafilter
    (∀ 𝓤 : Set (Set ℕ+), IsUltra 𝓤 → (∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤) →
      (∃ lim, IsLimitAlong 𝓤 lim) ∧ ∀ lim, IsLimitAlong 𝓤 lim →
        (Usual lim ∧ Sums lim ∧ Products lim) ∧
        -- the limit of the averages
        Usual (fun x => lim (mean x)) ∧ Sums (fun x => lim (mean x)) ∧
        ShiftInvariant (fun x => lim (mean x)) ∧ lim (mean zeroOne) = 1 / 2) ∧
    -- such ultrafilters exist
    (∃ 𝓤 : Set (Set ℕ+), IsUltra 𝓤 ∧ ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤) ∧
    -- no limit obeys all the rules and does not change when the sequence is moved by one place
    ¬ ∃ lim : BSeq → ℝ, Usual lim ∧ Sums lim ∧ Products lim ∧ ShiftInvariant lim := by
  refine ⟨fun 𝓤 hU hc => ⟨exists_limitAlong hU, fun lim h => ⟨rules hU hc h, mean_rules hU hc h⟩⟩,
    Claim2.exists_free, ?_⟩
  rintro ⟨lim, h1, h2, h3, h4⟩
  have e1 := h1 _ _ zeroOne_shift
  rw [h2, h4] at e1
  rcases lim_ind h3 {n | Even (n : ℕ)} with h | h <;>
    · change lim zeroOne = _ at h
      rw [h] at e1
      norm_num at e1

end Arche.Developments.EverySetDecided.Claim6
