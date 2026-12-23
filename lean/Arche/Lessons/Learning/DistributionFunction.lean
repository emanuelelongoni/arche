import Arche.Lessons.Learning.Vc
import Mathlib.Probability.CDF

/-! The empirical distribution function: `prob.learning.eg-distribution-function`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical Topology
namespace Arche.Lessons.Learning.DistributionFunction
open Shatter SharedB

/-- The class of the half-lines `(-∞, t]` with rational `t`. -/
def halfLines : Set (Set ℝ) := Set.range fun q : ℚ => Set.Iic (q : ℝ)

lemma countable : halfLines.Countable := Set.countable_range _
lemma nonempty : halfLines.Nonempty := ⟨_, 0, rfl⟩
lemma measurable : ∀ A ∈ halfLines, MeasurableSet A := by rintro _ ⟨q, rfl⟩; exact measurableSet_Iic

/-- The `j` smallest points of `S`. -/
def smallest (S : Finset ℝ) (j : ℕ) : Set ℝ := {y | ∃ i : Fin #S, i.val < j ∧ S.orderEmbOfFin rfl i = y}

lemma smallest_ncard (S : Finset ℝ) {j : ℕ} (hj : j ≤ #S) : (smallest S j).ncard = j := by
  have e : smallest S j = S.orderEmbOfFin rfl '' (({i | i.val < j} : Finset (Fin #S)) : Set (Fin #S)) := by
    ext y; simp [smallest]
  rw [e, Set.ncard_image_of_injective _ (S.orderEmbOfFin rfl).injective, Set.ncard_coe_finset,
    Fin.card_filter_val_lt, min_eq_right hj]

/-- A half-line that contains the `i`-th point exactly for `i < j` cuts out the `j` smallest. -/
lemma cut (S : Finset ℝ) (t : ℝ) (j : ℕ)
    (h : ∀ i : Fin #S, S.orderEmbOfFin rfl i ≤ t ↔ i.val < j) : Set.Iic t ∩ S = smallest S j := by
  ext y
  constructor
  · rintro ⟨hy, hS⟩
    obtain ⟨i, rfl⟩ : y ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hS
    exact ⟨i, (h i).1 hy, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(h i).2 hi, S.orderEmbOfFin_mem rfl i⟩

/-- On `k` points the half-lines cut out the `j` smallest points for the numbers `0 ≤ j ≤ k`, and
every `j` occurs. -/
lemma trace_eq (S : Finset ℝ) : trace halfLines S = smallest S '' Set.Iic #S := by
  ext B
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    let J : Finset (Fin #S) := {i | S.orderEmbOfFin rfl i ≤ (q : ℝ)}
    refine ⟨#J, (card_le_univ J).trans (by simp), (cut S q #J fun i => ?_).symm⟩
    constructor
    · intro hi
      have : Iic i ⊆ J := fun k hk => mem_filter.2 ⟨mem_univ _,
        ((S.orderEmbOfFin rfl).monotone (mem_Iic.1 hk)).trans hi⟩
      have := card_le_card this
      rw [Fin.card_Iic] at this
      omega
    · intro hi
      by_contra hq
      have : J ⊆ Iio i := fun k hk => mem_Iio.2 (by
        by_contra hk'
        exact hq (((S.orderEmbOfFin rfl).monotone (not_lt.1 hk')).trans (mem_filter.1 hk).2))
      have := card_le_card this
      rw [Fin.card_Iio] at this
      omega
  · rintro ⟨j, -, rfl⟩
    let lo : Finset ℝ := ({i | i.val < j} : Finset (Fin #S)).image (S.orderEmbOfFin rfl)
    let hi : Finset ℝ := ({i | ¬ i.val < j} : Finset (Fin #S)).image (S.orderEmbOfFin rfl)
    have lh : ∀ x ∈ lo, ∀ y ∈ hi, x < y := by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      have ha := (mem_filter.1 ha).2
      have hb := (mem_filter.1 hb).2
      exact (S.orderEmbOfFin rfl).strictMono (Fin.lt_def.2 (by omega))
    obtain ⟨m, m1, m2⟩ := Order.exists_between_finsets lo hi lh
    obtain ⟨m', m3, m4⟩ := Order.exists_between_finsets {m} hi fun x hx y hy => by
      rw [mem_singleton.1 hx]; exact m2 y hy
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (m3 m (mem_singleton_self m))
    refine ⟨_, ⟨q, rfl⟩, cut S q j fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hj
      have := m4 _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ i, hj⟩))
      linarith
    · have := m1 _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ i, h⟩))
      linarith

/-- A set of `k` points has `k + 1` traces. -/
lemma trace_ncard (S : Finset ℝ) : (trace halfLines S).ncard = #S + 1 := by
  rw [trace_eq, Set.InjOn.ncard_image]
  · rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
  · intro a ha b hb e
    rw [← smallest_ncard S ha, ← smallest_ncard S hb]
    exact congrArg _ e

/-- The growth function of the half-lines. -/
theorem growth_eq (n : ℕ) : growth halfLines n = n + 1 := by
  refine le_antisymm (growth_le fun S hS => by rw [trace_ncard]; omega) ?_
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ℝ n
  have := trace_ncard_le_growth halfLines hS.le
  rwa [trace_ncard, hS] at this

/-- The dimension is `1`: the greater of two points is never cut out alone. -/
theorem dim_one : DimEq halfLines 1 := by
  constructor
  · refine ⟨{0}, ?_, by simp⟩
    rw [shatters_iff_ncard, trace_ncard]; simp
  · intro S hS
    by_contra hc
    obtain ⟨r, hr, s, hs, hne⟩ := one_lt_card.1 (not_le.1 hc)
    wlog h : r < s generalizing r s
    · exact this s hs r hr hne.symm (lt_of_le_of_ne (not_lt.1 h) hne.symm)
    obtain ⟨_, ⟨q, rfl⟩, e⟩ := hS {s} (by simpa using hs)
    have h1 : s ∈ Set.Iic (q : ℝ) ∩ S := by rw [e]; rfl
    have h2 : r ∈ Set.Iic (q : ℝ) ∩ S := ⟨h.le.trans h1.1, hr⟩
    rw [e] at h2
    exact hne h2

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The distribution function `F(t) = μ((-∞, t])`. -/
def F (t : ℝ) : ℝ := μ.real (Set.Iic t)

/-- The empirical distribution function of a sample. -/
def Fn {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ := (#{i | x i ≤ t} : ℝ) / n

lemma F_right (t : ℝ) : Tendsto (F μ) (𝓝[>] t) (𝓝 (F μ t)) := by
  have h := ((cdf μ).right_continuous t).mono_left (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
  have e : (cdf μ : ℝ → ℝ) = F μ := funext fun s => cdf_eq_real μ s
  rwa [e] at h

lemma Fn_right {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Tendsto (Fn x) (𝓝[>] t) (𝓝 (Fn x t)) := by
  have each (i : Fin n) : ∀ᶠ s in 𝓝[>] t, (x i ≤ s ↔ x i ≤ t) := by
    by_cases h : x i ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hs)⟩
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h)] with s hs
      exact ⟨fun h' => absurd hs.2 (not_lt.2 h'), fun h' => absurd h' h⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_all.2 each] with s hs
  simp only [Fn, hs]

/-- The supremum over all real `t` is the supremum over the rational `t`. -/
lemma sup_eq {n : ℕ} (x : Fin n → ℝ) :
    ⨆ t : ℝ, |Fn x t - F μ t| = ⨆ q : ℚ, |Fn x q - F μ q| := by
  have b (t : ℝ) : |Fn x t - F μ t| ≤ 1 := by
    have h1 := Vc.freq_mem x (Set.Iic t)
    have h2 : 0 ≤ F μ t := measureReal_nonneg
    have h3 : F μ t ≤ 1 := measureReal_le_one
    change |Vc.freq x (Set.Iic t) - F μ t| ≤ 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have bq : BddAbove (Set.range fun q : ℚ => |Fn x q - F μ q|) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; exact b q⟩
  have br : BddAbove (Set.range fun t : ℝ => |Fn x t - F μ t|) := ⟨1, by rintro _ ⟨t, rfl⟩; exact b t⟩
  refine le_antisymm (ciSup_le fun t => ?_) (ciSup_le fun q => le_ciSup br (q : ℝ))
  refine le_of_tendsto_of_frequently ((Fn_right x t).sub (F_right μ t)).abs ?_
  rw [frequently_iff]
  intro U hU
  obtain ⟨u, hu, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show t < u from hu)
  exact ⟨q, sub ⟨q1, q2⟩, le_ciSup bq q⟩

lemma gap_eq {n : ℕ} (x : Fin n → ℝ) : Vc.gap μ halfLines x = ⨆ t : ℝ, |Fn x t - F μ t| := by
  rw [sup_eq]
  exact ((Set.rangeFactorization_surjective (f := fun q : ℚ => Set.Iic (q : ℝ))).iSup_comp
    (g := fun A : halfLines => |Vc.freq x (A : Set ℝ) - μ.real (A : Set ℝ)|)).symm
end

/-- `prob.learning.eg-distribution-function`. The growth function and the dimension of the
half-lines, the equality of the two suprema, the uniform bound and the two numerical cases. -/
theorem example_distribution :
    halfLines.Countable ∧ (∀ n, growth halfLines n = n + 1) ∧ DimEq halfLines 1 ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), 1 ≤ n →
      (∀ x : Fin n → ℝ, ⨆ t : ℝ, |Fn x t - F μ t| = ⨆ q : ℚ, |Fn x q - F μ q|) ∧
      ∀ ε : ℝ, 0 < ε → (sample μ n).real {x | ε < ⨆ t : ℝ, |Fn x t - F μ t|} ≤
        4 * (2 * n + 1) * exp (-(n * ε ^ 2) / 8)) ∧
    (4 * (2 * 20000 + 1) * exp (-(20000 * (1 / 10) ^ 2) / 8) = 160004 * exp (-25) ∧
      160004 * exp (-25) < 3 * (10 : ℝ)⁻¹ ^ 6) ∧
    1 < 4 * (2 * 2000 + 1) * exp (-(2000 * (1 / 10) ^ 2) / 8) := by
  refine ⟨countable, growth_eq, dim_one, fun μ _ n hn => ⟨sup_eq μ, fun ε hε => ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have h := Vc.bound μ nonempty countable measurable hn ε hε
    simp only [gap_eq, growth_eq] at h
    push_cast at h
    exact h
  · norm_num
  · have h : (2.7 : ℝ) ^ 25 < exp 25 := by
      rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) * 1 by norm_num, exp_natCast_mul]
      exact pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    norm_num at h ⊢
    linarith
  · have h : exp (5 / 2) < 27 := by
      refine (exp_lt_exp.2 (by norm_num : (5 / 2 : ℝ) < ((3 : ℕ) : ℝ) * 1)).trans ?_
      rw [exp_natCast_mul]
      calc exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ (by linarith [exp_one_lt_d9]) (exp_pos _).le (by norm_num)
        _ = 27 := by norm_num
    rw [show -(2000 * (1 / 10 : ℝ) ^ 2) / 8 = -(5 / 2) by norm_num, exp_neg, ← div_eq_mul_inv,
      lt_div_iff₀ (exp_pos _)]
    linarith

end Arche.Lessons.Learning.DistributionFunction
