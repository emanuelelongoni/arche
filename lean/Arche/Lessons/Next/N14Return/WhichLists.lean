import Arche.Lessons.Next.N14Return.Times
import Arche.Lessons.Next.N14Return.SomeReturn
import Mathlib.MeasureTheory.Measure.Real

/-! Four lists of times. -/

open MeasureTheory Finset
namespace Arche.Lessons.Next.N14Return.WhichLists
open Times

/-- Step 1. No power of two is divisible by `3`. -/
lemma powers : ¬ Unavoidable {n | ∃ k, n = 2^k} := by
  refine avoided_by_cycle (q := 3) (by norm_num) ?_
  rintro _ ⟨k, rfl⟩ h
  exact absurd (Nat.prime_three.dvd_of_dvd_pow h) (by norm_num)

/-- Step 1. A square leaves the remainder `0` or `1` on division by `3`, so `n² + 1` leaves `1` or `2`. -/
lemma squaresPlus : ¬ Unavoidable {n | ∃ k ≥ 1, n = k^2+1} := by
  refine avoided_by_cycle (q := 3) (by norm_num) ?_
  rintro _ ⟨k, _, rfl⟩ h
  have sq : k^2 % 3 = 0 ∨ k^2 % 3 = 1 := by
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [Nat.pow_mod, h]
  omega

/-- Step 2. With `T` also `T^7` preserves the measure, and some return of `T^7` is one of `T`. -/
lemma sevens : Unavoidable {n | 1 ≤ n ∧ 7 ∣ n} := by
  intro X _ μ _ T hT A mA pos
  obtain ⟨n, hn, _, h⟩ := SomeReturn.some_return_soon (hT.iterate 7) mA pos
  rw [← Function.iterate_mul] at h
  exact ⟨7*n, ⟨by omega, n, rfl⟩, h⟩

/-- Step 3. More than `1/a` preimages of a set of the measure `a` cannot be disjoint. -/
lemma differences {m : ℕ → ℤ} (hm : StrictMono m) :
    Unavoidable {n | ∃ i j, i < j ∧ (n:ℤ) = m j-m i} := by
  intro X _ μ _ T hT A mA pos
  -- add one number to all members, so that they are at least `0`
  let p (i : ℕ) : ℕ := (m i-m 0).toNat
  have hp (i : ℕ) : (p i : ℤ) = m i-m 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm.monotone (Nat.zero_le i)))
  have a0 : 0 < μ.real A := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  obtain ⟨r, hr⟩ := exists_nat_gt (1/μ.real A)
  rw [div_lt_iff₀ a0] at hr
  have meet : ∃ i j, i < j ∧ 0 < μ (T^[p i] ⁻¹' A ∩ T^[p j] ⁻¹' A) := by
    by_contra! none
    have total := measure_biUnion_finset₀ (μ := μ) (s := range r) (f := fun i => T^[p i] ⁻¹' A)
      (fun i _ j _ ne => by
        rcases lt_or_gt_of_ne ne with h | h
        · exact nonpos_iff_eq_zero.mp (none i j h)
        · change μ (_ ∩ _) = 0
          rw [Set.inter_comm]
          exact nonpos_iff_eq_zero.mp (none j i h))
      (fun i _ => ((hT.measurable.iterate _) mA).nullMeasurableSet)
    simp only [(hT.iterate _).measure_preimage mA.nullMeasurableSet, sum_const, card_range,
      nsmul_eq_mul] at total
    have le1 : (r:ENNReal)*μ A ≤ 1 := by rw [← total]; exact prob_le_one
    have := ENNReal.toReal_mono ENNReal.one_ne_top le1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, ← measureReal_def] at this
    linarith
  obtain ⟨i, j, lt, h⟩ := meet
  have lt' := hm lt
  have h1 := hp i
  have h2 := hp j
  have le : p i ≤ p j := by omega
  refine ⟨p j-p i, ⟨i, j, lt, by omega⟩, ?_⟩
  have e : T^[p i] ⁻¹' A ∩ T^[p j] ⁻¹' A = T^[p i] ⁻¹' (A ∩ T^[p j-p i] ⁻¹' A) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, ← Function.iterate_add_apply]
    rw [Nat.sub_add_cancel le]
  rwa [e, (hT.iterate _).measure_preimage
    (mA.inter ((hT.measurable.iterate _) mA)).nullMeasurableSet] at h

/-- `x.ana.recurrence.which-lists.solution`. The set of the powers of two and the set of the numbers
`n² + 1` with `n ≥ 1` can be avoided. The positive multiples of `7` are unavoidable, and so are the
differences `m_j - m_i` with `i < j` of any infinite sequence `m_0 < m_1 < ⋯` of integers. In particular
the differences `2^j - 2^i` with `1 ≤ i < j` are unavoidable. -/
theorem whichLists :
    ¬ Unavoidable {n | ∃ k, n = 2^k} ∧
    ¬ Unavoidable {n | ∃ k ≥ 1, n = k^2+1} ∧
    Unavoidable {n | 1 ≤ n ∧ 7 ∣ n} ∧
    (∀ m : ℕ → ℤ, StrictMono m → Unavoidable {n | ∃ i j, i < j ∧ (n:ℤ) = m j-m i}) ∧
    Unavoidable {n | ∃ i j, 1 ≤ i ∧ i < j ∧ n = 2^j-2^i} := by
  refine ⟨powers, squaresPlus, sevens, fun m hm => differences hm, ?_⟩
  have mono : StrictMono fun i : ℕ => (2:ℤ)^(i+1) := fun i j h =>
    pow_lt_pow_right₀ (by norm_num) (by omega)
  intro X _ μ _ T hT A mA pos
  obtain ⟨n, ⟨i, j, lt, e⟩, h⟩ := differences mono X μ T hT A mA pos
  refine ⟨n, ⟨i+1, j+1, by omega, by omega, ?_⟩, h⟩
  have : (2:ℕ)^(i+1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [this]
  exact e

end Arche.Lessons.Next.N14Return.WhichLists
