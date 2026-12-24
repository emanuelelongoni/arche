import Arche.Lessons.Nonstandard.Calculus
import Arche.Lessons.Nonstandard.Internal

open Filter
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.Intermediate
noncomputable section

variable {U : Ultrafilter ℕ}

/-- The `k ∈ *ℕ` with `k ≤ N` and `f(k/N) > 0`. -/
def positive (f : ℝ → ℝ) (N : Hyper U) : Set (Hyper U) :=
  {k | k ∈ starNat ∧ k ≤ N ∧ 0 < fn f (k / N)}

/-- It is the internal set given by the sets `{k ≤ Nₙ : f(k/Nₙ) > 0}`. -/
lemma internal_positive (f : ℝ → ℝ) (N : Hyper U) : Shared.Internal (positive f N) := by
  obtain ⟨b, rfl⟩ := exists_rep N
  refine ⟨fun n => {k | k ∈ Set.range ((↑) : ℕ → ℝ) ∧ k ≤ b n ∧ 0 < f (k / b n)}, fun a => ?_⟩
  have h3 : 0 < fn f ((mk a : Hyper U) / mk b) ↔ ∀ᶠ n in (U : Filter ℕ), 0 < f (a n / b n) :=
    mk_lt (U := U) (a := fun _ => 0) (b := fun n => f (a n / b n))
  exact (and_congr mem_star (and_congr mk_le h3)).trans
    ((and_congr Iff.rfl eventually_and.symm).trans eventually_and.symm)

/-- Step 1: there is a smallest `k`, and `k ≥ 1`. -/
theorem first {f : ℝ → ℝ} (h0 : f 0 < 0) (h1 : 0 < f 1) {N : Hyper U} (hN : N ∈ starNat)
    (hi : ¬ IsFin N) : ∃ k, IsLeast (positive f N) k ∧ 1 ≤ k := by
  have pos : 0 < N := lt_of_infinite hN hi 0
  have mem : N ∈ positive f N := ⟨hN, le_rfl, by
    rw [div_self pos.ne']; exact (real_lt (U := U)).mpr h1⟩
  obtain ⟨k, hk⟩ := Internal.least (internal_positive f N) (fun _ h => h.1) ⟨N, mem⟩
  refine ⟨k, hk, ?_⟩
  -- the set does not contain `0`
  have ne : k ≠ 0 := by
    rintro rfl
    have : 0 < fn f ((0 : Hyper U) / N) := hk.1.2.2
    rw [zero_div] at this
    exact ((real_lt (U := U)).mp this).not_gt h0
  obtain ⟨l, rfl⟩ := exists_nat_rep hk.1.1
  have hl : ∀ᶠ n in (U : Filter ℕ), ¬ ((l n : ℝ) = 0) :=
    Ultrafilter.eventually_not.mpr fun h => ne (mk_eq.mpr h)
  exact mk_le (a := fun _ => 1) |>.mpr (hl.mono fun n hn =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr fun h => hn (by rw [h]; simp)))

/-- Step 2: `c = st(k/N)` is in `[0,1]` and `f(c) = 0`. -/
theorem zero (hU : Free U) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {N : Hyper U}
    (hN : N ∈ starNat) (hi : ¬ IsFin N) {k : Hyper U} (hk : IsLeast (positive f N) k)
    (h1 : 1 ≤ k) : st (k / N) ∈ Set.Icc (0 : ℝ) 1 ∧ f (st (k / N)) = 0 := by
  have pos : 0 < N := lt_of_infinite hN hi 0
  have hk0 : 0 ≤ k - 1 := sub_nonneg.mpr h1
  have mem : ∀ x : Hyper U, 0 ≤ x → x ≤ N → x / N ∈ star (Set.Icc (0 : ℝ) 1) := fun x hx hxN => by
    have a0 : 0 ≤ x / N := div_nonneg hx pos.le
    have a1 : x / N ≤ 1 := (div_le_one pos).mpr hxN
    obtain ⟨a, ha⟩ := exists_rep (x / N)
    rw [ha] at a0 a1 ⊢
    exact mem_star.mpr ((mk_le (a := fun _ => 0)).mp a0 |>.and (mk_le (b := fun _ => 1).mp a1))
  have m1 := mem k (hk0.trans (sub_le_self _ zero_le_one)) hk.1.2.1
  have m2 := mem (k - 1) hk0 ((sub_le_self _ zero_le_one).trans hk.1.2.1)
  -- the number `c` is in `[0,1]`
  obtain ⟨hfin, hc⟩ := (Calculus.compactness hU _).mp isCompact_Icc _ m1
  have n1 : Near (k / N) (st (k / N)) := near_st hfin
  -- `(k-1)/N ≈ k/N`
  have n2 : Near ((k - 1) / N) (st (k / N)) := by
    refine Near.trans ?_ n1
    have e : (k - 1) / N - k / N = -(1 / N) := by ring
    rw [Near, e]
    refine Infinitesimal.neg fun r hr => ?_
    rw [abs_of_pos (one_div_pos.mpr pos), one_div_le pos (real_lt.mpr hr)]
    exact (lt_of_infinite hN hi (1 / r)).le
  have cont := (Calculus.continuity hU f _ _).mp (hf _ hc)
  have v1 := cont _ m1 n1
  have v2 := cont _ m2 n2
  have fin := isFin_real (U := U) (f (st (k / N)))
  -- `f(k/N) > 0` and `f((k-1)/N) ≤ 0`
  have s1 : 0 < fn f (k / N) := hk.1.2.2
  have s2 : fn f ((k - 1) / N) ≤ 0 := by
    by_contra hc
    exact (sub_one_lt k).not_ge (hk.2 ⟨Internal.pred_mem hk.1.1 (zero_lt_one.trans_le h1),
      (sub_le_self _ zero_le_one).trans hk.1.2.1, not_le.mp hc⟩)
  refine ⟨hc, le_antisymm ?_ ?_⟩
  · rw [← st_eq v2, ← st_real (U := U) 0]
    exact st_mono (v2.isFin fin) (isFin_real 0) s2
  · rw [← st_eq v1, ← st_real (U := U) 0]
    exact st_mono (isFin_real 0) (v1.isFin fin) s1.le

/-- `x.logic.nonstandard.intermediate.solution`. For every infinite `N ∈ *ℕ` there is a smallest `k`
with `f(k/N) > 0`, and its standard part `c` is a zero of `f` in `[0,1]`. -/
theorem intermediate (hU : Free U) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) (h0 : f 0 < 0)
    (h1 : 0 < f 1) {N : Hyper U} (hN : N ∈ starNat) (hi : ¬ IsFin N) :
    ∃ k, IsLeast (positive f N) k ∧ 1 ≤ k ∧
      st (k / N) ∈ Set.Icc (0 : ℝ) 1 ∧ f (st (k / N)) = 0 := by
  obtain ⟨k, hk, hk1⟩ := first h0 h1 hN hi
  exact ⟨k, hk, hk1, zero hU hf hN hi hk hk1⟩

/-- The statement on real numbers alone: a free ultrafilter and an infinite `N` exist. -/
theorem exists_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) (h0 : f 0 < 0)
    (h1 : 0 < f 1) : ∃ c ∈ Set.Icc (0 : ℝ) 1, f c = 0 := by
  obtain ⟨U, hU⟩ := exists_free
  obtain ⟨N, hN, hi⟩ := exists_infinite hU
  obtain ⟨k, -, -, hc, hz⟩ := intermediate hU hf h0 h1 hN hi
  exact ⟨_, hc, hz⟩

end
end Arche.Lessons.Nonstandard.Intermediate
