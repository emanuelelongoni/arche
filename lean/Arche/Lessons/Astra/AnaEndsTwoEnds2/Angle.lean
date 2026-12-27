import Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleLimits
import Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleParameter

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
open Set Filter Real Topology MeasureTheory intervalIntegral
variable {a b A : ℝ} {p q w : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} (h : Family a b A p q w θ)

variable {B : ℝ}
include h

theorem finite_zeros (l : ℝ) (hb : B ∈ Ioc 0 π) (n : ℕ) (hit : θ l b = B + n * π) :
    {x | x ∈ Ioo a b ∧ sin (θ l x) = 0}.Finite := by
  by_cases hn : n = 0
  · apply Set.Finite.subset Set.finite_empty
    intro x hx
    have hpos := positive h l ⟨hx.1.1, hx.1.2.le⟩
    have up := above h l hx.2 hx.1.1.le hx.1.2 le_rfl le_rfl
    rw [hit, hn, Nat.cast_zero, zero_mul, add_zero] at up
    exact False.elim ((sin_pos_of_pos_of_lt_pi hpos (up.trans_le hb.2)).ne' hx.2)
  · by_contra he
    exact hn ((zeros h l hb n hit).symm.trans (Set.Infinite.ncard he))

theorem onto (z : ℝ) (hz : 0 < z) : ∃ l, θ l b = z := by
  obtain ⟨r,hr⟩ := ((low h).eventually (gt_mem_nhds hz)).exists
  obtain ⟨s,hs⟩ := ((high h).eventually (eventually_gt_atTop z)).exists
  have rs : r < s := (increasing h).lt_iff_lt.mp (hr.trans hs)
  obtain ⟨l, _, e⟩ := intermediate_value_Icc rs.le (continuous h).continuousOn
    (show z ∈ Icc (θ r b) (θ s b) from ⟨hr.le,hs.le⟩)
  exact ⟨l,e⟩

theorem tones (hb : B ∈ Ioc 0 π) :
    ∃ Λ : ℕ → ℝ, StrictMono Λ ∧ Tendsto Λ atTop atTop ∧
      (∀ l, (∃ k : ℤ, θ l b = B + k * π) ↔ l ∈ Set.range Λ) ∧
      (∀ n, θ (Λ n) b = B + n * π) ∧
      ∀ n, {x | x ∈ Ioo a b ∧ sin (θ (Λ n) x) = 0}.ncard = n := by
  have family (n : ℕ) := onto h (B + n * π)
    (add_pos_of_pos_of_nonneg hb.1 (mul_nonneg (Nat.cast_nonneg _) pi_pos.le))
  choose Λ hit using family
  refine ⟨Λ, ?_, ?_, ?_, hit, fun n => zeros h _ hb n (hit n)⟩
  · intro i j ij
    apply (increasing h).lt_iff_lt.mp
    rw [hit, hit]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ij) pi_pos) _
  · have t : Tendsto (fun n : ℕ => B + n * π) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [t.eventually (eventually_ge_atTop (θ z b))] with n hn
    exact (increasing h).le_iff_le.mp (show θ z b ≤ θ (Λ n) b by rwa [hit])
  · intro l
    constructor
    · rintro ⟨k,hk⟩
      have kn : 0 ≤ k := by
        by_contra! neg
        have le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have pos := positive h l ⟨h.ab, le_rfl⟩
        nlinarith [mul_le_mul_of_nonneg_right le pi_pos.le, hb.2]
      refine ⟨k.toNat, (increasing h).injective ?_⟩
      rw [hit, hk, ← Int.cast_natCast, Int.toNat_of_nonneg kn]
    · rintro ⟨n,rfl⟩
      exact ⟨n, by simpa using hit n⟩

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
