import Arche.Lessons.AnalyticPrimes.Dirichlet
import Arche.Lessons.Next.N5Primes.ByShares

/-! Prime sums and finite avoidance shared by the two density arguments. -/

noncomputable section
namespace Arche.Lessons.Astra.ClassificationChanceAndNets1.Shared
open Finset
open Filter Topology
open Arche.Lessons.Next.N5Primes SharedShares

/-- Primes congruent to one modulo p. -/
def Progression (p : ℕ) : Set ℕ := {q | q.Prime ∧ (q : ℤ) ≡ 1 [ZMOD p]}

/-- A bound for finite sums of reciprocals would bound the Dirichlet series
throughout 1 < s ≤ 2. -/
lemma progression_unbounded {p : ℕ} (hp : p.Prime) :
    ¬ BddAbove (sums (Progression p)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have analytic := Arche.Lessons.AnalyticPrimes.Dirichlet.dirichlet p 1 (isCoprime_one_left)
  obtain ⟨C, hC⟩ := analytic.2.1
  rintro ⟨B, hB⟩
  have bound (s : ℝ) (hs : 1 < s) :
      (∑' q : Nat.Primes, if (q : ℤ) ≡ 1 [ZMOD p] then (q : ℝ)^(-s) else 0) ≤ B := by
    apply (analytic.1 s hs).tsum_le_of_sum_le
    intro T
    let embed : Nat.Primes ↪ ℕ := ⟨fun q ↦ (q : ℕ), Subtype.val_injective⟩
    let U := (T.filter fun q : Nat.Primes => (q : ℤ) ≡ 1 [ZMOD p]).map embed
    have hu : (U : Set ℕ) ⊆ Progression p := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := mem_map.mp hq
      exact ⟨r.prop, (mem_filter.mp hr).2⟩
    have mass : recip U ≤ B := hB ⟨U, hu, rfl⟩
    simp only [recip, U, sum_map, sum_filter, embed] at mass
    refine le_trans (sum_le_sum fun q _ ↦ ?_) mass
    by_cases hq : (q : ℤ) ≡ 1 [ZMOD p]
    · simp only [hq, ite_true]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast q.prop.one_le) (by linarith)
    · simp [hq]
  have t0 : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num) le_rfl)
  have B0 : 0 ≤ B := hB ⟨∅, by simp, by simp [recip]⟩
  let L : ℝ := p.totient * (B + C + 1)
  have s1 : 1 < 1 + Real.exp (-L) := by linarith [Real.exp_pos (-L)]
  have s2 : 1 + Real.exp (-L) ≤ 2 := by
    have L0 : 0 ≤ L := by unfold L; positivity
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr L0)]
  have low := (abs_le.mp (hC (1 + Real.exp (-L)) s1 s2)).1
  rw [add_sub_cancel_left, one_div (Real.exp _), ← Real.exp_neg, neg_neg, Real.log_exp] at low
  have simplify : 1 / (p.totient : ℝ) * L = B + C + 1 := by
    unfold L
    field_simp
  rw [simplify] at low
  linarith [bound _ s1]

lemma progression_dvd {p q : ℕ} (h : q ∈ Progression p) : p ∣ q - 1 := by
  have hd : (p : ℤ) ∣ (q : ℤ) - 1 := h.2.symm.dvd
  have castD : (p : ℤ) ∣ ((q - 1 : ℕ) : ℤ) := by simpa [Nat.cast_sub h.1.one_le] using hd
  exact_mod_cast castD

lemma finite_share {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    HasShare (Avoids T) (share T) := by
  rw [← delta_finset hT]
  exact (Avoiding.avoiding.1 (T : Set ℕ) hT).2.1

end Arche.Lessons.Astra.ClassificationChanceAndNets1.Shared
