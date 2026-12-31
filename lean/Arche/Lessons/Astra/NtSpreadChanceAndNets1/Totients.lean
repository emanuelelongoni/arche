import Arche.Lessons.AnalyticPrimes.Dirichlet
import Arche.Lessons.Next.N5Primes.Avoiding

namespace Arche.Lessons.Astra.NtSpreadChanceAndNets1.Totients

open Filter Topology Finset
open Arche.Lessons.Next.N5Primes SharedShares

private def Progression (m : ℕ) : Set ℕ := {q | q.Prime ∧ (q : ℤ) ≡ 1 [ZMOD m]}

private lemma progression_unbounded {m : ℕ} (hm : 1 ≤ m) :
    ¬ BddAbove (sums (Progression m)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have analytic := Arche.Lessons.AnalyticPrimes.Dirichlet.dirichlet m 1 (isCoprime_one_left)
  obtain ⟨C, hC⟩ := analytic.2.1
  rintro ⟨B, hB⟩
  have bound (s : ℝ) (hs : 1 < s) :
      (∑' q : Nat.Primes, if (q : ℤ) ≡ 1 [ZMOD m] then (q : ℝ)^(-s) else 0) ≤ B := by
    apply (analytic.1 s hs).tsum_le_of_sum_le
    intro T
    let embed : Nat.Primes ↪ ℕ := ⟨fun q ↦ (q : ℕ), Subtype.val_injective⟩
    let U := (T.filter fun q : Nat.Primes => (q : ℤ) ≡ 1 [ZMOD m]).map embed
    have hu : (U : Set ℕ) ⊆ Progression m := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := mem_map.mp hq
      exact ⟨r.prop, (mem_filter.mp hr).2⟩
    have mass : recip U ≤ B := hB ⟨U, hu, rfl⟩
    simp only [recip, U, sum_map, sum_filter, embed] at mass
    refine le_trans (sum_le_sum fun q _ ↦ ?_) mass
    by_cases hq : (q : ℤ) ≡ 1 [ZMOD m]
    · simp only [hq, ite_true]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast q.prop.one_le) (by linarith)
    · simp [hq]
  have t0 : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num) le_rfl)
  have B0 : 0 ≤ B := hB ⟨∅, by simp, by simp [recip]⟩
  let L : ℝ := m.totient * (B + C + 1)
  have s1 : 1 < 1 + Real.exp (-L) := by linarith [Real.exp_pos (-L)]
  have s2 : 1 + Real.exp (-L) ≤ 2 := by
    have L0 : 0 ≤ L := by unfold L; positivity
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr L0)]
  have low := (abs_le.mp (hC (1 + Real.exp (-L)) s1 s2)).1
  rw [add_sub_cancel_left, one_div (Real.exp _), ← Real.exp_neg, neg_neg, Real.log_exp] at low
  have simplify : 1 / (m.totient : ℝ) * L = B + C + 1 := by
    unfold L
    field_simp
  rw [simplify] at low
  linarith [bound _ s1]

private lemma avoids_progression {m : ℕ} (hm : 1 ≤ m) :
    HasShare (Avoids (Progression m)) 0 := by
  have primes : ∀ q ∈ Progression m, q.Prime := fun _ h ↦ h.1
  have result := Avoiding.avoiding.1 (Progression m) primes
  have delta0 : delta (Progression m) = 0 := (delta_nonneg primes).antisymm'
    (le_of_not_gt (fun h ↦ progression_unbounded hm (result.2.2.mp h)))
  have lim : HasShare (Avoids (Progression m)) (delta (Progression m)) := result.2.1
  rwa [delta0] at lim

private lemma not_totient {m : ℕ} (hm : 1 ≤ m) :
    HasShare (fun n ↦ ¬ m ∣ n.totient) 0 := by
  refine squeeze_zero' ?_ ?_ (avoids_progression hm)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ hx.le
    have incl (n : ℕ) (_ : 1 ≤ n) (h : ¬ m ∣ n.totient) : Avoids (Progression m) n := by
      intro q hq dvd
      apply h
      obtain ⟨prime, residue⟩ := hq
      have pr : m ∣ q - 1 := by
        have hd : (m : ℤ) ∣ (q : ℤ) - 1 := residue.symm.dvd
        have castD : (m : ℤ) ∣ ((q - 1 : ℕ) : ℤ) := by simpa [Nat.cast_sub prime.one_le] using hd
        exact_mod_cast castD
      rw [← Nat.totient_prime prime] at pr
      exact pr.trans (Nat.totient_dvd_of_dvd dvd)
    exact_mod_cast number_mono incl x

private lemma two (n : ℕ) (hn : 1 ≤ n) : ¬ 2 ∣ n.totient ↔ n = 1 ∨ n = 2 := by
  constructor
  · intro h
    by_cases small : n ≤ 2
    · omega
    · exact (h (even_iff_two_dvd.mp (Nat.totient_even (by omega)))).elim
  · rintro (rfl | rfl) <;> decide

set_option maxRecDepth 8192 in
/-- nt.spread.totients.proof. The exceptional totients have share zero for every positive modulus.
The two numerical illustrations are included. -/
theorem certificate :
    (∀ m : ℕ, 1 ≤ m →
      Tendsto (fun x : ℝ => (number (fun n ↦ ¬ m ∣ n.totient) x : ℝ) / x) atTop (𝓝 0)) ∧
    (∀ n : ℕ, 1 ≤ n → (¬ 2 ∣ n.totient ↔ n = 1 ∨ n = 2)) ∧
    number (fun n ↦ ¬ 3 ∣ n.totient) 100 = 53 := by
  refine ⟨fun _ hm ↦ not_totient hm, two, ?_⟩
  rw [number_eq, Nat.floor_ofNat]
  decide

end Arche.Lessons.Astra.NtSpreadChanceAndNets1.Totients
