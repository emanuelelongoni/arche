import Arche.Lessons.Astra.ClassificationChanceAndNets1.Shared
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cyclic

namespace Arche.Lessons.Astra.ClassificationChanceAndNets1.Rare

open Filter Topology Finset
open Arche.Lessons.Next.N5Primes SharedShares
open Arche.Lessons.Astra.ClassificationOrdersToAndCounting1
open Arche.Lessons.Astra.ClassificationChanceAndNets1.Shared

/-- All finite groups of order `n` are cyclic. -/
def Calm (n : ℕ) : Prop := ∀ (G : Type) [Group G], Nat.card G = n → IsCyclic G

private lemma avoids_progression {p : ℕ} (hp : p.Prime) :
    HasShare (Avoids (Progression p)) 0 := by
  have primes : ∀ q ∈ Progression p, q.Prime := fun _ h ↦ h.1
  have result := Avoiding.avoiding.1 (Progression p) primes
  have delta0 : delta (Progression p) = 0 := (delta_nonneg primes).antisymm'
    (le_of_not_gt (fun h ↦ progression_unbounded hp (result.2.2.mp h)))
  have lim : HasShare (Avoids (Progression p)) (delta (Progression p)) := result.2.1
  rwa [delta0] at lim

private lemma not_totient {p : ℕ} (hp : p.Prime) :
    HasShare (fun n ↦ ¬ p ∣ n.totient) 0 := by
  refine squeeze_zero' ?_ ?_ (avoids_progression hp)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ hx.le
    have incl (n : ℕ) (_ : 1 ≤ n) (h : ¬ p ∣ n.totient) : Avoids (Progression p) n := by
      intro q hq dvd
      apply h
      have pr := progression_dvd hq
      rw [← Nat.totient_prime hq.1] at pr
      exact pr.trans (Nat.totient_dvd_of_dvd dvd)
    exact_mod_cast number_mono incl x

private lemma bad {p : ℕ} (hp : p.Prime) :
    HasShare (fun n ↦ Calm n ∧ p ∣ n) 0 := by
  refine squeeze_zero' ?_ ?_ (not_totient hp)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ hx.le
    have incl (n : ℕ) (hn : 1 ≤ n) (h : Calm n ∧ p ∣ n) (hφ : p ∣ n.totient) : False := by
      have hc := (Cyclic.minimal.{0} n hn).1.mp h.1
      have e := Nat.dvd_gcd h.2 hφ
      rw [hc.gcd_eq_one] at e
      exact hp.not_dvd_one e
    exact_mod_cast number_mono incl x

private lemma count_cover {T : Finset ℕ} (x : ℝ) :
    number Calm x ≤ number (Avoids T) x +
      ∑ p ∈ T, number (fun n ↦ Calm n ∧ p ∣ n) x := by
  classical
  let D := Icc 1 ⌊x⌋₊
  let P (p : ℕ) := D.filter (fun n ↦ Calm n ∧ p ∣ n)
  have h : D.filter Calm ⊆ (D.filter (Avoids T)) ∪ T.biUnion P := by
    intro n hn
    obtain ⟨nd, nc⟩ := mem_filter.mp hn
    by_cases avoids : Avoids T n
    · exact mem_union_left _ (mem_filter.mpr ⟨nd, avoids⟩)
    · have pick : ∃ p ∈ T, p ∣ n := by simpa [Avoids] using avoids
      obtain ⟨p, hp, hn⟩ := pick
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨nd, nc, hn⟩⟩)
  have bound : #(D.filter Calm) ≤ #(D.filter (Avoids T)) + ∑ p ∈ T, #(P p) :=
    (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  simpa only [D, P, ← number_eq] using bound

/-- grp.classification.cyclic-orders-rare.proof. Cyclic orders have share zero. -/
theorem certificate :
    Tendsto (fun x : ℝ => (number Calm x : ℝ) / x) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, ht, ht'⟩ := ByShares.reciprocals.1 (-Real.log (ε / 2))
  have small : share T < ε / 2 := by
    have high := (Avoiding.compare ht).2
    exact high.trans_lt (by
      rw [← Real.exp_log (by linarith : 0 < ε / 2)]
      exact Real.exp_lt_exp.mpr (by unfold recip; linarith))
  have finShare := finite_share ht
  have finiteBad : Tendsto (fun x : ℝ ↦ ∑ p ∈ T, (number (fun n ↦ Calm n ∧ p ∣ n) x : ℝ) / x)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T (fun p hp ↦ bad (ht p hp))
  have hbound := (finShare.add finiteBad).eventually_lt_const (show share T + 0 < ε by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound] with x hx hx'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h : (number Calm x : ℝ) ≤
      (number (Avoids T) x : ℝ) + ∑ p ∈ T, (number (fun n ↦ Calm n ∧ p ∣ n) x : ℝ) := by
    exact_mod_cast count_cover (T := T) x
  have up := div_le_div_of_nonneg_right h hx.le
  rw [add_div, sum_div] at up
  exact up.trans_lt hx'

end Arche.Lessons.Astra.ClassificationChanceAndNets1.Rare
