import Arche.Lessons.AnalyticPrimes.Dirichlet
import Arche.Lessons.Next.N5Primes.ByShares
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cyclic

namespace Arche.Lessons.Astra.ClassificationChanceAndNets1.Rare

open Filter Topology Finset
open Arche.Lessons.Next.N5Primes SharedShares
open Arche.Lessons.Astra.ClassificationOrdersToAndCounting1

/-- All finite groups of order `n` are cyclic. -/
def Calm (n : ℕ) : Prop := ∀ (G : Type) [Group G], Nat.card G = n → IsCyclic G

private def Progression (p : ℕ) : Set ℕ := {q | q.Prime ∧ (q : ℤ) ≡ 1 [ZMOD p]}

private lemma progression_unbounded {p : ℕ} (hp : p.Prime) :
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
      obtain ⟨prime, residue⟩ := hq
      have pr : p ∣ q - 1 := by
        have hd : (p : ℤ) ∣ (q : ℤ) - 1 := residue.symm.dvd
        have castD : (p : ℤ) ∣ ((q - 1 : ℕ) : ℤ) := by simpa [Nat.cast_sub prime.one_le] using hd
        exact_mod_cast castD
      rw [← Nat.totient_prime prime] at pr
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
  have finShare : HasShare (Avoids T) (share T) := by
    have lim : HasShare (Avoids T) (delta T) := (Avoiding.avoiding.1 (T : Set ℕ) ht).2.1
    rwa [delta_finset ht] at lim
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
