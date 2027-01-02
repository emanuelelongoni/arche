import Arche.Lessons.Astra.ClaimsExchange1.Corner
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Normed.Group.Tannery

/-! Probability of coprimality. For existence, evaluate the sieve by inclusion-exclusion.
For the value, sort the pairs by their exact gcd. -/
namespace Arche.Lessons.Astra.ClaimsExchange1.Coprime
open Filter Topology Finset ArithmeticFunction
open scoped Real
noncomputable section

private def box (N : ℕ) := Ioc 0 N ×ˢ Ioc 0 N
private def good (N : ℕ) := (box N).filter fun p => Nat.Coprime p.1 p.2

/-- Count ordered coprime pairs, dividing by the number of equally likely outcomes. -/
def chance (N : ℕ) : ℝ := ((good N).card : ℝ) / (N : ℝ) ^ 2

private theorem box_card (N : ℕ) : (box N).card = N ^ 2 := by
  simp [box, sq]

private theorem gcd_mem {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ box N) :
    p.1.gcd p.2 ∈ Ioc 0 N := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hx,hx'⟩ := mem_Ioc.mp hx
  exact mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left _ hx,
    (Nat.gcd_le_left _ hx).trans hx'⟩

private theorem indicator {N g : ℕ} (hg : g ∈ Ioc 0 N) :
    (if g = 1 then (1 : ℝ) else 0) =
    ∑ d ∈ Ioc 0 N, if d ∣ g then (moebius d : ℝ) else 0 := by
  obtain ⟨hg,hg'⟩ := mem_Ioc.mp hg
  have eq : (Ioc 0 N).filter (· ∣ g) = g.divisors := by
    ext d
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hg.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hg,
      (Nat.le_of_dvd hg h.1).trans hg'⟩,h.1⟩⟩
  rw [← sum_filter, eq, ← ArithmeticFunction.one_apply, ← coe_moebius_mul_coe_zeta,
    coe_mul_zeta_apply]
  simp

private theorem common (N d : ℕ) :
    ((box N).filter fun p => d ∣ p.1.gcd p.2).card = (N / d)^2 := by
  let S := (Ioc 0 N).filter (d ∣ ·)
  have eq : (box N).filter (fun p => d ∣ p.1.gcd p.2) = S ×ˢ S := by
    ext p
    simp only [box, S, mem_filter, mem_product, Nat.dvd_gcd_iff]
    tauto
  rw [eq, card_product, sq]
  simp only [S, Nat.Ioc_filter_dvd_card_eq_div]

private def ratio (N d : ℕ) : ℝ := ((N / d : ℕ) : ℝ) / N

/-- Test the gcd against a fixed modulus. Taking the modulus zero tests all primes. -/
private def tested (M N : ℕ) : ℝ :=
  (((box N).filter fun p => Nat.Coprime (p.1.gcd p.2) M).card : ℝ) / (N : ℝ)^2

private def weight (M d : ℕ) : ℝ := if d ∣ M then (moebius d : ℝ) else 0

private theorem sieve (M N : ℕ) :
    tested M N = ∑' d : ℕ, weight M d * ratio N d ^ 2 := by
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · unfold tested
    rw [natCast_card_filter]
    have h : (∑ p ∈ box N, if Nat.Coprime (p.1.gcd p.2) M then (1 : ℝ) else 0) =
        ∑ p ∈ box N, ∑ d ∈ Ioc 0 N, if d ∣ p.1.gcd p.2 then weight M d else 0 := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := mem_Ioc.mp (gcd_mem hp)
      have hm : Nat.gcd (p.1.gcd p.2) M ∈ Ioc 0 N := mem_Ioc.mpr
        ⟨Nat.gcd_pos_of_pos_left _ h1, (Nat.gcd_le_left _ h1).trans h2⟩
      simp only [Nat.coprime_iff_gcd_eq_one, indicator hm]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : d ∣ p.1.gcd p.2 <;> simp [weight, Nat.dvd_gcd_iff, hd]
    rw [h, sum_comm, sum_div]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, common, Nat.cast_pow]
    unfold ratio
    ring
  · intro d hd
    by_cases hz : d = 0
    · simp [hz, ratio]
    have : N < d := by simp only [mem_Ioc] at hd; omega
    simp [ratio, Nat.div_eq_of_lt this]

private theorem ratio_le (N d : ℕ) : ratio N d ≤ 1 / d := by
  rcases eq_or_ne d 0 with rfl|hd
  · simp [ratio]
  rcases eq_or_ne N 0 with rfl|hN
  · simp [ratio]
  rw [ratio, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.div_mul_le_self N d

private theorem ratio_limit (d : ℕ) :
    Tendsto (fun N => ratio N d) atTop (𝓝 (1 / d : ℝ)) := by
  rcases eq_or_ne d 0 with rfl|hd
  · simp [ratio]
  have h := ((tendsto_mod_div_atTop_nhds_zero_nat (Nat.pos_of_ne_zero hd)).const_sub 1).div_const (d : ℝ)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : (↑(n % d) : ℝ) + d * ↑(n / d) = n := by exact_mod_cast Nat.mod_add_div n d
  unfold ratio
  field_simp
  linarith

private theorem cap {x : ℝ} (hx : |x| ≤ 1) (N d : ℕ) :
    ‖x * ratio N d ^ 2‖ ≤ (1 : ℝ) / d ^ 2 := by
  have hp : 0 ≤ ratio N d := by unfold ratio; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ratio N d))]
  calc
    _ ≤ 1 * ratio N d ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ ≤ 1 * (1 / (d : ℝ)) ^ 2 := by gcongr; exact ratio_le N d
    _ = _ := by rw [one_mul, one_div_pow]

/-- P! has exactly the prime factors up to P. -/
private def cutoff (P N : ℕ) := tested P.factorial N

private theorem cutoff_criterion (P x y : ℕ) :
    ¬ Nat.Coprime (x.gcd y) P.factorial ↔
      ∃ p, Nat.Prime p ∧ (p ∣ x ∧ p ∣ y) ∧ p ≤ P := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  exact exists_congr fun p => and_congr_right fun hp => by
    rw [Nat.dvd_gcd_iff, hp.dvd_factorial]

private theorem rows (P : ℕ) : ∃ L, Tendsto (cutoff P) atTop (𝓝 L) := by
  let S := P.factorial.divisors
  have h (N : ℕ) :
      cutoff P N = ∑ d ∈ S, weight P.factorial d * ratio N d ^ 2 := by
    rw [cutoff, sieve, tsum_eq_sum (s := S)]
    intro d hd
    have : ¬ d ∣ P.factorial := fun hdv =>
      hd (Nat.mem_divisors.mpr ⟨hdv, (Nat.factorial_pos P).ne'⟩)
    simp [weight, this]
  rw [funext h]
  exact ⟨∑ d ∈ S, weight P.factorial d * (1 / d : ℝ)^2,
    tendsto_finsetSum _ fun d _ => ((ratio_limit d).pow 2).const_mul _⟩

private theorem tested_zero (N : ℕ) : tested 0 N = chance N := by
  simp [tested, chance, good, Nat.coprime_iff_gcd_eq_one]

private theorem difference_bound (P N d : ℕ) :
    ‖weight 0 d * ratio N d ^ 2 - weight P.factorial d * ratio N d ^ 2‖ ≤
      (1 : ℝ) / d ^ 2 := by
  rw [← sub_mul]
  apply cap
  unfold weight
  by_cases h : d ∣ P.factorial
  · simp [h]
  · simp only [dvd_zero, ite_true, ite_eq_right h, sub_zero]
    exact_mod_cast abs_moebius_le_one (n := d)

/-- A single tail of the reciprocal squares bounds all columns. -/
private theorem uniform_tail (P N : ℕ) :
    dist (chance N) (cutoff P N) ≤ ∑' i : ℕ, (1 : ℝ) / ((↑(i + (P+1)) : ℝ)^2) := by
  let f (M d : ℕ) := weight M d * ratio N d ^ 2
  have hs (M : ℕ) : Summable (f M) := by
    refine Summable.of_norm_bounded hasSum_zeta_two.summable fun d => cap ?_ N d
    unfold weight
    split
    · exact_mod_cast abs_moebius_le_one (n := d)
    · simp
  let g (d : ℕ) := f 0 d - f P.factorial d
  have hg : Summable g := (hs 0).sub (hs P.factorial)
  have eq : ∑ d ∈ range (P+1), g d = 0 := by
    refine sum_eq_zero fun d hd => ?_
    rcases eq_or_ne d 0 with rfl|hd'
    · simp [g, f, ratio]
    have dvd := Nat.dvd_factorial (Nat.pos_of_ne_zero hd') (Nat.le_of_lt_succ (mem_range.mp hd))
    simp [g, f, weight, dvd]
  rw [dist_eq_norm, ← tested_zero, cutoff, sieve, sieve, ← (hs 0).tsum_sub (hs P.factorial)]
  change ‖∑' d, g d‖ ≤ _
  rw [← hg.sum_add_tsum_nat_add (P+1), eq, zero_add]
  have ht := ((summable_nat_add_iff (P+1)).mpr hg).norm
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun d => difference_bound P N _)
    ((summable_nat_add_iff (P+1)).mpr hasSum_zeta_two.summable))

private theorem exists_limit : ∃ c, Tendsto chance atTop (𝓝 c) := by
  choose r hr using rows
  have uniform : TendstoUniformly cutoff chance atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have h := (tendsto_sum_nat_add (fun d : ℕ => (1 : ℝ) / d ^ 2)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [h.eventually (gt_mem_nhds hε)] with P hP
    exact fun N => (uniform_tail P N).trans_lt hP
  obtain ⟨L,hL⟩ := Corner.forward hr uniform
  exact ⟨L,(Corner.backward (fun n => uniform.tendsto_at n) hL).2⟩

private theorem gcd_count (N d : ℕ) (hd : 0 < d) :
    ((box N).filter fun p => Nat.gcd p.1 p.2 = d).card = (good (N / d)).card := by
  symm
  have mem (a : ℕ) : d * a ∈ Ioc 0 N ↔ a ∈ Ioc 0 (N / d) := by
    rw [mem_Ioc, mem_Ioc, Nat.le_div_iff_mul_le hd, Nat.mul_pos_iff_of_pos_left hd, mul_comm]
  apply card_bij (fun p _ => (d * p.1, d * p.2))
  · rintro ⟨x,y⟩ hp
    simp only [good, box, mem_filter, mem_product, Nat.coprime_iff_gcd_eq_one] at hp
    simp only [box, mem_filter, mem_product, mem, Nat.gcd_mul_left, hp.2, mul_one, and_true]
    exact hp.1
  · intro p _ q _ e
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst e))
      (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd e))
  · rintro ⟨x,y⟩ hp
    simp only [box, mem_filter, mem_product] at hp
    have dx : d ∣ x := hp.2 ▸ Nat.gcd_dvd_left x y
    have dy : d ∣ y := hp.2 ▸ Nat.gcd_dvd_right x y
    obtain ⟨a,rfl⟩ := dx
    obtain ⟨b,rfl⟩ := dy
    rw [Nat.gcd_mul_left, mem, mem] at hp
    refine ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr hp.1, ?_⟩, rfl⟩
    exact Nat.eq_of_mul_eq_mul_left hd (hp.2.trans (mul_one d).symm)

private theorem total {N : ℕ} (hN : 0 < N) :
    (∑' d : ℕ, chance (N / d) * ratio N d ^ 2) = 1 := by
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · have count : (box N).card = ∑ d ∈ Ioc 0 N, (good (N / d)).card := by
      rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
        (t := Ioc 0 N) (s := box N) (fun _ hp => gcd_mem hp)]
      exact sum_congr rfl fun d hd => gcd_count N d (mem_Ioc.mp hd).1
    calc
      _ = ∑ d ∈ Ioc 0 N, ((good (N / d)).card : ℝ) / (N : ℝ)^2 := by
        refine sum_congr rfl fun d hd => ?_
        have h := Nat.div_pos (mem_Ioc.mp hd).2 (mem_Ioc.mp hd).1
        unfold chance ratio
        field_simp
      _ = 1 := by
        rw [← sum_div, ← Nat.cast_sum, ← count, box_card, Nat.cast_pow, div_self (by positivity)]
  · intro d hd
    rcases eq_or_ne d 0 with rfl|hz
    · simp [ratio]
    have : N < d := by simp only [mem_Ioc] at hd; omega
    simp [ratio, Nat.div_eq_of_lt this]

private theorem chance_bound (N : ℕ) : |chance N| ≤ 1 := by
  unfold chance
  rw [abs_of_nonneg (by positivity)]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast ((card_filter_le (box N) (fun p => Nat.Coprime p.1 p.2)).trans_eq (box_card N))

/-- The proportion of ordered pairs in {1,…,N}² having gcd one tends to 6/π². -/
theorem nothing_in_common : Tendsto chance atTop (𝓝 (6 / π ^ 2)) := by
  obtain ⟨c,hc⟩ := exists_limit
  have h : Tendsto (fun N : ℕ => ∑' d : ℕ, chance (N / d) * ratio N d ^ 2) atTop
      (𝓝 (∑' d : ℕ, c * (1 / (d : ℝ)^2))) := by
    apply tendsto_tsum_of_dominated_convergence hasSum_zeta_two.summable
    · intro d
      rcases eq_or_ne d 0 with rfl|hd
      · simp [ratio]
      have hd' := Nat.pos_of_ne_zero hd
      have div : Tendsto (fun n : ℕ => n / d) atTop atTop := by
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [eventually_ge_atTop (b*d)] with n hn
        exact (Nat.le_div_iff_mul_le hd').mpr hn
      rw [← one_div_pow]
      exact (hc.comp div).mul ((ratio_limit d).pow 2)
    · exact Eventually.of_forall fun N d => cap (chance_bound _) N d
  rw [(hasSum_zeta_two.mul_left c).tsum_eq] at h
  have eq : c * (π ^ 2 / 6) = 1 :=
    tendsto_nhds_unique (h.congr' (show _ =ᶠ[atTop] (fun _ => (1 : ℝ)) from
      (eventually_gt_atTop 0).mono fun _ hn => total hn)) tendsto_const_nhds
  have : c = 6 / π ^ 2 := (eq_div_iff (by positivity)).mpr (by linarith)
  rwa [← this]

end
end Arche.Lessons.Astra.ClaimsExchange1.Coprime
