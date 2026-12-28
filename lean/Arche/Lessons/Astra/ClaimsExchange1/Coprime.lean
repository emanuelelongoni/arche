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

private theorem sieve (N : ℕ) :
    chance N = ∑' d : ℕ, (moebius d : ℝ) * ratio N d ^ 2 := by
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · unfold chance good
    rw [natCast_card_filter]
    have h : (∑ p ∈ box N, if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0) =
        ∑ p ∈ box N, ∑ d ∈ Ioc 0 N, if d ∣ p.1.gcd p.2 then (moebius d : ℝ) else 0 :=
      sum_congr rfl (fun _ hp => indicator (gcd_mem hp))
    rw [h, sum_comm, sum_div]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, common, Nat.cast_pow]
    unfold ratio
    ring
  · intro d hd
    by_cases hz : d = 0
    · simp [hz]
    have : N < d := by simp only [mem_Ioc] at hd; omega
    simp [ratio, Nat.div_eq_of_lt this]

private theorem ratio_le (N d : ℕ) : ratio N d ≤ 1 / d := by
  rcases eq_or_ne d 0 with rfl|hd
  · simp [ratio]
  rcases eq_or_ne N 0 with rfl|hN
  · simp [ratio]; positivity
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
