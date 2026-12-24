import Mathlib
import Arche.Lessons.FiniteChance.Deviations
import Arche.Lessons.Entropy.Product

noncomputable section
namespace Arche.Lessons.Entropy.Typical
open FiniteChance.Space FiniteChance.Entropy FiniteChance.Deviations Product Finset Real Filter
open scoped Classical Topology
variable {S : Type} [Fintype S] (p : Law S)

/-- The entropy, in bits, of one variable with the distribution `p`. -/
def h : ℝ := H p id

/-- The set `T_n` of the typical sequences. -/
def T (ε : ℝ) (n : ℕ) : Finset (Fin n → S) := univ.filter fun x =>
  (2:ℝ) ^ (-(n * (h p + ε))) ≤ (prod p n).w x ∧ (prod p n).w x ≤ (2:ℝ) ^ (-(n * (h p - ε)))

/-- The mean of `log₂ (1 / p(X₁))` is the entropy. -/
lemma meanInfo : E p (fun a => info (p.w a)) = h p := by
  have m (x) : mass p id x = p.w x := by simp [mass]
  simp only [h, H, m, id]

lemma power {t : ℝ} (ht : 0 < t) : t = (2:ℝ) ^ (-info t) := by
  rw [rpow_def_of_pos two_pos, info]
  field_simp [two.ne']
  simp [exp_log ht]

lemma infoProd (hp : ∀ a, 0 < p.w a) {n : ℕ} (x : Fin n → S) :
    info ((prod p n).w x) = ∑ i, info (p.w (x i)) := by
  simp only [info, prod, log_prod fun i _ => (hp (x i)).ne', ← sum_div, sum_neg_distrib]

/-- A sequence outside `T_n` has a sum of logarithms far from `nH`. -/
lemma outside (hp : ∀ a, 0 < p.w a) {ε : ℝ} {n : ℕ} (hn : 0 < n) (x : Fin n → S)
    (hx : x ∉ T p ε n) : ε ≤ |(∑ i, info (p.w (x i))) / n - h p| := by
  by_contra! c
  have r : (0:ℝ) < n := by exact_mod_cast hn
  rw [← infoProd p hp, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ r,
    div_lt_iff₀ r] at c
  apply hx
  have q : 0 < (prod p n).w x := by
    change 0 < ∏ i, p.w (x i)
    exact Finset.prod_pos fun i _ => hp (x i)
  have e := power q
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩ <;> rw [e] <;>
    refine rpow_le_rpow_of_exponent_le one_le_two ?_ <;> linarith [c.1, c.2]

/-- Chebyshev's inequality for the logarithms. -/
lemma tail (hp : ∀ a, 0 < p.w a) {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 0 < n) :
    P (prod p n) (fun x => x ∉ T p ε n) ≤
      variance p (fun a => info (p.w a)) / (n * ε^2) := by
  let v := variance p (fun a => info (p.w a))
  have v0 : 0 ≤ v := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (p.pos i)
  have w := weakLaw (prod p n) hn (fun i x => info (p.w (x i)))
    (places p fun a => info (p.w a)) (μ := h p) (σ := √v) (ε := ε)
    (fun i => (place p i _).trans (meanInfo p))
    (fun i => by
      rw [sq_sqrt v0, variance, place p i (fun a => info (p.w a))]
      exact (place p i (fun a => (info (p.w a) - E p fun a => info (p.w a))^2)).le) he
  rw [sq_sqrt v0] at w
  exact (eventMono _ fun x hx => outside p hp hn x hx).trans w

lemma tailLimit (hp : ∀ a, 0 < p.w a) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P (prod p n) (fun x => x ∉ T p ε n)) atTop (𝓝 0) := by
  have l : Tendsto (fun n : ℕ => variance p (fun a => info (p.w a)) / (n * ε^2)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos he 2)).const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun n => ?_)
    ((eventually_gt_atTop 0).mono fun n hn => tail p hp he hn) l
  exact probNonneg _ _

lemma probSum {n : ℕ} (A : Finset (Fin n → S)) :
    P (prod p n) (· ∈ A) = ∑ x ∈ A, (prod p n).w x := by
  simp [P, E, sum_ite_mem]

/-- prob.entropy.typical.proof, step 1. -/
theorem likely (hp : ∀ a, 0 < p.w a) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P (prod p n) (· ∈ T p ε n)) atTop (𝓝 1) ∧
    ∀ n : ℕ, (#(T p ε n) : ℝ) ≤ (2:ℝ) ^ (n * (h p + ε)) := by
  constructor
  · have e (n) : P (prod p n) (· ∈ T p ε n) = 1 - P (prod p n) (fun x => x ∉ T p ε n) := by
      rw [eq_sub_iff_add_eq, P, P, E, E, ← sum_add_distrib]
      refine Eq.trans ?_ (prod p n).total
      refine sum_congr rfl fun x _ => ?_
      by_cases m : x ∈ T p ε n <;> simp [m]
    simpa [e] using (tailLimit p hp he).const_sub 1
  · intro n
    have a : (#(T p ε n) : ℝ) * (2:ℝ) ^ (-(n * (h p + ε))) ≤ 1 := by
      rw [← nsmul_eq_mul, ← sum_const, ← (prod p n).total]
      exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.1).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (prod p n).pos x)
    rwa [rpow_neg two_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)] at a

/-- prob.entropy.typical.proof, step 2. -/
theorem unlikely (hp : ∀ a, 0 < p.w a) {ε : ℝ} (he : 0 < ε)
    (A : ∀ n, Finset (Fin n → S)) (hA : ∀ n, (#(A n) : ℝ) ≤ (2:ℝ) ^ (n * (h p - 2 * ε))) :
    Tendsto (fun n => P (prod p n) (· ∈ A n)) atTop (𝓝 0) := by
  have inner (n : ℕ) : P (prod p n) (· ∈ A n ∩ T p ε n) ≤ ((2:ℝ) ^ (-ε)) ^ n := by
    rw [probSum]
    calc ∑ x ∈ A n ∩ T p ε n, (prod p n).w x
        ≤ ∑ x ∈ A n ∩ T p ε n, (2:ℝ) ^ (-(n * (h p - ε))) :=
          sum_le_sum fun x hx => (mem_filter.mp (mem_inter.mp hx).2).2.2
      _ ≤ (#(A n) : ℝ) * (2:ℝ) ^ (-(n * (h p - ε))) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact inter_subset_left
      _ ≤ (2:ℝ) ^ (n * (h p - 2 * ε)) * (2:ℝ) ^ (-(n * (h p - ε))) := by gcongr; exact hA n
      _ = ((2:ℝ) ^ (-ε)) ^ n := by
          rw [← rpow_add two_pos, ← rpow_natCast, ← rpow_mul two_pos.le]
          congr 1
          ring
  have split (n : ℕ) : P (prod p n) (· ∈ A n) ≤
      ((2:ℝ) ^ (-ε)) ^ n + P (prod p n) (fun x => x ∉ T p ε n) := by
    refine le_trans ?_ (add_le_add_left (inner n) _)
    rw [P, P, P, E, E, E, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := (prod p n).pos x
    by_cases a : x ∈ A n <;> by_cases b : x ∈ T p ε n <;> simp [a, b, this]
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ) ^ (-ε)) (by positivity)
    (rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr he))).add (tailLimit p hp he)
  rw [add_zero] at g
  exact squeeze_zero (fun n => probNonneg _ _) split g

/-- prob.entropy.typical.proof: parts (a) and (b). -/
theorem certify (hp : ∀ a, 0 < p.w a) {ε : ℝ} (he : 0 < ε) :
    (Tendsto (fun n => P (prod p n) (· ∈ T p ε n)) atTop (𝓝 1) ∧
      ∀ n : ℕ, (#(T p ε n) : ℝ) ≤ (2:ℝ) ^ (n * (h p + ε))) ∧
    ∀ A : ∀ n, Finset (Fin n → S), (∀ n, (#(A n) : ℝ) ≤ (2:ℝ) ^ (n * (h p - 2 * ε))) →
      Tendsto (fun n => P (prod p n) (· ∈ A n)) atTop (𝓝 0) :=
  ⟨likely p hp he, unlikely p hp he⟩

end Arche.Lessons.Entropy.Typical
