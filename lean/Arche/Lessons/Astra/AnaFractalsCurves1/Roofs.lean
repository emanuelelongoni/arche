import Arche.Lessons.Astra.AnaFractalsCurves1.Shared
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Upper

namespace Arche.Lessons.Astra.AnaFractalsCurves1.Roofs
noncomputable section
open Set Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared (f periodic bounds converges ht cont twice half up down s_add zero)
open Arche.Lessons.Derivatives.Nowhere (s)
open Arche.Lessons.Astra.AnaFractalsCurves1.Shared
open Finset
open Arche.Lessons.Derivatives.Nowhere (grid chords)
open Arche.Developments.CoinsAndDebts.Claim8 (s_line sign)

variable {r c β : ℝ} (hr : 0 < r) (h1 : r < 1)

def first (r : ℝ) (n : ℕ) (x : ℝ) := ∑ k ∈ range n, r^k * s (2^k*x)

/-- Each coarser zigzag stays in a single half of a tent on this cell. -/
lemma straight {k n : ℕ} (h : k < n) (j : ℤ) {x : ℝ} (hx : x ∈ tile n j) :
    s (2^k*x) - s (2^k*node n j) =
    sign ⌊2*(2^k*node n j)⌋ * (2^k*x - 2^k*node n j) := by
  let i := ⌊2*(2^k*node n j)⌋
  have l : (i:ℝ) ≤ 2*(2^k*node n j) := Int.floor_le _
  have u : 2*(2^k*node n j) < (i:ℝ)+1 := Int.lt_floor_add_one _
  have hy : x ∈ Icc (Arche.Lessons.Derivatives.Nowhere.a (node n j) n)
      (Arche.Lessons.Derivatives.Nowhere.b (node n j) n) := by
    rw [Arche.Lessons.Derivatives.Nowhere.a, Arche.Lessons.Derivatives.Nowhere.b, floor_node]
    simpa [tile, node] using hx
  refine s_line l u.le ((grid h hy i).1 l) ?_
  have e := (grid h hy (i+1)).2
  push_cast at e
  exact e u

lemma affine (r : ℝ) (n : ℕ) (j : ℤ) :
    ∃ B, ∀ x ∈ tile n j, first r n x - first r n (node n j) = B*(x-node n j) := by
  refine ⟨∑ k ∈ range n, r^k * sign ⌊2*(2^k*node n j)⌋ * 2^k, fun x hx => ?_⟩
  rw [first, first, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sub, straight (mem_range.mp hk) j hx]
  ring

lemma whole (r : ℝ) (j : ℤ) : f r j = 0 := by simpa using periodic r 0 j

include hr h1

lemma tail (n : ℕ) (x : ℝ) : f r x = first r n x + r^n * f r (2^n*x) := by
  rw [f, ← (converges hr h1 x).sum_add_tsum_nat_add n, first, f, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  simp only [pow_add]
  ring_nf

lemma endpoint (n : ℕ) (j : ℤ) : f r (node n j) = first r n (node n j) := by
  rw [tail hr h1 n, scaled, whole, mul_zero, add_zero]

lemma chord (n : ℕ) (j : ℤ) (x : ℝ) (hx : x ∈ tile n j) :
    f r x = f r (node n j) + D r n j * (x-node n j) + r^n * f r (2^n*x) := by
  obtain ⟨B,h⟩ := affine r n j
  have e : D r n j = B := by
    rw [quotient, endpoint hr h1, endpoint hr h1, div_eq_iff (sub_ne_zero.mpr (ordered n j).ne')]
    exact h _ (right_mem_Icc.mpr (ordered n j).le)
  rw [e, endpoint hr h1, tail hr h1 n x, ← h x hx]
  ring

lemma middle (n : ℕ) (j : ℤ) :
    f r (mid n j) - (f r (node n j)+f r (node n (j+1)))/2 = r^n/2 := by
  have e : 2^n * mid n j = 1/2+(j:ℝ) := by
    rw [mid, ← mul_div_assoc, mul_add, scaled, scaled]
    push_cast
    ring
  have t : mid n j - node n j = span n / 2 := by
    rw [mid, ← step n j]
    ring
  rw [chord hr h1 _ _ _ (mid_in n j), e, periodic, half hr h1, t, span, D]
  field_simp
  ring

lemma halves (n : ℕ) (j : ℤ) :
    D r (n+1) (2*j) = D r n j + (2*r)^n ∧
    D r (n+1) (2*j+1) = D r n j - (2*r)^n := by
  have e := middle hr h1 n j
  have h : f r (mid n j) = (f r (node n j)+f r (node n (j+1)))/2 + r^n/2 := by linarith
  simp only [D, show 2*j+1+1 = 2*(j+1) by ring, double, odd, h, pow_succ, mul_pow]
  constructor <;> ring

lemma holder (hβ : 0 < β) (hb : β ≤ 1) (h : 2^β*r < 1) (x y : ℝ) :
    |f r x - f r y| ≤ |x-y|^β / (1-2^β*r) := by
  rw [div_eq_inv_mul]
  exact Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Upper.holder hr.le h1 hβ hb h x y

lemma jump (x : ℝ) (n : ℕ) :
    |D r (n+1) ⌊2^(n+1)*x⌋ - D r n ⌊2^n*x⌋| = (2*r)^n := by
  let j := ⌊2^n*x⌋
  let i := ⌊2^(n+1)*x⌋
  have a : 2*j ≤ i := Int.le_floor.mpr (by
    push_cast
    rw [pow_succ']
    linarith [show (j:ℝ) ≤ 2^n*x from Int.floor_le _])
  have b : i < 2*j+2 := Int.floor_lt.mpr (by
    push_cast
    rw [pow_succ']
    linarith [show 2^n*x < (j:ℝ)+1 from Int.lt_floor_add_one _])
  change |D r (n+1) i - D r n j| = _
  rcases show i = 2*j ∨ i = 2*j+1 by omega with h|h
  · rw [h, (halves hr h1 n j).1, add_sub_cancel_left, abs_of_pos (by positivity)]
  · rw [h, (halves hr h1 n j).2, sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_of_pos (by positivity)]

lemma nowhere (h : 1/2 ≤ r) (x : ℝ) : ¬ DifferentiableAt ℝ (f r) x := by
  intro hd
  let u := fun n : ℕ => node n ⌊2^n*x⌋
  let v := fun n : ℕ => node n (⌊2^n*x⌋+1)
  have hc : Tendsto (fun n : ℕ => D r n ⌊2^n*x⌋) atTop (𝓝 (deriv (f r) x)) := by
    simp_rw [quotient]
    refine chords hd u v (Arche.Lessons.Derivatives.Nowhere.left x)
      (fun n => ?_) (fun n => ordered _ _) ?_
    · simpa [v, node, Arche.Lessons.Derivatives.Nowhere.b] using
        (Arche.Lessons.Derivatives.Nowhere.right x n).le
    · simpa only [u, v, step] using shrink
  have hl := ((hc.comp (tendsto_add_atTop_nat 1)).sub hc).abs
  simp only [Function.comp_def, jump hr h1, sub_self, abs_zero] at hl
  have ge : (1:ℝ) ≤ 0 := ge_of_tendsto hl
    (Eventually.of_forall fun n => one_le_pow₀ (by linarith : 1 ≤ 2*r))
  norm_num at ge

lemma scaled_nowhere (hc : c ≠ 0) (h : 1/2 ≤ r) (x : ℝ) :
    ¬ DifferentiableAt ℝ (g r c) x := by
  intro d
  apply nowhere hr h1 h x
  have e : (fun y => c⁻¹ * g r c y) = f r := by ext; simp [g, hc]
  exact e ▸ (d.const_mul c⁻¹ : DifferentiableAt ℝ (fun y => c⁻¹ * g r c y) x)

lemma scaled_middle (c : ℝ) (n : ℕ) (j : ℤ) :
    g r c (mid n j) - (g r c (node n j)+g r c (node n (j+1)))/2 = c * (r^n/2) := by
  rw [← middle hr h1]
  unfold g
  ring

lemma scaled_holder (c : ℝ) (hβ : 0 < β) (hb : β ≤ 1) (h : 2^β*r < 1) (x y : ℝ) :
    |g r c x - g r c y| ≤ |c| * (|x-y|^β / (1-2^β*r)) := by
  rw [g, g, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (holder hr h1 hβ hb h x y) (abs_nonneg _)

lemma steepness (hl : r < 1/2) (c x y : ℝ) :
    |g r c x - g r c y| ≤ (|c|/(1-2*r))*|x-y| := by
  have ht := scaled_holder hr h1 c (by norm_num : (0:ℝ) < 1) le_rfl
    (by rw [Real.rpow_one]; linarith) x y
  rw [Real.rpow_one, Real.rpow_one] at ht
  exact ht.trans_eq (by ring)

lemma scaled_cont (c : ℝ) : Continuous (g r c) :=
  continuous_const.mul (cont hr h1)

omit hr h1 in
lemma translation (r c x : ℝ) (i : ℤ) : g r c (x+i) = g r c x := by
  rw [g, g, periodic]

lemma scaled_bound (c x : ℝ) : |g r c x| ≤ |c|/(2*(1-r)) := by
  rw [g, abs_mul, abs_of_nonneg (ht hr h1 x).1]
  exact (mul_le_mul_of_nonneg_left (ht hr h1 x).2 (abs_nonneg c)).trans_eq (by ring)

lemma recurrence (c x : ℝ) : g r c x = c*s x + r*g r c (2*x) := by
  rw [g, twice hr h1 x, g]
  ring

lemma scaled_chord (c : ℝ) (n : ℕ) (j : ℤ) (x : ℝ) (hx : x ∈ tile n j) :
    g r c x = g r c (node n j) + c * D r n j * (x-node n j) + r^n*g r c (2^n*x) := by
  unfold g
  rw [chord hr h1 n j x hx]
  ring

omit hr h1 in
/-- A sharp peak even below the threshold, at the midpoint of the unit cell. -/
lemma corner : ¬ DifferentiableAt ℝ (f (1/8)) (1/2) := by
  have p : (0:ℝ) < 1/8 := by norm_num
  have h : (1:ℝ)/8 < 1 := by norm_num
  have peak (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      f (1/8) y - f (1/8) (1/2) ≤ - (2/3)*|y-1/2| := by
    have hu := steepness p h (by norm_num) 1 (2*y) 1
    rw [unscaled, Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared.one, sub_zero, abs_one,
      show 2*y-1 = 2*(y-1/2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
    rw [twice p h y, half p h]
    rcases le_total y (1/2) with t|t
    · rw [up hy.1 t, abs_of_nonpos (sub_nonpos.mpr t)]
      rw [abs_of_nonpos (sub_nonpos.mpr t)] at hu
      linarith [le_abs_self (f (1/8) (2*y))]
    · rw [down t hy.2, abs_of_nonneg (sub_nonneg.mpr t)]
      rw [abs_of_nonneg (sub_nonneg.mpr t)] at hu
      linarith [le_abs_self (f (1/8) (2*y))]
  have hm : IsLocalMax (f (1/8)) (1/2) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)]
      with y hy
    exact show f (1/8) y ≤ f (1/8) (1/2) from by linarith [peak y hy, abs_nonneg (y-1/2)]
  intro d
  have b := d.hasDerivAt.isLittleO.bound (by norm_num : (0:ℝ) < 1/3)
  have nearby : ∀ᶠ y : ℝ in 𝓝[>] (1/2:ℝ), 1/2 < y ∧ y < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with y hy hy'
    exact ⟨hy, hy'⟩
  obtain ⟨y,⟨lt,u⟩,hb⟩ := (nearby.and (b.filter_mono nhdsWithin_le_nhds)).exists
  simp only [hm.hasDerivAt_eq_zero d.hasDerivAt, smul_eq_mul, mul_zero, sub_zero,
    Real.norm_eq_abs] at hb
  linarith [(abs_le.mp hb).1, peak y ⟨by linarith, u.le⟩, abs_pos.mpr (sub_ne_zero.mpr lt.ne')]

/-- ana.fractals.roofs.proof. The linear part is given by the endpoint
value and the secant slope. The last conjunct treats the remark on corners. -/
theorem certificate :
    (∀ x, HasSum (fun n : ℕ => r^n*s (2^n*x)) (f r x)) ∧
    Continuous (f r) ∧ Function.Periodic (f r) 1 ∧
    (∀ x, f r x ∈ Icc 0 (1/(2*(1-r))) ∧ f r x = s x + r*f r (2*x)) ∧
    (∀ n j, (∀ x ∈ tile n j, f r x =
        f r (node n j) + D r n j * (x-node n j) + r^n*f r (2^n*x)) ∧
      f r (mid n j) - (f r (node n j)+f r (node n (j+1)))/2 = r^n/2 ∧
      D r (n+1) (2*j) = D r n j + (2*r)^n ∧ D r (n+1) (2*j+1) = D r n j - (2*r)^n) ∧
    (∀ β : ℝ, 0 < β → β ≤ 1 → 2^β*r < 1 → ∀ x y,
      |f r x - f r y| ≤ |x-y|^β / (1-2^β*r)) ∧
    (r < 1/2 → ∀ x y, |f r x - f r y| ≤ (1/(1-2*r))*|x-y|) ∧
    (1/2 ≤ r → ∀ x, ¬ DifferentiableAt ℝ (f r) x) ∧
    (∀ c : ℝ, c ≠ 0 → Continuous (g r c) ∧ Function.Periodic (g r c) 1 ∧
      (∀ x, |g r c x| ≤ |c|/(2*(1-r)) ∧ g r c x = c*s x + r*g r c (2*x)) ∧
      (∀ n j, (∀ x ∈ tile n j, g r c x =
          g r c (node n j) + c * D r n j * (x-node n j) + r^n*g r c (2^n*x)) ∧
        g r c (mid n j) - (g r c (node n j)+g r c (node n (j+1)))/2 = c * (r^n/2)) ∧
      (∀ β : ℝ, 0 < β → β ≤ 1 → 2^β*r < 1 → ∀ x y,
        |g r c x - g r c y| ≤ |c| * (|x-y|^β / (1-2^β*r))) ∧
      (1/2 ≤ r → ∀ x, ¬ DifferentiableAt ℝ (g r c) x)) ∧
    (∀ x ∈ Icc (0:ℝ) 1, 2*s x = 2*min x (1-x)) ∧ 2*s (1/2) = 1 ∧
    ¬ DifferentiableAt ℝ (f (1/8)) (1/2) := by
  refine ⟨fun x => (converges hr h1 x).hasSum, cont hr h1,
    fun x => by simpa using periodic r x 1, fun x => ⟨ht hr h1 x, twice hr h1 x⟩,
    fun n j => ⟨chord hr h1 n j, middle hr h1 n j, halves hr h1 n j⟩,
    fun _ => holder hr h1, fun hl x y => by simpa using steepness hr h1 hl 1 x y,
    nowhere hr h1, fun c hc => ⟨scaled_cont hr h1 c, fun x => by simpa using translation r c x 1,
      fun x => ⟨scaled_bound hr h1 c x, recurrence hr h1 c x⟩,
      fun n j => ⟨scaled_chord hr h1 c n j, scaled_middle hr h1 c n j⟩,
      fun _ => scaled_holder hr h1 c, scaled_nowhere hr h1 hc⟩, ?_, ?_, corner⟩
  · intro x hx
    rw [Arche.Lessons.Derivatives.Nowhere.tent x 0 (by simpa using hx.1) (by simpa using hx.2)]
    simp
  · rw [up (by norm_num) le_rfl]
    norm_num

end
end Arche.Lessons.Astra.AnaFractalsCurves1.Roofs
