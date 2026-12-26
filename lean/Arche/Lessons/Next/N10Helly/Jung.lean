import Arche.Lessons.Next.N10Helly.Coin
import Arche.Lessons.Next.N10Helly.SmallestBall

/-! Certificate for `geo.helly.jung.proof`. The space is any real inner product space `E` of finite
dimension `n = finrank ℝ E ≥ 1`. -/

open Finset Module Metric
namespace Arche.Lessons.Next.N10Helly.Jung
open SmallestBall (IsSmallest touching identity identity_touching few_points smallest_ball)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The factor `√(n / (2n + 2))` of the radius. -/
noncomputable def factor (n : ℕ) : ℝ := √((n : ℝ) / (2 * n + 2))

lemma factor_sq (n : ℕ) : factor n ^ 2 = (n : ℝ) / (2 * n + 2) := Real.sq_sqrt (by positivity)

/-- `√(n / (2n + 2)) < 1 / √2`. -/
lemma factor_lt (n : ℕ) : factor n < 1 / √2 := by
  rw [factor, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Step 2. The estimate for the smallest ball around a finite set. -/
lemma estimate [FiniteDimensional ℝ E] {F : Finset E} {d : ℝ} (d0 : 0 ≤ d)
    (hF : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ d) :
    ∃ c, (F : Set E) ⊆ closedBall c (d * factor (finrank ℝ E)) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, by simp⟩
  obtain ⟨⟨⟨c, R⟩, h, -⟩, crit, -⟩ := smallest_ball (F : Set E) F.finite_toSet.isCompact ne
  replace h : IsSmallest (F : Set E) c R := h
  -- the centre as an average of `k ≤ n + 1` different touching points
  obtain ⟨G, hG, card, t, t0, t1, avg⟩ := few_points ((crit c R h.1 h.2.1).1 h)
  -- the identity seen from the point `y`
  have own : ∀ y ∈ G, 2 * R ^ 2 ≤ (1 - t y) * d ^ 2 := by
    intro y hy
    have id := identity_touching G t (fun s => s) t1 avg (fun s hs => (hG hs).2) y
    rw [(hG hy).2] at id
    calc 2 * R ^ 2 = ∑ s ∈ G, t s * dist y s ^ 2 := by rw [id]; ring
      _ = ∑ s ∈ G.erase y, t s * dist y s ^ 2 := by
        rw [← add_sum_erase G _ hy, dist_self]; ring
      _ ≤ ∑ s ∈ G.erase y, t s * d ^ 2 := sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg (hF y (hG hy).1 s (hG (mem_of_mem_erase hs)).1) 2)
          (t0 s (mem_of_mem_erase hs)).le
      _ = (1 - t y) * d ^ 2 := by
        rw [← sum_mul, ← t1, ← add_sum_erase G t hy]; ring
  -- add this for all `k` points
  have total : 2 * (G.card : ℝ) * R ^ 2 ≤ (G.card - 1) * d ^ 2 := by
    have := sum_le_sum own
    rw [sum_const, nsmul_eq_mul, ← sum_mul, sum_sub_distrib, t1, sum_const, nsmul_eq_mul,
      mul_one] at this
    linarith
  have k1 : (1 : ℝ) ≤ G.card := by
    have : G.Nonempty := by rw [← ne_empty_iff_nonempty]; rintro rfl; simp at t1
    exact_mod_cast this.card_pos
  have kn : (G.card : ℝ) ≤ finrank ℝ E + 1 := by exact_mod_cast card
  set k : ℝ := (G.card : ℝ)
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  have n0 : 0 ≤ n := by positivity
  have bound1 : R ^ 2 ≤ (k - 1) / (2 * k) * d ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  -- `(k - 1) / (2k) = 1/2 - 1/(2k)` grows with `k`
  have grow : (k - 1) / (2 * k) ≤ n / (2 * n + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨c, h.2.1.trans (closedBall_subset_closedBall ?_)⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg d0 (Real.sqrt_nonneg _))
  rw [mul_pow, factor_sq, ← hn, mul_comm]
  exact bound1.trans (mul_le_mul_of_nonneg_right grow (sq_nonneg d))

/-- Step 3. For `n + 1` points with all distances equal to `d` the smallest ball has its centre at
the mean and the radius `d √(n / (2n + 2))`. -/
lemma equal_distances [FiniteDimensional ℝ E] {n : ℕ} {d : ℝ} (d0 : 0 ≤ d)
    (s : Fin (n + 1) → E)
    (hs : ∀ i j, i ≠ j → dist (s i) (s j) = d) :
    IsSmallest (Set.range s) (∑ i, (1 / (n + 1) : ℝ) • s i) (d * factor n) := by
  classical
  set c := ∑ i, (1 / (n + 1) : ℝ) • s i with hc
  have pos : (0 : ℝ) < n + 1 := by positivity
  have one : ∑ _i : Fin (n + 1), (1 / (n + 1) : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  -- the left side of the identity is the same number for each `j`
  have left : ∀ j, ∑ i, (1 / (n + 1) : ℝ) * dist (s j) (s i) ^ 2 = n / (n + 1) * d ^ 2 := by
    intro j
    rw [← add_sum_erase univ _ (mem_univ j), dist_self,
      sum_congr rfl fun i hi => by rw [hs j i (ne_of_mem_erase hi).symm], sum_const,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast [Nat.add_sub_cancel]
    ring
  set Q := ∑ i, (1 / (n + 1) : ℝ) * dist (s i) c ^ 2 with hQ
  have sq : ∀ j, dist (s j) c ^ 2 = n / (n + 1) * d ^ 2 - Q := by
    intro j
    have := identity univ (fun _ => (1 / (n + 1) : ℝ)) s one hc.symm (s j)
    rw [left j] at this
    linarith
  -- so all distances from `c` are equal, and twice the square is `n / (n + 1) * d²`
  have Qe : Q = n / (n + 1) * d ^ 2 - Q := by
    conv_lhs => rw [hQ, sum_congr rfl fun i _ => by rw [sq i]]
    rw [← sum_mul, one, one_mul]
  have R0 : 0 ≤ d * factor n := mul_nonneg d0 (Real.sqrt_nonneg _)
  have radius : ∀ j, dist (s j) c = d * factor n := by
    intro j
    refine (sq_eq_sq₀ dist_nonneg R0).1 ?_
    rw [mul_pow, factor_sq]
    have h2 : (n : ℝ) / (2 * n + 2) = n / (n + 1) / 2 := by field_simp
    rw [h2]
    linarith [sq j]
  have ne : (Set.range s).Nonempty := Set.range_nonempty s
  refine ((smallest_ball _ (Set.finite_range s).isCompact ne).2.1 c _ R0 ?_).2 ?_
  · rintro _ ⟨j, rfl⟩; exact (radius j).le
  · exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) one
      fun j _ => subset_convexHull ℝ _ ⟨⟨j, rfl⟩, radius j⟩

/-- **geo.helly.jung.proof** (Jung). Let `n ≥ 1`. A non-empty set `S`, not assumed closed or finite,
whose points have distances of at most `d` lies in a closed ball of the radius `d √(n / (2n + 2))`,
which is less than `d / √2` for `d > 0`. If `S` consists of `n + 1` points with all distances equal
to `d`, then every closed ball that contains `S` has at least this radius. -/
theorem jung [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n) (h1 : 1 ≤ n) (d : ℝ) :
    (∀ S : Set E, S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d) →
      ∃ c, S ⊆ closedBall c (d * √((n : ℝ) / (2 * n + 2)))) ∧
    (0 < d → d * √((n : ℝ) / (2 * n + 2)) < d / √2) ∧
    ∀ s : Fin (n + 1) → E, (∀ i j, i ≠ j → dist (s i) (s j) = d) →
      ∀ c R, 0 ≤ R → Set.range s ⊆ closedBall c R → d * √((n : ℝ) / (2 * n + 2)) ≤ R := by
  subst hn
  refine ⟨fun S hS h => ?_, fun d0 => ?_, fun s hs c R hR hB => ?_⟩
  · have d0 : 0 ≤ d := by
      obtain ⟨x, hx⟩ := hS; exact dist_nonneg.trans (h x hx x hx)
    -- Step 1: at most `n + 1` points are enough
    exact (Coin.coin S).2 _ (mul_nonneg d0 (Real.sqrt_nonneg _)) fun F hF _ =>
      estimate d0 fun x hx y hy => h x (hF hx) y (hF hy)
  · have := mul_lt_mul_of_pos_left (factor_lt (finrank ℝ E)) d0
    rwa [mul_one_div] at this
  · have d0 : 0 ≤ d := by
      rw [← hs 0 (Fin.last _) (by rw [Ne, Fin.ext_iff]; simp; omega)]; exact dist_nonneg
    exact (equal_distances d0 s hs).2.2 c R hR hB

end Arche.Lessons.Next.N10Helly.Jung
