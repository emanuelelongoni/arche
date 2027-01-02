import Arche.Lessons.Next.N4Most.Baire
import Arche.Lessons.Next.N4Most.PointwiseLimit
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
A function that is continuous exactly at the irrational numbers, ramps that converge to it, the reason
why no function is continuous exactly at the rational numbers, and limits with whole numbers as values.
The list `r₁, r₂, …` is `r 0, r 1, …` here, so the weight `2⁻ⁿ` of the prose is `(1/2)^(n+1)`.
-/

open Set Filter Topology

namespace Arche.Lessons.Next.N4Most.Breaks

open Baire

/-- The weight of the member number `n` of the list. -/
noncomputable def w (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

lemma w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

lemma hasSum_w : HasSum w 1 := by
  have h := hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  norm_num at h
  convert h using 2 with n
  simp [w, pow_succ]

/-- All weights after the first `N` have the sum `2⁻ᴺ`. -/
lemma tail_w (N : ℕ) : ∑' n, w (n + N) = (1 / 2) ^ N := by
  have e : (fun n => w (n + N)) = fun n => w n * (1 / 2) ^ N := by
    ext n; unfold w; rw [← pow_add]; congr 1; omega
  rw [e, tsum_mul_right, hasSum_w.tsum_eq, one_mul]

/-- A sum of weights with factors `c n` in `[0, 1]`. -/
lemma summable_mul {c : ℕ → ℝ} (h0 : ∀ n, 0 ≤ c n) (h1 : ∀ n, c n ≤ 1) :
    Summable fun n => w n * c n :=
  hasSum_w.summable.of_nonneg_of_le (fun n => mul_nonneg (w_pos n).le (h0 n))
    fun n => mul_le_of_le_one_right (w_pos n).le (h1 n)

/-- Two such sums whose first `N` terms agree differ by at most `2⁻ᴺ`. -/
lemma abs_sub_le {c d : ℕ → ℝ} (c0 : ∀ n, 0 ≤ c n) (c1 : ∀ n, c n ≤ 1) (d0 : ∀ n, 0 ≤ d n)
    (d1 : ∀ n, d n ≤ 1) {N : ℕ} (h : ∀ n < N, c n = d n) :
    |∑' n, w n * c n - ∑' n, w n * d n| ≤ (1 / 2) ^ N := by
  have sc := summable_mul c0 c1
  have sd := summable_mul d0 d1
  have sw : Summable fun n => w (n + N) := (summable_nat_add_iff N).2 hasSum_w.summable
  rw [← sc.sum_add_tsum_nat_add N, ← sd.sum_add_tsum_nat_add N,
    Finset.sum_congr rfl fun n hn => by rw [h n (Finset.mem_range.1 hn)], add_sub_add_left_eq_sub]
  have bound {c : ℕ → ℝ} (c0 : ∀ n, 0 ≤ c n) (c1 : ∀ n, c n ≤ 1) :
      0 ≤ ∑' n, w (n + N) * c (n + N) ∧ ∑' n, w (n + N) * c (n + N) ≤ (1 / 2) ^ N := by
    refine ⟨tsum_nonneg fun n => mul_nonneg (w_pos _).le (c0 _), ?_⟩
    rw [← tail_w N]
    exact ((summable_nat_add_iff N).2 (summable_mul c0 c1)).tsum_le_tsum
      (fun n => mul_le_of_le_one_right (w_pos _).le (c1 _)) sw
  have a := bound c0 c1
  have b := bound d0 d1
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

open Classical in
/-- The jump of height one at `s`: `1` if `s < x`, otherwise `0`. -/
noncomputable def jump (s x : ℝ) : ℝ := if s < x then 1 else 0

lemma jump_nonneg (s x : ℝ) : 0 ≤ jump s x := by unfold jump; split_ifs <;> norm_num
lemma jump_le_one (s x : ℝ) : jump s x ≤ 1 := by unfold jump; split_ifs <;> norm_num
lemma jump_mono (s : ℝ) {x y : ℝ} (h : x ≤ y) : jump s x ≤ jump s y := by
  unfold jump; split_ifs <;> linarith

open Classical in
/-- `f(x)` is the sum of all `2⁻ⁿ` with `r_n < x`. -/
noncomputable def f (r : ℕ → ℚ) (x : ℝ) : ℝ := ∑' n, if (r n : ℝ) < x then (1 / 2 : ℝ) ^ (n + 1) else 0

lemma f_eq (r : ℕ → ℚ) (x : ℝ) : f r x = ∑' n, w n * jump (r n) x := by
  unfold f jump w
  exact tsum_congr fun n => by split_ifs <;> simp

/-- Step 1: for `x > r_n` we have `f(x) ≥ f(r_n) + 2⁻ⁿ`. -/
lemma jump_at (r : ℕ → ℚ) (n : ℕ) {x : ℝ} (hx : (r n : ℝ) < x) : f r (r n) + w n ≤ f r x := by
  rw [f_eq, f_eq]
  have s (y : ℝ) := summable_mul (fun k => jump_nonneg (r k) y) fun k => jump_le_one (r k) y
  have single : HasSum (fun k => if k = n then w n else 0) (w n) := hasSum_ite_eq n (w n)
  rw [← single.tsum_eq, ← (s _).tsum_add single.summable]
  refine ((s _).add single.summable).tsum_le_tsum (fun k => ?_) (s x)
  by_cases h : k = n
  · subst h
    simp [jump, hx]
  · simp only [h, ite_false, add_zero]
    exact mul_le_mul_of_nonneg_left (jump_mono _ hx.le) (w_pos k).le

/-- Step 1: `f` is not continuous at `r_n`. -/
lemma not_continuousAt (r : ℕ → ℚ) (n : ℕ) : ¬ ContinuousAt (f r) (r n) := by
  intro h
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 h (w n) (w_pos n)
  have a := hc (x := (r n : ℝ) + δ / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
  have b := jump_at r n (x := (r n : ℝ) + δ / 2) (by linarith)
  rw [Real.dist_eq, abs_lt] at a
  linarith [a.2]

/-- Step 1: some `δ > 0` is at most the distance of `x` from each of the first `N` numbers of the list. -/
lemma exists_gap (r : ℕ → ℚ) {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ δ > 0, ∀ n < N, δ ≤ |x - r n| := by
  induction N with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    refine ⟨min δ |x - r N|, lt_min hδ (abs_pos.2 (sub_ne_zero.2 (hx.ne_rat _))), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h' | rfl
    · exact (min_le_left _ _).trans (h n h')
    · exact min_le_right _ _

/-- Step 1: `f` is continuous at the irrational numbers. -/
lemma continuousAt (r : ℕ → ℚ) {x : ℝ} (hx : Irrational x) : ContinuousAt (f r) x := by
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨δ, hδ, h⟩ := exists_gap r hx N
  refine ⟨δ, hδ, fun y hy => lt_of_le_of_lt ?_ hN⟩
  rw [Real.dist_eq, f_eq, f_eq]
  refine abs_sub_le (fun _ => jump_nonneg _ _) (fun _ => jump_le_one _ _) (fun _ => jump_nonneg _ _)
    (fun _ => jump_le_one _ _) fun n hn => ?_
  rw [Real.dist_eq, abs_lt] at hy
  have hgap := h n hn
  have : (r n : ℝ) < y ↔ (r n : ℝ) < x := by
    constructor <;> intro hlt <;> by_contra hle <;> rw [not_lt] at hle
    · rw [abs_of_nonpos (by linarith)] at hgap; linarith [hy.2]
    · rw [abs_of_nonneg (by linarith)] at hgap; linarith [hy.1]
  simp only [jump, this]

/-- The steep ramp `min(1, max(0, k(x - s)))`. -/
noncomputable def ramp (k : ℕ) (s x : ℝ) : ℝ := min 1 (max 0 (k * (x - s)))

/-- The functions `h_k` of the answer. -/
noncomputable def h (r : ℕ → ℚ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + 1) * min 1 (max 0 (k * (x - r n)))

lemma continuous_h (r : ℕ → ℚ) (k : ℕ) : Continuous (h r k) := by
  unfold h; fun_prop

/-- Step 2: at `x ≤ s` the ramp is `0`. -/
lemma ramp_left (k : ℕ) {s x : ℝ} (hx : x ≤ s) : ramp k s x = 0 := by
  have : (k : ℝ) * (x - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg (by linarith)
  rw [ramp, max_eq_left this, min_eq_right zero_le_one]

/-- Step 2: for fixed `s` and `x` the ramp has the value of the jump for all large `k`. -/
lemma ramp_eventually (s x : ℝ) : ∀ᶠ k : ℕ in atTop, ramp k s x = jump s x := by
  by_cases hx : s < x
  · obtain ⟨K, hK⟩ := exists_nat_gt (1 / (x - s))
    refine eventually_atTop.2 ⟨K, fun k hk => ?_⟩
    have h1 : (1 : ℝ) ≤ k * (x - s) := by
      rw [← div_le_iff₀ (by linarith)]
      exact hK.le.trans (by exact_mod_cast hk)
    rw [ramp, max_eq_right (by linarith), min_eq_left h1, jump, ite_eq_left hx]
  · exact Eventually.of_forall fun k => by
      rw [ramp_left k (not_lt.1 hx), jump, ite_eq_right hx]

/-- Step 2: `h_k(x)` converges to `f(x)`. -/
lemma tendsto_h (r : ℕ → ℚ) (x : ℝ) : Tendsto (fun k => h r k x) atTop (𝓝 (f r x)) := by
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have first : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Finset.range N, ramp k (r n) x = jump (r n) x :=
    (Finset.eventually_all _).2 fun n _ => ramp_eventually (r n) x
  obtain ⟨K, hK⟩ := eventually_atTop.1 first
  refine ⟨max K N, fun k hk => lt_of_le_of_lt ?_ hN⟩
  -- `h_k(x)` is the sum of all terms if the ramps from number `k` on are replaced by `0`
  let c : ℕ → ℝ := fun n => if n < k then ramp k (r n) x else 0
  have e : h r k x = ∑' n, w n * c n := by
    rw [tsum_eq_sum (s := Finset.range k) fun n hn => by
      simp only [c, ite_eq_right (fun h => hn (Finset.mem_range.2 h)), mul_zero]]
    exact Finset.sum_congr rfl fun n hn => by
      simp only [c, ite_eq_left (Finset.mem_range.1 hn), w, ramp]
  rw [Real.dist_eq, f_eq, e]
  refine abs_sub_le (fun n => ?_) (fun n => ?_) (fun _ => jump_nonneg _ _) (fun _ => jump_le_one _ _)
    fun n hn => ?_
  · simp only [c]; split_ifs
    · exact le_min zero_le_one (le_max_left _ _)
    · exact le_rfl
  · simp only [c]; split_ifs
    · exact min_le_left _ _
    · exact zero_le_one
  · have hnk : n < k := by omega
    simp only [c, ite_eq_left hnk]
    exact hK k (by omega) n (Finset.mem_range.2 hn)

/-- Step 3: the union `G_k` of all open intervals on which the values of `g` differ by less than `1/k`. -/
def steady (g : ℝ → ℝ) (k : ℕ) : Set ℝ :=
  ⋃₀ {V | (∃ a b, V = Ioo a b) ∧ ∀ y ∈ V, ∀ z ∈ V, |g y - g z| < 1 / (k : ℝ)}

lemma isOpen_steady (g : ℝ → ℝ) (k : ℕ) : IsOpen (steady g k) :=
  isOpen_sUnion fun _ hV => by obtain ⟨⟨a, b, rfl⟩, -⟩ := hV; exact isOpen_Ioo

/-- Step 3: the points of continuity are the common points of the `G_k`. -/
lemma continuity_eq (g : ℝ → ℝ) : {x | ContinuousAt g x} = ⋂ k, steady g (k + 1) := by
  ext x
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro hx k
    have hk : (0 : ℝ) < 1 / (k + 1 : ℕ) := by positivity
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 hx (1 / (k + 1 : ℕ) / 2) (by linarith)
    refine ⟨Ioo (x - δ) (x + δ), ⟨⟨_, _, rfl⟩, fun y hy z hz => ?_⟩, by linarith, by linarith⟩
    have near {y : ℝ} (hy : y ∈ Ioo (x - δ) (x + δ)) : |g y - g x| < 1 / (k + 1 : ℕ) / 2 := by
      rw [← Real.dist_eq]
      exact hc (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have a := abs_lt.1 (near hy)
    have b := abs_lt.1 (near hz)
    rw [abs_lt]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · intro hx
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rw [← Nat.cast_add_one] at hk
    obtain ⟨V, ⟨⟨a, b, rfl⟩, hV⟩, hxV⟩ := hx k
    filter_upwards [isOpen_Ioo.mem_nhds hxV] with y hy
    rw [Real.dist_eq]
    exact (hV y hy x hxV).trans hk

/-- Step 3: countably many open sets do not have exactly the rational numbers in common. -/
lemma iInter_ne_rat {G : ℕ → Set ℝ} (hG : ∀ k, IsOpen (G k)) : ⋂ k, G k ≠ range ((↑) : ℚ → ℝ) := by
  intro hQ
  -- each `G_k` contains the rational numbers, so it is dense
  have dG (k : ℕ) : Dense (G k) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).mono (hQ ▸ iInter_subset G k)
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have dq (n : ℕ) : Dense ({(q n : ℝ)}ᶜ : Set ℝ) := dense_compl_singleton _
  -- the two lists in one: `G k` at the even places, the lines without one fraction at the odd ones
  let S : ℕ → Set ℝ := fun n => if n % 2 = 0 then G (n / 2) else {(q (n / 2) : ℝ)}ᶜ
  obtain ⟨x, -, hx⟩ := part_a isOpen_univ univ_nonempty (G := S)
    (fun n => by simp only [S]; split_ifs; exacts [hG _, isOpen_compl_singleton])
    (fun n => by simp only [S]; split_ifs; exacts [dG _, dq _])
  have hxQ : x ∈ range ((↑) : ℚ → ℝ) := by
    rw [← hQ]
    refine mem_iInter.2 fun k => ?_
    have := hx (2 * k)
    simpa [S] using this
  obtain ⟨p, rfl⟩ := hxQ
  obtain ⟨n, rfl⟩ := hq p
  have := hx (2 * n + 1)
  have e1 : (2 * n + 1) % 2 = 1 := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  simp [S, e1, e2] at this

/-- Step 4: a limit `v` of continuous functions whose values are whole numbers is constant on some interval
inside each open interval `(a, b)`. -/
lemma constant_somewhere {u : ℕ → ℝ → ℝ} {v : ℝ → ℤ} (hu : ∀ n, Continuous (u n))
    (hv : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x : ℝ))) {a b : ℝ} (hab : a < b) :
    ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Ioo a b ∧ ∃ m : ℤ, ∀ y ∈ Icc c d, v y = m := by
  -- the limit is continuous at some point `p` of `(a, b)`
  obtain ⟨p, hp, hc⟩ := (PointwiseLimit.pointwise_limit.1 ℝ u (fun x => (v x : ℝ)) hu hv).2 _
    isOpen_Ioo (nonempty_Ioo.2 hab)
  -- near `p` the values differ from `v p` by less than `1`
  obtain ⟨δ, hδ, near⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  obtain ⟨η, hη, inside⟩ := Metric.isOpen_iff.1 isOpen_Ioo p hp
  have hm : 0 < min δ η := lt_min hδ hη
  have close : ∀ y ∈ Icc (p - min δ η / 2) (p + min δ η / 2), dist y p < min δ η := by
    intro y hy
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  refine ⟨p - min δ η / 2, p + min δ η / 2, by linarith,
    fun y hy => inside ((close y hy).trans_le (min_le_right _ _)), v p, fun y hy => ?_⟩
  -- they are whole numbers, so they are equal to `v p`
  have h1 := near ((close y hy).trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h1
  have h2 : |v y - v p| < 1 := by exact_mod_cast h1
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)

/-- Certifies `x.top.most.breaks.solution`, for a list `r` that contains each rational number once.
(a) `f` is continuous exactly at the irrational numbers. (b) The ramps `h_k` are continuous and converge to `f` at
each point. (c) The points at which a function is continuous are the intersection of countably many open sets, and
they are never exactly the rational numbers. (d) If continuous functions `u_n` converge at each point to a whole
number `v x`, each interval `(a, b)` contains an interval `[c, d]` of positive length on which `v` is constant. -/
theorem breaks (r : ℕ → ℚ) (hr : Function.Bijective r) :
    (∀ x, ContinuousAt (f r) x ↔ Irrational x) ∧
    ((∀ k, Continuous (h r k)) ∧ ∀ x, Tendsto (fun k => h r k x) atTop (𝓝 (f r x))) ∧
    (∀ g : ℝ → ℝ, (∃ G : ℕ → Set ℝ, (∀ k, IsOpen (G k)) ∧ {x | ContinuousAt g x} = ⋂ k, G k) ∧
      {x | ContinuousAt g x} ≠ range ((↑) : ℚ → ℝ)) ∧
    ∀ (u : ℕ → ℝ → ℝ) (v : ℝ → ℤ), (∀ n, Continuous (u n)) →
      (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x : ℝ))) → ∀ a b : ℝ, a < b →
        ∃ c d : ℝ, c < d ∧ Icc c d ⊆ Ioo a b ∧ ∃ m : ℤ, ∀ y ∈ Icc c d, v y = m := by
  refine ⟨fun x => ⟨fun hx => ?_, continuousAt r⟩, ⟨continuous_h r, tendsto_h r⟩, fun g => ⟨⟨_,
    fun k => isOpen_steady g (k + 1), continuity_eq g⟩, ?_⟩,
    fun _ _ hu hv _ _ hab => constant_somewhere hu hv hab⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨n, rfl⟩ := hr.2 p
    exact not_continuousAt r n hx
  · rw [continuity_eq]
    exact iInter_ne_rat fun k => isOpen_steady g (k + 1)

end Arche.Lessons.Next.N4Most.Breaks
