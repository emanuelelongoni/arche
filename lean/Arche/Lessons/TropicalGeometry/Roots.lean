import Arche.Lessons.TropicalGeometry.Univariate
import Mathlib.Topology.LocallyConstant.Basic

namespace Arche.Lessons.TropicalGeometry.Roots

open Finset Filter Topology Univariate

section Real

/-! The finite terms: a nonempty set `S` of exponents and real coefficients `c`. -/

variable {n : ℕ} {S : Finset (Fin (n + 1))} {c : Fin (n + 1) → ℝ}

/-- The affine function of the exponent `i`. -/
def line (c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (x : ℝ) : ℝ := c i + (i : ℕ) * x

/-- The indices of the minimum at `x`. -/
noncomputable def M (S : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ) (x : ℝ) :
    Finset (Fin (n + 1)) := S.filter fun i => ∀ j ∈ S, line c i x ≤ line c j x

theorem M_nonempty (hS : S.Nonempty) (x : ℝ) : (M S c x).Nonempty := by
  obtain ⟨i, hi, h⟩ := S.exists_min_image (fun i => line c i x) hS
  exact ⟨i, mem_filter.2 ⟨hi, h⟩⟩

/-- `i_max` at `x`. -/
noncomputable def hi (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) (x : ℝ) : Fin (n + 1) :=
  (M S c x).max' (M_nonempty hS x)

/-- `i_min` at `x`. -/
noncomputable def lo (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) (x : ℝ) : Fin (n + 1) :=
  (M S c x).min' (M_nonempty hS x)

/-- The value of the minimum at `x`. -/
noncomputable def g (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) (x : ℝ) : ℝ := line c (hi hS c x) x

theorem hi_mem (hS : S.Nonempty) (x : ℝ) : hi hS c x ∈ M S c x := max'_mem _ _
theorem lo_mem (hS : S.Nonempty) (x : ℝ) : lo hS c x ∈ M S c x := min'_mem _ _

theorem line_eq (hS : S.Nonempty) {x : ℝ} {i : Fin (n + 1)} (h : i ∈ M S c x) :
    line c i x = g hS c x :=
  le_antisymm ((mem_filter.1 h).2 _ (mem_filter.1 (hi_mem hS x)).1)
    ((mem_filter.1 (hi_mem hS x)).2 _ (mem_filter.1 h).1)

theorem lo_le_hi (hS : S.Nonempty) (x : ℝ) : lo hS c x ≤ hi hS c x := min'_le _ _ (hi_mem hS x)

theorem of_eq (hS : S.Nonempty) {x : ℝ} {i : Fin (n + 1)} (h : M S c x = {i}) :
    hi hS c x = i ∧ lo hS c x = i :=
  ⟨mem_singleton.1 (h ▸ hi_mem hS x), mem_singleton.1 (h ▸ lo_mem hS x)⟩

theorem eq_single {x : ℝ} {i : Fin (n + 1)} (hi : i ∈ S)
    (h : ∀ j ∈ S, j ≠ i → line c i x < line c j x) : M S c x = {i} := by
  ext j
  simp only [M, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hj, hm⟩
    by_contra hne
    exact absurd (hm i hi) (not_le.2 (h j hj hne))
  · rintro rfl
    exact ⟨hi, fun k hk => if e : k = j then e ▸ le_rfl else (h k hk e).le⟩

/-- Step 1. To the left of `r` only `i_max` attains the minimum, to the right only `i_min`. -/
theorem near (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) (r : ℝ) : ∀ᶠ x in 𝓝 r,
    (x < r → M S c x = {hi hS c r}) ∧ (r < x → M S c x = {lo hS c r}) := by
  have h1 : ∀ᶠ x in 𝓝 r, ∀ i ∈ S, ∀ j ∈ M S c r, i ∉ M S c r → line c j x < line c i x := by
    refine (eventually_all_finset S).2 fun i hi => (eventually_all_finset _).2 fun j hj => ?_
    by_cases hm : i ∈ M S c r
    · exact Eventually.of_forall fun x h => absurd hm h
    · have : line c j r < line c i r := by
        by_contra hc
        exact hm (mem_filter.2 ⟨hi, fun k hk => (not_lt.1 hc).trans ((mem_filter.1 hj).2 k hk)⟩)
      have hc : ∀ i, Continuous (line c i) := fun i => by unfold line; fun_prop
      exact ((hc j).continuousAt.eventually_lt (hc i).continuousAt this).mono fun x h _ => h
  filter_upwards [h1] with x h1
  have h2 : ∀ i ∈ M S c r, line c i x = g hS c r + (i : ℕ) * (x - r) := fun i hi => by
    rw [← line_eq hS hi]; unfold line; ring
  refine ⟨fun hx => eq_single (mem_filter.1 (hi_mem hS r)).1 fun j hj hne => ?_,
    fun hx => eq_single (mem_filter.1 (lo_mem hS r)).1 fun j hj hne => ?_⟩
  · by_cases hm : j ∈ M S c r
    · rw [h2 _ hm, h2 _ (hi_mem hS r)]
      have : (j : ℕ) < (hi hS c r : ℕ) := lt_of_le_of_ne (le_max' _ _ hm) fun e => hne (Fin.ext e)
      have : ((j : ℕ) : ℝ) < ((hi hS c r : ℕ) : ℝ) := by exact_mod_cast this
      nlinarith
    · exact h1 j hj _ (hi_mem hS r) hm
  · by_cases hm : j ∈ M S c r
    · rw [h2 _ hm, h2 _ (lo_mem hS r)]
      have : (lo hS c r : ℕ) < (j : ℕ) :=
        lt_of_le_of_ne (min'_le _ _ hm) fun e => hne (Fin.ext e.symm)
      have : ((lo hS c r : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast this
      nlinarith
    · exact h1 j hj _ (lo_mem hS r) hm

theorem near_left (hS : S.Nonempty) (r : ℝ) : ∀ᶠ x in 𝓝 r, x ≤ r →
    g hS c x = g hS c r + (hi hS c r : ℕ) * (x - r) := by
  filter_upwards [near hS c r] with x h hx
  rcases hx.eq_or_lt with rfl | hx
  · ring
  · rw [← line_eq hS (hi_mem hS r), g, (of_eq hS (h.1 hx)).1]; unfold line; ring

theorem near_right (hS : S.Nonempty) (r : ℝ) : ∀ᶠ x in 𝓝 r, r ≤ x →
    g hS c x = g hS c r + (lo hS c r : ℕ) * (x - r) := by
  filter_upwards [near hS c r] with x h hx
  rcases hx.eq_or_lt with rfl | hx
  · ring
  · rw [← line_eq hS (lo_mem hS r), g, (of_eq hS (h.2 hx)).1]; unfold line; ring

/-- After the last corner the index is the smallest one. -/
theorem far_right (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) :
    ∀ᶠ x in atTop, M S c x = {S.min' hS} := by
  have : ∀ᶠ x : ℝ in atTop, ∀ i ∈ S, |c (S.min' hS) - c i| < x :=
    (eventually_all_finset S).2 fun i _ => eventually_gt_atTop _
  filter_upwards [this] with x h
  refine eq_single (min'_mem _ _) fun j hj hne => ?_
  have h1 : (S.min' hS : ℕ) < (j : ℕ) :=
    lt_of_le_of_ne (min'_le _ _ hj) fun e => hne (Fin.ext e.symm)
  have h2 : ((S.min' hS : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 := abs_lt.1 (h j hj)
  unfold line
  nlinarith

/-- Before the first corner the index is the largest one. -/
theorem far_left (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) :
    ∀ᶠ x in atBot, M S c x = {S.max' hS} := by
  have : ∀ᶠ x : ℝ in atBot, ∀ i ∈ S, x < -|c (S.max' hS) - c i| :=
    (eventually_all_finset S).2 fun i _ => eventually_lt_atBot _
  filter_upwards [this] with x h
  refine eq_single (max'_mem _ _) fun j hj hne => ?_
  have h1 : (j : ℕ) < (S.max' hS : ℕ) := lt_of_le_of_ne (le_max' _ _ hj) fun e => hne (Fin.ext e)
  have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((S.max' hS : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 := abs_lt.1 (lt_neg.1 (h j hj))
  unfold line
  nlinarith

/-- There are finitely many corners: each solves `c i + i r = c j + j r` for some `i ≠ j`. -/
theorem finite_corners (S : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ) :
    {r : ℝ | 1 < (M S c r).card}.Finite := by
  refine (Set.finite_range fun p : Fin (n + 1) × Fin (n + 1) =>
    (c p.2 - c p.1) / (((p.1 : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))).subset fun r hr => ?_
  obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.1 hr
  refine ⟨(i, j), ?_⟩
  have h1 := le_antisymm ((mem_filter.1 hi).2 j (mem_filter.1 hj).1)
    ((mem_filter.1 hj).2 i (mem_filter.1 hi).1)
  have h2 : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≠ 0 := fun e =>
    hne (Fin.ext (by exact_mod_cast sub_eq_zero.1 e))
  unfold line at h1
  simp only
  rw [div_eq_iff h2]; linarith

/-- The corners. -/
noncomputable def C (S : Finset (Fin (n + 1))) (c : Fin (n + 1) → ℝ) : Finset ℝ :=
  (finite_corners S c).toFinset

/-- The multiplicity `i_max - i_min`. -/
noncomputable def m (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) (r : ℝ) : ℕ :=
  (hi hS c r : ℕ) - (lo hS c r : ℕ)

theorem m_cast (hS : S.Nonempty) (r : ℝ) :
    (m hS c r : ℝ) = (hi hS c r : ℕ) - (lo hS c r : ℕ) := by
  rw [m, Nat.cast_sub (lo_le_hi hS r)]

theorem corner_iff (hS : S.Nonempty) (r : ℝ) : 1 < (M S c r).card ↔ 0 < m hS c r := by
  rw [m, Nat.sub_pos_iff_lt]
  constructor
  · exact fun h => min'_lt_max'_of_card _ h
  · exact fun h => one_lt_card.2 ⟨_, lo_mem hS r, _, hi_mem hS r, fun e => h.ne (congrArg _ e)⟩

theorem m_of_notMem (hS : S.Nonempty) {r : ℝ} (h : r ∉ C S c) : m hS c r = 0 := by
  by_contra h0
  exact h ((finite_corners S c).mem_toFinset.2 ((corner_iff hS r).2 (Nat.pos_of_ne_zero h0)))

/-- Near `r` no corner other than `r` is met. -/
theorem no_corner (r : ℝ) : ∀ᶠ x in 𝓝 r, ∀ d ∈ C S c, (d < r → d < x) ∧ (r < d → x < d) := by
  refine (eventually_all_finset _).2 fun d _ => ?_
  rcases lt_trichotomy d r with h | rfl | h
  · exact (eventually_gt_nhds h).mono fun x hx => ⟨fun _ => hx, fun h' => absurd h h'.not_gt⟩
  · exact Eventually.of_forall fun x => ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · exact (eventually_lt_nhds h).mono fun x hx => ⟨fun h' => absurd h h'.not_gt, fun _ => hx⟩

theorem const_of_near {f : ℝ → ℝ} (h : ∀ r, ∀ᶠ x in 𝓝 r, f x = f r) (x y : ℝ) : f x = f y :=
  ((IsLocallyConstant.iff_eventually_eq f).2 h).apply_eq_of_isPreconnected
    isPreconnected_univ trivial trivial

/-- The sum over the corners from `r` on, split at `r`. -/
theorem split (hS : S.Nonempty) (r : ℝ) :
    ∑ d ∈ C S c, (if r ≤ d then (m hS c d : ℝ) else 0) =
      m hS c r + ∑ d ∈ C S c, (if r < d then (m hS c d : ℝ) else 0) := by
  have h1 : (m hS c r : ℝ) = ∑ d ∈ C S c, if r = d then (m hS c d : ℝ) else 0 := by
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · simp [m_of_notMem hS h]
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rcases lt_trichotomy r d with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [h.not_ge, h.not_gt, h.ne']

/-- Step 2, the index. Between corners it is constant, at a corner it changes from `i_max` to
`i_min`, and at the end it is `k`. -/
theorem index (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) (x : ℝ) : ((hi hS c x : ℕ) : ℝ) =
    (S.min' hS : ℕ) + ∑ d ∈ C S c, if x ≤ d then (m hS c d : ℝ) else 0 := by
  have key := const_of_near
    (f := fun x => ((hi hS c x : ℕ) : ℝ) - ∑ d ∈ C S c, if x ≤ d then (m hS c d : ℝ) else 0)
    fun r => by
      filter_upwards [near hS c r, no_corner (S := S) (c := c) r] with x h1 h2
      rcases lt_trichotomy x r with h | rfl | h
      · rw [(of_eq hS (h1.1 h)).1]
        congr 1
        refine sum_congr rfl fun d hd => ?_
        by_cases hr : r ≤ d
        · simp [hr, h.le.trans hr]
        · simp [hr, (h2 d hd).1 (not_le.1 hr)]
      · rfl
      · rw [(of_eq hS (h1.2 h)).1, split hS r, m_cast]
        have : ∑ d ∈ C S c, (if x ≤ d then (m hS c d : ℝ) else 0) =
            ∑ d ∈ C S c, if r < d then (m hS c d : ℝ) else 0 := by
          refine sum_congr rfl fun d hd => ?_
          by_cases hr : r < d
          · simp [hr, ((h2 d hd).2 hr).le]
          · simp [hr, lt_of_le_of_lt (not_lt.1 hr) h]
        rw [this]; ring
  have hb : ∀ᶠ y : ℝ in atTop, ∀ d ∈ C S c, d < y :=
    (eventually_all_finset _).2 fun d _ => eventually_gt_atTop d
  obtain ⟨y, h1, h2⟩ := ((far_right hS c).and hb).exists
  have h3 := key x y
  rw [(of_eq hS h1).1, sum_eq_zero (s := C S c)
    (f := fun d => if y ≤ d then (m hS c d : ℝ) else 0) fun d hd => by simp [h2 d hd]] at h3
  linarith

/-- The multiplicities of the corners have the sum `n - k`. -/
theorem total (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) :
    (S.max' hS : ℕ) = (S.min' hS : ℕ) + ∑ d ∈ C S c, m hS c d := by
  have hb : ∀ᶠ y : ℝ in atBot, ∀ d ∈ C S c, y ≤ d :=
    (eventually_all_finset _).2 fun d _ => eventually_le_atBot d
  obtain ⟨y, h1, h2⟩ := ((far_left hS c).and hb).exists
  have h3 := index hS c y
  rw [(of_eq hS h1).1, sum_congr rfl fun d hd => ite_eq_left (h2 d hd)] at h3
  exact_mod_cast h3

/-- Step 2, the values. The product of the linear factors is the given function. -/
theorem value (hS : S.Nonempty) (c : Fin (n + 1) → ℝ) (x : ℝ) : g hS c x =
    c (S.max' hS) + ((S.min' hS : ℕ) * x + ∑ d ∈ C S c, m hS c d * min x d) := by
  have key := const_of_near
    (f := fun x => ((S.min' hS : ℕ) * x + ∑ d ∈ C S c, m hS c d * min x d) - g hS c x) fun r => by
      filter_upwards [near_left (c := c) hS r, near_right (c := c) hS r,
        no_corner (S := S) (c := c) r] with x hl hr h2
      rcases le_total x r with h | h
      · have e : ∑ d ∈ C S c, m hS c d * min x d = ∑ d ∈ C S c, m hS c d * min r d +
            (∑ d ∈ C S c, if r ≤ d then (m hS c d : ℝ) else 0) * (x - r) := by
          rw [sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun d hd => ?_
          by_cases hd' : r ≤ d
          · simp [hd', h.trans hd']; ring
          · have := not_le.1 hd'
            simp [hd', this.le, ((h2 d hd).1 this).le]
        have i := index hS c r
        rw [e, hl h, i]; ring
      · have e : ∑ d ∈ C S c, m hS c d * min x d = ∑ d ∈ C S c, m hS c d * min r d +
            (∑ d ∈ C S c, if r < d then (m hS c d : ℝ) else 0) * (x - r) := by
          rw [sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun d hd => ?_
          by_cases hd' : r < d
          · simp [hd', hd'.le, ((h2 d hd).2 hd').le]; ring
          · have := not_lt.1 hd'
            simp [hd', this, this.trans h]
        have i := index hS c r
        rw [split hS r, m_cast] at i
        have i' : ((lo hS c r : ℕ) : ℝ) =
          (S.min' hS : ℕ) + ∑ d ∈ C S c, if r < d then (m hS c d : ℝ) else 0 := by linarith
        rw [e, hr h, i']; ring
  have hb : ∀ᶠ y : ℝ in atBot, ∀ d ∈ C S c, y ≤ d :=
    (eventually_all_finset _).2 fun d _ => eventually_le_atBot d
  obtain ⟨y, h1, h2⟩ := ((far_left hS c).and hb).exists
  have h3 := key x y
  have h4 : ((S.max' hS : ℕ) : ℝ) = (S.min' hS : ℕ) + ∑ d ∈ C S c, (m hS c d : ℝ) := by
    exact_mod_cast total hS c
  have h5 : ∑ d ∈ C S c, (m hS c d : ℝ) * min y d = (∑ d ∈ C S c, (m hS c d : ℝ)) * y := by
    rw [sum_mul]
    exact sum_congr rfl fun d hd => by rw [min_eq_left (h2 d hd)]
  have h6 : g hS c y = line c (S.max' hS) y := by rw [g, (of_eq hS h1).1]
  rw [h5, h6, line, h4] at h3
  linarith

end Real

/-! ### Products of linear factors -/

/-- The real number `∑ min(x, r_j)`. -/
noncomputable def H (R : Multiset (WithTop ℝ)) (x : ℝ) : ℝ :=
  (R.map fun r => (min (x : WithTop ℝ) r).untopD 0).sum

theorem H_coe (R : Multiset (WithTop ℝ)) (x : ℝ) :
    (R.map fun r => min (x : WithTop ℝ) r).sum = (H R x : WithTop ℝ) := by
  induction R using Multiset.induction_on with
  | empty => simp [H]
  | cons r R ih =>
    simp only [H, Multiset.map_cons, Multiset.sum_cons, WithTop.coe_add] at ih ⊢
    rw [ih]
    congr 1
    exact (coe_untopD (ne_of_lt (lt_of_le_of_lt (min_le_left _ _)
      (WithTop.coe_lt_top x)))).symm

/-- The slope on the left minus the slope on the right counts the `r_j` equal to `r`. -/
theorem H_near (R : Multiset (WithTop ℝ)) (r : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    H R (r + t) + H R (r - t) + R.count (r : WithTop ℝ) * t = 2 * H R r := by
  induction R using Multiset.induction_on with
  | empty => simp [H]
  | cons s R ih =>
    have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), (min ((r + t : ℝ) : WithTop ℝ) s).untopD 0 +
        (min ((r - t : ℝ) : WithTop ℝ) s).untopD 0 + (if (r : WithTop ℝ) = s then 1 else 0) * t =
        2 * (min (r : WithTop ℝ) s).untopD 0 := by
      induction s using WithTop.recTopCoe with
      | top =>
        refine Eventually.of_forall fun t => ?_
        simp only [min_eq_left le_top, WithTop.untopD_coe, WithTop.coe_ne_top, ite_false]; ring
      | coe s =>
        simp only [← WithTop.coe_min, WithTop.untopD_coe, WithTop.coe_inj]
        rcases lt_trichotomy r s with h | rfl | h
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht
          rw [min_eq_left (by linarith [ht.2]), min_eq_left (by linarith [ht.1]),
            min_eq_left h.le, ite_eq_right h.ne]; ring
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have := Set.mem_Ioi.1 ht
          rw [min_eq_right (by linarith), min_eq_left (by linarith), min_self, ite_eq_left rfl]; ring
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht
          rw [min_eq_right (by linarith [ht.1]), min_eq_right (by linarith [ht.2]),
            min_eq_right h.le, ite_eq_right h.ne']; ring
    filter_upwards [ih, hs] with t h1 h2
    simp only [H, Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons] at h1 h2 ⊢
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    linarith

/-- For large `x` the slope counts the `r_j` equal to `∞`. -/
theorem H_far (R : Multiset (WithTop ℝ)) : ∀ᶠ x in atTop, H R (x + 1) - H R x = R.count ⊤ := by
  induction R using Multiset.induction_on with
  | empty => simp [H]
  | cons s R ih =>
    have hs : ∀ᶠ x : ℝ in atTop, (min ((x + 1 : ℝ) : WithTop ℝ) s).untopD 0 -
        (min (x : WithTop ℝ) s).untopD 0 = if ⊤ = s then 1 else 0 := by
      induction s using WithTop.recTopCoe with
      | top =>
        refine Eventually.of_forall fun t => ?_
        simp only [min_eq_left le_top, WithTop.untopD_coe, ite_true]; ring
      | coe s =>
        filter_upwards [eventually_ge_atTop s] with x hx
        rw [← WithTop.coe_min, ← WithTop.coe_min, min_eq_right hx, min_eq_right (by linarith)]
        simp
    filter_upwards [ih, hs] with x h1 h2
    simp only [H, Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons] at h1 h2 ⊢
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    linarith

/-! ### Passage to coefficients in `ℝ ∪ {∞}` -/

variable {n : ℕ} (a : Fin (n + 1) → WithTop ℝ)

/-- The exponents with a finite coefficient. -/
noncomputable def supp : Finset (Fin (n + 1)) := univ.filter fun i => a i ≠ ⊤

/-- The finite coefficients. -/
noncomputable def co (i : Fin (n + 1)) : ℝ := (a i).untopD 0

theorem co_coe {i : Fin (n + 1)} (h : a i ≠ ⊤) : a i = (co a i : WithTop ℝ) :=
  (coe_untopD h).symm

theorem trop_eq (hS : (supp a).Nonempty) (x : ℝ) : trop a x = (g hS (co a) x : WithTop ℝ) := by
  have hm := hi_mem (c := co a) hS x
  have h1 := mem_filter.1 hm
  refine le_antisymm ?_ (Finset.le_inf fun i _ => ?_)
  · refine (inf_le (mem_univ (hi hS (co a) x))).trans ?_
    rw [co_coe a (mem_filter.1 h1.1).2, ← WithTop.coe_add]
    exact le_rfl
  · by_cases hi : a i = ⊤
    · simp [hi]
    · rw [co_coe a hi, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact h1.2 i (mem_filter.2 ⟨mem_univ _, hi⟩)

theorem minimisers_eq (hS : (supp a).Nonempty) (x : ℝ) :
    minimisers a x = M (supp a) (co a) x := by
  ext i
  rw [minimisers, mem_filter, trop_eq a hS]
  constructor
  · rintro ⟨-, h⟩
    have hi : a i ≠ ⊤ := fun e => by simp [e] at h
    rw [co_coe a hi, ← WithTop.coe_add, WithTop.coe_inj] at h
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hi⟩, fun j hj => ?_⟩
    exact h.le.trans ((mem_filter.1 (hi_mem hS x)).2 j hj)
  · intro h
    have hi : a i ≠ ⊤ := (mem_filter.1 (mem_filter.1 h).1).2
    refine ⟨mem_univ _, ?_⟩
    rw [co_coe a hi, ← WithTop.coe_add, WithTop.coe_inj]
    exact line_eq hS h

variable {a}

/-- Step 3. The numbers of the `r_j` are read off from the function. -/
theorem counts (ha : a (Fin.last n) ≠ ⊤) (hS : (supp a).Nonempty) {R : Multiset (WithTop ℝ)}
    (hR : IsRoots a R) : (∀ r : ℝ, R.count (r : WithTop ℝ) = m hS (co a) r) ∧
      R.count ⊤ = ((supp a).min' hS : ℕ) := by
  have h : ∀ x, g hS (co a) x = co a (Fin.last n) + H R x := fun x => by
    have := hR.2 x
    rw [trop_eq a hS, H_coe, co_coe a ha, ← WithTop.coe_add, WithTop.coe_inj] at this
    exact this
  constructor
  · intro r
    have hp : Tendsto (fun t : ℝ => r + t) (𝓝[>] 0) (𝓝 r) :=
      (Continuous.tendsto' (by fun_prop) 0 r (by simp)).mono_left nhdsWithin_le_nhds
    have hq : Tendsto (fun t : ℝ => r - t) (𝓝[>] 0) (𝓝 r) :=
      (Continuous.tendsto' (by fun_prop) 0 r (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2, h3, h4⟩ := ((H_near R r).and ((hp.eventually (near_right (c := co a) hS r)).and
      ((hq.eventually (near_left (c := co a) hS r)).and self_mem_nhdsWithin))).exists
    have h4 : 0 < t := h4
    have h2 := h2 (by linarith)
    have h3 := h3 (by linarith)
    rw [h, h] at h2 h3
    have : (R.count (r : WithTop ℝ) : ℝ) * t = m hS (co a) r * t := by rw [m_cast]; linarith
    exact_mod_cast mul_right_cancel₀ h4.ne' this
  · have h5 := far_right hS (co a)
    obtain ⟨x, h1, h2, h3⟩ := ((H_far R).and (h5.and
      ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually h5))).exists
    have e1 := h x
    have e2 := h (x + 1)
    simp only [id] at h3
    rw [g, (of_eq hS h2).1, line] at e1
    rw [g, (of_eq hS h3).1, line] at e2
    have : (R.count ⊤ : ℝ) = ((supp a).min' hS : ℕ) := by linarith
    exact_mod_cast this

/-- Step 2. The corners with their multiplicities, and `∞` with the multiplicity `k`. -/
theorem exists_roots (ha : a (Fin.last n) ≠ ⊤) : ∃ R, IsRoots a R := by
  have hl : Fin.last n ∈ supp a := mem_filter.2 ⟨mem_univ _, ha⟩
  have hS : (supp a).Nonempty := ⟨_, hl⟩
  have hmax : (supp a).max' hS = Fin.last n := le_antisymm (Fin.le_last _) (le_max' _ _ hl)
  refine ⟨∑ d ∈ C (supp a) (co a), Multiset.replicate (m hS (co a) d) (d : WithTop ℝ) +
    Multiset.replicate ((supp a).min' hS : ℕ) ⊤, ?_, fun x => ?_⟩
  · have := total hS (co a)
    rw [hmax, Fin.val_last] at this
    simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
    omega
  · rw [trop_eq a hS, value hS (co a) x, hmax, co_coe a ha, Multiset.map_add, Multiset.sum_add]
    have : ((∑ d ∈ C (supp a) (co a), Multiset.replicate (m hS (co a) d) (d : WithTop ℝ)).map
        fun r => min (x : WithTop ℝ) r).sum =
        ((∑ d ∈ C (supp a) (co a), (m hS (co a) d : ℝ) * min x d : ℝ) : WithTop ℝ) := by
      induction C (supp a) (co a) using Finset.induction_on with
      | empty => simp
      | insert d s hd ih =>
        rw [sum_insert hd, sum_insert hd, Multiset.map_add, Multiset.sum_add, ih,
          Multiset.map_replicate, Multiset.sum_replicate, WithTop.coe_add, ← WithTop.coe_min,
          ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [this, Multiset.map_replicate, Multiset.sum_replicate, min_eq_left le_top,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
    norm_cast
    ring

/-- geo.tropical.roots.proof. The fundamental theorem for tropical polynomials: existence and
uniqueness of the `n` roots, (a) the number of infinite roots, (b) the real roots and their
multiplicities. -/
theorem roots (ha : a (Fin.last n) ≠ ⊤) :
    (∃! R : Multiset (WithTop ℝ), IsRoots a R) ∧
    ∀ R : Multiset (WithTop ℝ), IsRoots a R →
      IsLeast {i : ℕ | ∃ h : i < n + 1, a ⟨i, h⟩ ≠ ⊤} (R.count ⊤) ∧
      ∀ r : ℝ, ((r : WithTop ℝ) ∈ R ↔ ∃ i ∈ minimisers a r, ∃ j ∈ minimisers a r, i ≠ j) ∧
        R.count (r : WithTop ℝ) =
          ((minimisers a r).max' (minimisers_nonempty a r) : ℕ) -
            ((minimisers a r).min' (minimisers_nonempty a r) : ℕ) := by
  have hS : (supp a).Nonempty := ⟨_, mem_filter.2 ⟨mem_univ _, ha⟩⟩
  constructor
  · obtain ⟨R, hR⟩ := exists_roots ha
    refine ⟨R, hR, fun R' hR' => Multiset.ext.2 fun s => ?_⟩
    have h1 := counts ha hS hR
    have h2 := counts ha hS hR'
    induction s using WithTop.recTopCoe with
    | top => rw [h1.2, h2.2]
    | coe s => rw [h1.1, h2.1]
  · intro R hR
    have h1 := counts ha hS hR
    refine ⟨?_, fun r => ⟨?_, ?_⟩⟩
    · rw [h1.2]
      refine ⟨⟨((supp a).min' hS).2, (mem_filter.1 (min'_mem _ hS)).2⟩, ?_⟩
      rintro i ⟨h, hi⟩
      exact min'_le (supp a) ⟨i, h⟩ (mem_filter.2 ⟨mem_univ _, hi⟩)
    · rw [← Multiset.count_pos, h1.1, ← corner_iff, one_lt_card, minimisers_eq a hS]
    · simp only [minimisers_eq a hS]
      exact h1.1 r

end Arche.Lessons.TropicalGeometry.Roots
