import Arche.Lessons.Convex.Hull
import Arche.Lessons.Convex.Separation
import Arche.Lessons.Next.N10Helly.CompactHull

/-! Certificate for `geo.helly.smallest-ball.proof`. The space is any real inner product space `E` of
finite dimension `n = finrank ℝ E`. A closed ball is given by its centre and its radius. -/

open Finset Module Metric
open scoped RealInnerProductSpace
namespace Arche.Lessons.Next.N10Helly.SmallestBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed ball with the centre `c` and the radius `R ≥ 0` contains `S`, and no closed ball that
contains `S` has a smaller radius. -/
def IsSmallest (S : Set E) (c : E) (R : ℝ) : Prop :=
  0 ≤ R ∧ S ⊆ closedBall c R ∧ ∀ c' R', 0 ≤ R' → S ⊆ closedBall c' R' → R ≤ R'

/-- The points of `S` at the distance `R` from `c`. -/
def touching (S : Set E) (c : E) (R : ℝ) : Set E := {s | s ∈ S ∧ dist s c = R}

/-! ### Step 1 -/

omit [InnerProductSpace ℝ E] in
/-- `ρ x` is the greatest distance from `x` to a point of `S`. -/
lemma exists_rho {S : Set E} (hS : IsCompact S) (hn : S.Nonempty) :
    ∃ ρ : E → ℝ, ∀ x, (∀ s ∈ S, dist s x ≤ ρ x) ∧ ∃ s ∈ S, dist s x = ρ x := by
  have : ∀ x, ∃ s ∈ S, ∀ s' ∈ S, dist s' x ≤ dist s x := fun x =>
    hS.exists_isMaxOn hn (continuous_id.dist continuous_const).continuousOn
  choose f hf h using this
  exact ⟨fun x => dist (f x) x, fun x => ⟨h x, f x, hf x, rfl⟩⟩

lemma exists_smallest [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) (hn : S.Nonempty) :
    ∃ c R, IsSmallest S c R := by
  obtain ⟨ρ, hρ⟩ := exists_rho hS hn
  have lip : ∀ x y, ρ x ≤ ρ y + dist x y := by
    intro x y
    obtain ⟨s, hs, e⟩ := (hρ x).2
    rw [← e]
    exact (dist_triangle s y x).trans (by rw [dist_comm y x]; linarith [(hρ y).1 s hs])
  have cont : Continuous ρ := (LipschitzWith.of_le_add lip).continuous
  obtain ⟨s₀, h₀⟩ := hn
  have lim : Filter.Tendsto ρ (Filter.cocompact E) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x => (hρ x).1 s₀ h₀) (tendsto_dist_left_cocompact_atTop s₀)
  obtain ⟨c, hc⟩ := cont.exists_forall_le lim
  refine ⟨c, ρ c, dist_nonneg.trans ((hρ c).1 s₀ h₀), (hρ c).1, fun c' R' _ h => ?_⟩
  obtain ⟨s, hs, e⟩ := (hρ c').2
  exact (hc c').trans (e ▸ h hs)

/-! ### Step 2 -/

/-- The identity: `x - s i = (x - c) - (s i - c)`, multiplied out, and the mixed terms vanish. -/
lemma identity {α : Type*} (I : Finset α) (t : α → ℝ) (s : α → E) {c : E} (h1 : ∑ i ∈ I, t i = 1)
    (hc : ∑ i ∈ I, t i • s i = c) (x : E) :
    ∑ i ∈ I, t i * dist x (s i) ^ 2 = dist x c ^ 2 + ∑ i ∈ I, t i * dist (s i) c ^ 2 := by
  have mixed : ∑ i ∈ I, t i * (2 * ⟪x - c, s i - c⟫) = 0 := by
    have : ∑ i ∈ I, t i • (s i - c) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, h1, hc, one_smul, sub_self]
    calc _ = 2 * ⟪x - c, ∑ i ∈ I, t i • (s i - c)⟫ := by
          rw [inner_sum, mul_sum]
          exact sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring
      _ = 0 := by rw [this, inner_zero_right, mul_zero]
  have term : ∀ i ∈ I, t i * dist x (s i) ^ 2 =
      t i * dist x c ^ 2 - t i * (2 * ⟪x - c, s i - c⟫) + t i * dist (s i) c ^ 2 := by
    intro i _
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right x (s i) c,
      norm_sub_sq_real (x - c)]
    ring
  rw [sum_congr rfl term, sum_add_distrib, sum_sub_distrib, mixed, ← sum_mul, h1]
  ring

/-- The identity for points at the distance `R` from `c`. -/
lemma identity_touching {α : Type*} (I : Finset α) (t : α → ℝ) (s : α → E) {c : E} {R : ℝ}
    (h1 : ∑ i ∈ I, t i = 1) (hc : ∑ i ∈ I, t i • s i = c) (hR : ∀ i ∈ I, dist (s i) c = R)
    (x : E) : ∑ i ∈ I, t i * dist x (s i) ^ 2 = dist x c ^ 2 + R ^ 2 := by
  rw [identity I t s h1 hc, sum_congr rfl fun i hi => by rw [hR i hi], ← sum_mul, h1, one_mul]

/-- From `x ≠ c` one of the touching points is farther away than `R`. -/
lemma farther {T : Set E} {c : E} {R : ℝ} (hT : ∀ s ∈ T, dist s c = R)
    (hc : c ∈ convexHull ℝ T) {x : E} (hx : x ≠ c) : ∃ s ∈ T, R < dist x s := by
  obtain ⟨α, _, t, s, ht, h1, hs, avg⟩ := mem_convexHull_iff_exists_fintype.1 hc
  by_contra hh
  push Not at hh
  have id := identity_touching univ t s h1 avg (fun i _ => hT _ (hs i)) x
  have : ∑ i, t i * dist x (s i) ^ 2 ≤ ∑ i, t i * R ^ 2 := sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hh _ (hs i)) 2) (ht i)
  rw [← sum_mul, h1, one_mul, id] at this
  have := pow_pos (dist_pos.2 hx) 2
  linarith

/-! ### Step 3 -/

omit [InnerProductSpace ℝ E] in
/-- If all points of a compact set have a distance less than `R` from `x`, then there is `R' < R`
such that they have a distance of at most `R'`. -/
lemma room {A : Set E} (hA : IsCompact A) {x : E} {R : ℝ} (h : ∀ s ∈ A, dist s x < R) :
    ∃ R' < R, ∀ s ∈ A, dist s x ≤ R' := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · exact ⟨R - 1, by linarith, by simp⟩
  · obtain ⟨ρ, hρ⟩ := exists_rho hA hn
    obtain ⟨s, hs, e⟩ := (hρ x).2
    exact ⟨ρ x, e ▸ h s hs, (hρ x).1⟩

omit [InnerProductSpace ℝ E] in
lemma touching_compact {S : Set E} (hS : IsCompact S) (c : E) (R : ℝ) :
    IsCompact (touching S c R) :=
  hS.inter_right (isClosed_eq (f := fun s => dist s c) (by fun_prop) continuous_const)

/-- If `c` is not in the hull of the touching points, then `S` lies in a smaller ball. -/
lemma shrink [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) (hn : S.Nonempty) {c : E}
    {R : ℝ} (hB : S ⊆ closedBall c R) (hc : c ∉ convexHull ℝ (touching S c R)) :
    ∃ c' R', 0 ≤ R' ∧ R' < R ∧ S ⊆ closedBall c' R' := by
  -- it is enough to find a centre from which all distances are less than `R`
  suffices ∃ c', ∀ s ∈ S, dist s c' < R by
    obtain ⟨c', h⟩ := this
    obtain ⟨R', h1, h2⟩ := room hS h
    obtain ⟨s, hs⟩ := hn
    exact ⟨c', R', dist_nonneg.trans (h2 s hs), h1, h2⟩
  rcases (touching S c R).eq_empty_or_nonempty with he | ne
  · refine ⟨c, fun s hs => (mem_closedBall.1 (hB hs)).lt_of_ne fun e => ?_⟩
    exact Set.eq_empty_iff_forall_notMem.1 he s ⟨hs, e⟩
  -- a unit vector `u` that points to the side of the touching points
  obtain ⟨v, hv, a, sep⟩ := (Convex.Separation.separation
    (CompactHull.compact_hull _ (touching_compact hS c R)).1.isClosed ne.convexHull
    (convex_convexHull ℝ _) c).1 hc
  have pv := norm_pos_iff.2 hv
  obtain ⟨u, hu, η, hη, side⟩ : ∃ u : E, ‖u‖ = 1 ∧ ∃ η > 0, ∀ s ∈ touching S c R,
      η ≤ ⟪u, s - c⟫ := by
    refine ⟨-(‖v‖⁻¹ • v), ?_, ‖v‖⁻¹ * (⟪v, c⟫ - a), ?_, fun s hs => ?_⟩
    · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pv.ne']
    · obtain ⟨s, hs⟩ := ne
      exact mul_pos (inv_pos.2 pv) (sub_pos.2 (sep s (subset_convexHull ℝ _ hs)).2)
    · rw [inner_neg_left, real_inner_smul_left, inner_sub_right, ← mul_neg]
      have := (sep s (subset_convexHull ℝ _ hs)).1
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 pv).le
  -- the points of `S'` are away from the boundary
  have hS' : IsCompact (S ∩ {s | ⟪u, s - c⟫ ≤ η / 2}) :=
    hS.inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨R', hR', far⟩ := room (x := c) (R := R) hS' (by
    rintro s ⟨hs, h⟩
    refine (mem_closedBall.1 (hB hs)).lt_of_ne fun e => ?_
    have h : ⟪u, s - c⟫ ≤ η / 2 := h
    linarith [side s ⟨hs, e⟩])
  obtain ⟨ε, ε0, hε⟩ := exists_between (lt_min hη (sub_pos.2 hR'))
  obtain ⟨ε1, ε2⟩ := lt_min_iff.1 hε
  refine ⟨c + ε • u, fun s hs => ?_⟩
  by_cases h : ⟪u, s - c⟫ ≤ η / 2
  · calc dist s (c + ε • u) ≤ dist s c + dist c (c + ε • u) := dist_triangle _ _ _
      _ = dist s c + ε := by
        rw [dist_self_add_right, norm_smul, hu, mul_one, Real.norm_of_nonneg ε0.le]
      _ ≤ R' + ε := by linarith [far s ⟨hs, h⟩]
      _ < R := by linarith
  · have hR : dist s c ≤ R := hB hs
    have R0 : 0 ≤ R := dist_nonneg.trans hR
    have sq : dist s (c + ε • u) ^ 2 = dist s c ^ 2 - 2 * ε * ⟪u, s - c⟫ + ε ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, ← sub_sub, norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm, norm_smul, hu, Real.norm_of_nonneg ε0.le]
      ring
    refine lt_of_pow_lt_pow_left₀ 2 R0 ?_
    rw [sq]
    nlinarith [pow_le_pow_left₀ dist_nonneg hR 2, mul_lt_mul_of_pos_left (not_le.1 h) ε0,
      mul_lt_mul_of_pos_left ε1 ε0]

/-! ### Step 4 -/

/-- If the centre is in the hull of the touching points, then every other ball that contains `S` and
has a radius of at most `R` has the same centre and the same radius. -/
lemma only_one {S : Set E} {c : E} {R : ℝ} (hc : c ∈ convexHull ℝ (touching S c R)) {c' : E}
    {R' : ℝ} (h' : S ⊆ closedBall c' R') (le : R' ≤ R) : c' = c ∧ R' = R := by
  have e : c' = c := by
    by_contra ne
    obtain ⟨s, hs, far⟩ := farther (fun s (hs : s ∈ touching S c R) => hs.2) hc ne
    have : dist s c' ≤ R' := h' hs.1
    rw [dist_comm] at this
    linarith
  obtain ⟨s, hs⟩ := convexHull_nonempty_iff.1 ⟨c, hc⟩
  refine ⟨e, le.antisymm ?_⟩
  have : dist s c' ≤ R' := h' hs.1
  rwa [e, hs.2] at this

/-- Part (b). -/
lemma smallest_iff [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) (hn : S.Nonempty) {c : E}
    {R : ℝ} (h0 : 0 ≤ R) (hB : S ⊆ closedBall c R) :
    IsSmallest S c R ↔ c ∈ convexHull ℝ (touching S c R) := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨c', R', h1, h2, h3⟩ := shrink hS hn hB hc
    exact absurd (h.2.2 c' R' h1 h3) (not_le.2 h2)
  · intro hc
    refine ⟨h0, hB, fun c' R' _ h' => ?_⟩
    by_contra lt
    exact lt (only_one hc h' (not_le.1 lt).le).2.ge

/-- Part (a). -/
lemma unique [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) (hn : S.Nonempty) {c c' : E}
    {R R' : ℝ} (h : IsSmallest S c R) (h' : IsSmallest S c' R') : c' = c ∧ R' = R :=
  only_one ((smallest_iff hS hn h.1 h.2.1).1 h) h'.2.1 (h'.2.2 c R h.1 h.2.1)

/-- Carathéodory's theorem with different points and positive weights. -/
lemma few_points [FiniteDimensional ℝ E] {T : Set E} {c : E} (hc : c ∈ convexHull ℝ T) :
    ∃ F : Finset E, (F : Set E) ⊆ T ∧ F.card ≤ finrank ℝ E + 1 ∧
      ∃ w : E → ℝ, (∀ s ∈ F, 0 < w s) ∧ ∑ s ∈ F, w s = 1 ∧ ∑ s ∈ F, w s • s = c := by
  classical
  obtain ⟨α, _, z, I, x, card, hz, hx, one, avg⟩ := (Convex.Hull.caratheodory E).1 T c hc
  have mem : c ∈ convexHull ℝ ((I.image z : Finset E) : Set E) := by
    rw [← avg]
    exact (convex_convexHull ℝ _).sum_mem hx one fun i hi =>
      subset_convexHull ℝ _ (mem_image_of_mem z hi)
  obtain ⟨w, w0, w1, w2⟩ := Finset.mem_convexHull'.1 mem
  have zero : ∀ s ∈ I.image z, s ∉ (I.image z).filter (fun s => 0 < w s) → w s = 0 :=
    fun s hs h => le_antisymm (not_lt.1 fun h' => h (mem_filter.2 ⟨hs, h'⟩)) (w0 s hs)
  refine ⟨(I.image z).filter fun s => 0 < w s, ?_,
    (card_le_card (filter_subset _ _)).trans (card_image_le.trans card), w,
    fun s hs => (mem_filter.1 hs).2, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_filter.1 hs).1
    exact hz i hi
  · rw [← w1]; exact sum_subset (filter_subset _ _) zero
  · rw [← w2]
    exact sum_subset (filter_subset _ _) fun s hs h => by rw [zero s hs h, zero_smul]

/-- **geo.helly.smallest-ball.proof.** For a compact, non-empty set `S`:
(a) there is one and only one closed ball with the smallest radius that contains `S`;
(b) a ball that contains `S` is the smallest if and only if its centre is in the hull of the points
of `S` on its boundary;
(c) a subset of at most `n + 1` points has the same smallest ball. -/
theorem smallest_ball [FiniteDimensional ℝ E] (S : Set E) (hS : IsCompact S) (hn : S.Nonempty) :
    (∃! B : E × ℝ, IsSmallest S B.1 B.2) ∧
    (∀ c R, 0 ≤ R → S ⊆ closedBall c R →
      (IsSmallest S c R ↔ c ∈ convexHull ℝ {s | s ∈ S ∧ dist s c = R})) ∧
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ F.Nonempty ∧ F.card ≤ finrank ℝ E + 1 ∧
      ∀ c R, IsSmallest (F : Set E) c R ↔ IsSmallest S c R := by
  obtain ⟨c, R, h⟩ := exists_smallest hS hn
  refine ⟨⟨(c, R), h, fun B hB => ?_⟩, fun c R => smallest_iff hS hn, ?_⟩
  · obtain ⟨h1, h2⟩ := unique hS hn h hB
    exact Prod.ext h1 h2
  · obtain ⟨F, hF, card, w, w0, w1, w2⟩ := few_points ((smallest_iff hS hn h.1 h.2.1).1 h)
    have hFS : (F : Set E) ⊆ S := fun s hs => (hF hs).1
    have ne : F.Nonempty := by
      rw [← ne_empty_iff_nonempty]; rintro rfl; simp at w1
    have hFc : IsSmallest (F : Set E) c R := by
      refine (smallest_iff F.finite_toSet.isCompact ne h.1 (hFS.trans h.2.1)).2 ?_
      have : touching (F : Set E) c R = F :=
        Set.Subset.antisymm (fun s hs => hs.1) fun s hs => ⟨hs, (hF hs).2⟩
      rw [this, ← w2]
      exact (convex_convexHull ℝ _).sum_mem (fun s hs => (w0 s hs).le) w1
        fun s hs => subset_convexHull ℝ _ hs
    refine ⟨F, hFS, ne, card, fun c' R' => ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := unique F.finite_toSet.isCompact ne hFc h'
      exact h
    · obtain ⟨rfl, rfl⟩ := unique hS hn h h'
      exact hFc

end Arche.Lessons.Next.N10Helly.SmallestBall
