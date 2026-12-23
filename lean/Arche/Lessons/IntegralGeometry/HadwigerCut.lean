import Arche.Lessons.IntegralGeometry.HadwigerValuations

/-!
# Hadwiger's theorem: segments, rectangles, parallelograms and triangles

Steps 3 and 4 of `geo.integral.hadwiger.proof` and the triangles of step 5. A continuous invariant
valuation that is `0` on points and segments adds up when a body is cut by a line. If it is `0` on
the unit square, it is `0` on rectangles, on parallelograms and on triangles.
-/

open MeasureTheory Set Real Metric Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Hadwiger

open Lines Body SharedA Perimeter Polygon

variable {K L : Set Plane} {x y : Plane} {Φ Ω : Set Plane → ℝ} {θ p r s t : ℝ}

/-! ### An additive function that is continuous is linear -/

/-- Additive functions of `s > 0` that are continuous along sequences are linear. -/
lemma linear_of_additive {f : ℝ → ℝ} (hadd : ∀ s t, 0 < s → 0 < t → f (s + t) = f s + f t)
    (hcont : ∀ (q : ℕ → ℝ) (s : ℝ), (∀ n, 0 < q n) → 0 < s → Tendsto q atTop (𝓝 s) →
      Tendsto (fun n => f (q n)) atTop (𝓝 (f s))) (hs : 0 < s) : f s = s * f 1 := by
  have hnat : ∀ (n : ℕ) (x : ℝ), 0 < x → f ((n + 1 : ℕ) * x) = (n + 1 : ℕ) * f x := by
    intro n x hx
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ((n + 1 + 1 : ℕ) : ℝ) * x = (n + 1 : ℕ) * x + x := by push_cast; ring
      rw [h1, hadd _ _ (by positivity) hx, ih]; push_cast; ring
  have hrat : ∀ m n : ℕ, 0 < m → f ((m : ℝ) / ((n : ℝ) + 1)) = (m : ℝ) / ((n : ℝ) + 1) * f 1 := by
    intro m n hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := hnat n (1 / ((n : ℝ) + 1)) (by positivity)
    have h2 := hnat k (1 / ((n : ℝ) + 1)) (by positivity)
    have h3 : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp
    rw [h3] at h1
    have h4 : ((k.succ : ℕ) : ℝ) / ((n : ℝ) + 1) = (k + 1 : ℕ) * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div]
    rw [h4, h2, h1]; push_cast; field_simp
  let q : ℕ → ℝ := fun n => (⌈s * ((n : ℝ) + 1)⌉₊ : ℝ) / ((n : ℝ) + 1)
  have hq0 : ∀ n : ℕ, 0 < ⌈s * ((n : ℝ) + 1)⌉₊ := fun n => by
    have : 0 < s * ((n : ℝ) + 1) := by positivity
    exact Nat.ceil_pos.2 this
  have hq : Tendsto q atTop (𝓝 s) := by
    have h1 := tendsto_nat_ceil_mul_div_atTop (R := ℝ) hs.le
    exact h1.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h1 := hcont q s (fun n => div_pos (by exact_mod_cast hq0 n) (by positivity)) hs hq
  have h2 : Tendsto (fun n => f (q n)) atTop (𝓝 (s * f 1)) := by
    have : (fun n => f (q n)) = fun n => q n * f 1 := by
      ext n; exact hrat _ n (hq0 n)
    rw [this]; exact hq.mul_const _
  exact tendsto_nhds_unique h1 h2

/-! ### Translations -/

lemma mem_translate (a : Plane) : x ∈ motion 0 a '' K ↔ x - a ∈ K := by
  have h0 : ∀ y : Plane, rot 0 y = y := fun y => by apply plane_ext <;> simp
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [motion, h0, add_sub_cancel_right]; exact hy
  · intro hx
    exact ⟨x - a, hx, by rw [motion, h0, sub_add_cancel]⟩

/-- Two nonempty bodies have at most the distance `r` if every point of one has a point of the
other within `r`. -/
lemma tendsto_dist_of_le {K : ℕ → Set Plane} {K₀ : Set Plane} {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (h1 : ∀ n, ∀ x ∈ K n, ∃ y ∈ K₀, dist x y ≤ d n)
    (h2 : ∀ n, ∀ x ∈ K₀, ∃ y ∈ K n, dist x y ≤ d n) (h0 : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => hausdorffDist (K n) K₀) atTop (𝓝 0) :=
  squeeze_zero (fun _ => hausdorffDist_nonneg)
    (fun n => hausdorffDist_le_of_mem_dist (hd n) (h1 n) (h2 n)) h0

lemma dist_le_of_coord {d : ℝ} (hd : 0 ≤ d) (h0 : |x 0 - y 0| ≤ d) (h1 : x 1 = y 1) :
    dist x y ≤ d := by
  rw [dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) hd).1 ?_
  rw [norm_sq]
  simp only [PiLp.sub_apply, h1, sub_self]
  rw [← sq_abs]
  have := pow_le_pow_left₀ (abs_nonneg _) h0 2
  linarith

/-! ### Step 3: points and segments -/

/-- The horizontal segment from `(0, 0)` to `(l, 0)`. -/
def seg (l : ℝ) : Set Plane := {x | 0 ≤ x 0 ∧ x 0 ≤ l ∧ x 1 = 0}

lemma isLinearMap_coord (i : Fin 2) : IsLinearMap ℝ fun x : Plane => x i :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma seg_eq (hl : 0 ≤ t) : seg t = segment ℝ 0 (t • u 0) := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases eq_or_lt_of_le hl with rfl | hl
    · have : x = 0 := plane_ext (le_antisymm h2 h1) h3
      rw [this]; exact left_mem_segment ℝ _ _
    · refine ⟨1 - x 0 / t, x 0 / t, ?_, by positivity, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hl]; exact h2
      · apply plane_ext
        · simp; field_simp
        · simp [h3]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hb1 : b ≤ 1 := by linarith
    refine ⟨by simp; positivity, by simp; nlinarith, by simp⟩

lemma isBody_seg (hl : 0 ≤ t) : IsBody (seg t) := by rw [seg_eq hl]; exact isBody_segment _ _
lemma seg_nonempty (hl : 0 ≤ t) : (seg t).Nonempty := ⟨0, by simp [seg, hl]⟩

/-- Every segment is the image of a horizontal one. -/
lemma segment_eq_motion (x y : Plane) :
    ∃ ψ a, segment ℝ x y = motion ψ a '' seg ‖y - x‖ := by
  obtain ⟨φ, hφ⟩ := exists_polar (y - x)
  refine ⟨φ, x, ?_⟩
  rw [seg_eq (norm_nonneg _), motion_segment, motion, motion, map_zero, zero_add, map_smul, rot_u,
    zero_add, ← hφ, sub_add_cancel]

/-- A valuation that is `0` on points is linear in the length on segments. -/
theorem seg_linear (hΦ : IsCIV Φ) (h0 : ∀ x, Φ {x} = 0) (hs : 0 < s) :
    Φ (seg s) = s * Φ (seg 1) := by
  refine linear_of_additive (f := fun s => Φ (seg s)) (fun s t hs ht => ?_)
    (fun q s hq hs hlim => ?_) hs
  · -- cut the segment at the point `(s, 0)`
    have hm : IsBody (motion 0 (s • u 0) '' seg t) := isBody_motion (isBody_seg ht.le) _ _
    have hU : seg (s + t) = seg s ∪ motion 0 (s • u 0) '' seg t := by
      ext x
      rw [mem_union, mem_translate]
      simp only [seg, mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, u_zero, u_one, cos_zero,
        sin_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases le_total (x 0) s with h | h
        · exact Or.inl ⟨h1, h, h3⟩
        · exact Or.inr ⟨by linarith, by linarith, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by linarith, by linarith, h3⟩
    have hI : seg s ∩ motion 0 (s • u 0) '' seg t = {s • u 0} := by
      ext x
      rw [mem_inter_iff, mem_translate]
      simp only [seg, mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, u_zero, u_one, cos_zero,
        sin_zero, smul_eq_mul, mul_one, mul_zero, sub_zero, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
        exact plane_ext (by simp; linarith) (by simpa using h3)
      · rintro rfl
        simp [hs.le, ht.le]
    have := hΦ.val.union _ _ (isBody_seg hs.le) hm (hU ▸ isBody_seg (by positivity))
    rw [← hU, hI, h0, add_zero, hΦ.inv _ (isBody_seg ht.le)] at this
    exact this
  · refine hΦ.cont _ _ (fun n => isBody_seg (hq n).le) (isBody_seg hs.le)
      (fun n => seg_nonempty (hq n).le) (seg_nonempty hs.le) ?_
    refine tendsto_dist_of_le (d := fun n => |q n - s|) (fun n => abs_nonneg _) ?_ ?_ ?_
    · rintro n x ⟨h1, h2, h3⟩
      refine ⟨!₂[min (x 0) s, 0], ⟨le_min h1 hs.le, min_le_right _ _, rfl⟩,
        dist_le_of_coord (abs_nonneg _) ?_ h3⟩
      change |x 0 - min (x 0) s| ≤ _
      rcases le_total (x 0) s with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right h]; exact abs_le_abs (by linarith) (by linarith)
    · rintro n x ⟨h1, h2, h3⟩
      refine ⟨!₂[min (x 0) (q n), 0], ⟨le_min h1 (hq n).le, min_le_right _ _, rfl⟩,
        dist_le_of_coord (abs_nonneg _) ?_ h3⟩
      change |x 0 - min (x 0) (q n)| ≤ _
      rcases le_total (x 0) (q n) with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right h, abs_sub_comm (q n)]; exact abs_le_abs (by linarith) (by linarith)
    · have := (hlim.sub_const s).abs
      simpa using this

/-- Step 3: there are `a` and `b` such that `Φ - a χ - b P` is `0` on all points and segments. -/
theorem exists_correction (hΦ : IsCIV Φ) :
    ∃ a b : ℝ, IsCIV (fun K => Φ K - a * χ K - b * P K) ∧
      ∀ x y : Plane, Φ (segment ℝ x y) - a * χ (segment ℝ x y) - b * P (segment ℝ x y) = 0 := by
  set a := Φ {0}
  have hpt : ∀ x, Φ {x} = a := fun x => by
    have := hΦ.inv {0} (isBody_singleton 0) 0 x
    rwa [image_singleton, motion, map_zero, zero_add] at this
  have h1 : IsCIV fun K => Φ K - a * χ K := hΦ.sub_mul isCIV_χ a
  have h10 : ∀ x : Plane, Φ {x} - a * χ {x} = 0 := fun x => by
    rw [hpt, χ_of_nonempty (singleton_nonempty x)]; ring
  set b := (Φ (seg 1) - a * χ (seg 1)) / 2 with hb
  refine ⟨a, b, h1.sub_mul isCIV_P b, fun x y => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [segment_same, h10, P_singleton]; ring
  obtain ⟨ψ, c, he⟩ := segment_eq_motion x y
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)
  have h2 : Φ (segment ℝ x y) - a * χ (segment ℝ x y) =
      ‖y - x‖ * (Φ (seg 1) - a * χ (seg 1)) := by
    rw [he]
    exact (h1.inv _ (isBody_seg (norm_nonneg _)) ψ c).trans (seg_linear h1 h10 hpos)
  rw [h2, P_segment, dist_comm, dist_eq_norm, hb]; ring

/-- The bodies on which the remaining valuation is known to vanish at the start. -/
structure IsSimple (Ω : Set Plane → ℝ) : Prop where
  civ : IsCIV Ω
  segment : ∀ x y, Ω (segment ℝ x y) = 0

/-- A cut by a line: the two parts have a point, a segment or nothing in common. -/
theorem IsSimple.cut (hΩ : IsSimple Ω) {K' K'' : Set Plane} (hK : IsBody K) (hK' : IsBody K')
    (hK'' : IsBody K'') (hU : K' ∪ K'' = K) (hI : K' ∩ K'' ⊆ lineSet θ p) :
    Ω K = Ω K' + Ω K'' := by
  have h1 := hΩ.civ.val.union K' K'' hK' hK'' (hU ▸ hK)
  have h2 : Ω (K' ∩ K'') = 0 := by
    rcases (K' ∩ K'').eq_empty_or_nonempty with h | h
    · rw [h, hΩ.civ.val.empty]
    · obtain ⟨a, -, b, -, he, -⟩ := eq_segment_of_subset_line (hK'.inter hK'') h hI
      rw [he, hΩ.segment]
  rw [hU, h2, add_zero] at h1
  exact h1

/-! ### Step 4: rectangles and parallelograms -/

/-- The parallelogram with the corners `(0,0)`, `(s,0)`, `(r,t)`, `(r+s,t)`. -/
def pgram (s t r : ℝ) : Set Plane :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ t ∧ 0 ≤ t * x 0 - r * x 1 ∧ t * x 0 - r * x 1 ≤ s * t}

/-- The rectangle `[a, b] × [0, t]`. -/
def rect (a b t : ℝ) : Set Plane := {x | a ≤ x 0 ∧ x 0 ≤ b ∧ 0 ≤ x 1 ∧ x 1 ≤ t}

lemma continuous_coord (i : Fin 2) : Continuous fun x : Plane => x i := by fun_prop

/-- A closed and bounded set that is cut out by linear inequalities is a body. -/
lemma isBody_of (R : ℝ) (hc : IsClosed K) (hv : Convex ℝ K) (hb : ∀ x ∈ K, |x 0| ≤ R ∧ |x 1| ≤ R) :
    IsBody K := by
  refine ⟨Metric.isCompact_of_isClosed_isBounded hc ?_, hv⟩
  refine isBounded_iff_forall_norm_le.2 ⟨R + R, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hb x hx
  have hR : 0 ≤ R := (abs_nonneg _).trans h1
  refine (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 ?_
  rw [norm_sq, ← sq_abs (x 0), ← sq_abs (x 1)]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

lemma isClosed_ineq (a b c : ℝ) : IsClosed {x : Plane | a * x 0 + b * x 1 ≤ c} :=
  isClosed_le (by fun_prop) continuous_const

lemma convex_ineq (a b c : ℝ) : Convex ℝ {x : Plane | a * x 0 + b * x 1 ≤ c} :=
  convex_halfSpace_le (f := fun x : Plane => a * x 0 + b * x 1)
    ⟨fun x y => by simp; ring, fun k x => by simp; ring⟩ c

lemma isBody_rect (a b t : ℝ) : IsBody (rect a b t) := by
  have he : rect a b t = {x | (-1) * x 0 + 0 * x 1 ≤ -a} ∩ {x | 1 * x 0 + 0 * x 1 ≤ b} ∩
      ({x | 0 * x 0 + (-1) * x 1 ≤ 0} ∩ {x | 0 * x 0 + 1 * x 1 ≤ t}) := by
    ext x
    simp only [rect, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine isBody_of (|a| + |b| + |t|) ?_ ?_ ?_
  · rw [he]
    exact ((isClosed_ineq _ _ _).inter (isClosed_ineq _ _ _)).inter
      ((isClosed_ineq _ _ _).inter (isClosed_ineq _ _ _))
  · rw [he]
    exact ((convex_ineq _ _ _).inter (convex_ineq _ _ _)).inter
      ((convex_ineq _ _ _).inter (convex_ineq _ _ _))
  · rintro x ⟨h1, h2, h3, h4⟩
    have := neg_abs_le a; have := le_abs_self b; have := le_abs_self t
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg t
    constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma isBody_pgram (ht : 0 < t) : IsBody (pgram s t r) := by
  have he : pgram s t r = {x | 0 * x 0 + (-1) * x 1 ≤ 0} ∩ {x | 0 * x 0 + 1 * x 1 ≤ t} ∩
      ({x | (-t) * x 0 + r * x 1 ≤ 0} ∩ {x | t * x 0 + (-r) * x 1 ≤ s * t}) := by
    ext x
    simp only [pgram, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine isBody_of (|r| + |s| + t) ?_ ?_ ?_
  · rw [he]
    exact ((isClosed_ineq _ _ _).inter (isClosed_ineq _ _ _)).inter
      ((isClosed_ineq _ _ _).inter (isClosed_ineq _ _ _))
  · rw [he]
    exact ((convex_ineq _ _ _).inter (convex_ineq _ _ _)).inter
      ((convex_ineq _ _ _).inter (convex_ineq _ _ _))
  · rintro x ⟨h1, h2, h3, h4⟩
    have h5 := neg_abs_le r; have h6 := le_abs_self r; have h7 := le_abs_self s
    have h8 := abs_nonneg r; have h9 := abs_nonneg s
    have h10 : r * x 1 ≤ |r| * t := by nlinarith
    have h11 : -(|r| * t) ≤ r * x 1 := by nlinarith
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · have : -(|r| + |s| + t) * t ≤ x 0 * t := by nlinarith
      exact le_of_mul_le_mul_right this ht
    · have : x 0 * t ≤ (|r| + |s| + t) * t := by nlinarith
      exact le_of_mul_le_mul_right this ht

lemma lineSet_vertical (p : ℝ) : lineSet 0 p = {x | x 0 = p} := by
  ext x; simp [inner_u]

lemma rect_translate (a b t c : ℝ) :
    motion 0 (c • u 0) '' rect a b t = rect (a + c) (b + c) t := by
  ext x
  rw [mem_translate]
  simp only [rect, mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, u_zero, u_one, cos_zero,
    sin_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩

/-- A quarter turn exchanges the sides of a rectangle. -/
lemma rect_turn (s t : ℝ) : motion (π / 2) (t • u 0) '' rect 0 s t = rect 0 t s := by
  ext x
  constructor
  · rintro ⟨y, ⟨h1, h2, h3, h4⟩, rfl⟩
    simp only [rect, mem_ofPred_eq, motion, PiLp.add_apply, rot_zero, rot_one, cos_pi_div_two,
      sin_pi_div_two, PiLp.smul_apply, u_zero, u_one, cos_zero, sin_zero, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨!₂[x 1, t - x 0], ⟨h3, h4, ?_, ?_⟩, ?_⟩
    · change 0 ≤ t - x 0; linarith
    · change t - x 0 ≤ t; linarith
    · apply plane_ext <;> simp [motion]

/-- The value on a rectangle is linear in the first side. -/
lemma rect_linear (hΩ : IsSimple Ω) (hs : 0 < s) (ht : 0 < t) :
    Ω (rect 0 s t) = s * Ω (rect 0 1 t) := by
  refine linear_of_additive (f := fun s => Ω (rect 0 s t)) (fun s s' hs hs' => ?_)
    (fun q s hq hs hlim => ?_) hs
  · have h1 : rect 0 s t ∪ rect s (s + s') t = rect 0 (s + s') t := by
      ext x
      simp only [rect, mem_union, mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> exact ⟨by linarith, by linarith, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        rcases le_total (x 0) s with h | h
        · exact Or.inl ⟨h1, h, h3, h4⟩
        · exact Or.inr ⟨h, h2, h3, h4⟩
    have h2 : rect 0 s t ∩ rect s (s + s') t ⊆ lineSet 0 s := by
      rw [lineSet_vertical]
      rintro x ⟨h1, h2⟩
      exact le_antisymm h1.2.1 h2.1
    have h3 := hΩ.cut (isBody_rect _ _ _) (isBody_rect _ _ _) (isBody_rect _ _ _) h1 h2
    have h4 := hΩ.civ.inv _ (isBody_rect 0 s' t) 0 (s • u 0)
    rw [rect_translate, zero_add, add_comm s'] at h4
    rw [h3, h4]
  · have hne : ∀ s, 0 < s → (rect 0 s t).Nonempty := fun s hs =>
      ⟨0, by simp [rect, hs.le, ht.le]⟩
    refine hΩ.civ.cont _ _ (fun n => isBody_rect _ _ _) (isBody_rect _ _ _)
      (fun n => hne _ (hq n)) (hne _ hs) ?_
    refine tendsto_dist_of_le (d := fun n => |q n - s|) (fun n => abs_nonneg _) ?_ ?_ ?_
    · rintro n x ⟨h1, h2, h3, h4⟩
      refine ⟨!₂[min (x 0) s, x 1], ⟨le_min h1 hs.le, min_le_right _ _, h3, h4⟩,
        dist_le_of_coord (abs_nonneg _) ?_ rfl⟩
      change |x 0 - min (x 0) s| ≤ _
      rcases le_total (x 0) s with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right h]; exact abs_le_abs (by linarith) (by linarith)
    · rintro n x ⟨h1, h2, h3, h4⟩
      refine ⟨!₂[min (x 0) (q n), x 1], ⟨le_min h1 (hq n).le, min_le_right _ _, h3, h4⟩,
        dist_le_of_coord (abs_nonneg _) ?_ rfl⟩
      change |x 0 - min (x 0) (q n)| ≤ _
      rcases le_total (x 0) (q n) with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right h, abs_sub_comm (q n)]; exact abs_le_abs (by linarith) (by linarith)
    · have := (hlim.sub_const s).abs
      simpa using this

/-- `Ω` is `0` on all rectangles, if it is `0` on the unit square. -/
theorem rect_zero (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0) (hs : 0 < s) (ht : 0 < t) :
    Ω (rect 0 s t) = 0 := by
  have hsym : ∀ s t, Ω (rect 0 s t) = Ω (rect 0 t s) := fun s t => by
    rw [← rect_turn s t, hΩ.civ.inv _ (isBody_rect 0 s t)]
  rw [rect_linear hΩ hs ht, hsym, rect_linear hΩ ht one_pos, h1]; ring

/-- `Ω` is `0` on all parallelograms with a horizontal side that is not shorter than the other. -/
theorem pgram_zero (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0) (hs : 0 < s) (ht : 0 < t)
    (hr : |r| < s) : Ω (pgram s t r) = 0 := by
  have hP : IsBody (pgram s t r) := isBody_pgram ht
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  -- the half-planes on both sides of a vertical line
  have hle : ∀ c : ℝ, IsBody (pgram s t r ∩ {x | x 0 ≤ c}) := fun c => by
    have : {x : Plane | x 0 ≤ c} = {x | 1 * x 0 + 0 * x 1 ≤ c} := by ext x; simp
    rw [this]
    exact ⟨hP.1.inter_right (isClosed_ineq _ _ _), hP.2.inter (convex_ineq _ _ _)⟩
  have hge : ∀ c : ℝ, IsBody (pgram s t r ∩ {x | c ≤ x 0}) := fun c => by
    have : {x : Plane | c ≤ x 0} = {x | (-1) * x 0 + 0 * x 1 ≤ -c} := by ext x; simp
    rw [this]
    exact ⟨hP.1.inter_right (isClosed_ineq _ _ _), hP.2.inter (convex_ineq _ _ _)⟩
  have hU : ∀ c : ℝ, pgram s t r ∩ {x | x 0 ≤ c} ∪ pgram s t r ∩ {x | c ≤ x 0} = pgram s t r := by
    intro c
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun x _ => le_total (x 0) c
  have hcut : ∀ c : ℝ, Ω (pgram s t r) =
      Ω (pgram s t r ∩ {x | x 0 ≤ c}) + Ω (pgram s t r ∩ {x | c ≤ x 0}) := fun c =>
    hΩ.cut (θ := 0) (p := c) hP (hle c) (hge c) (hU c) (by
      rw [lineSet_vertical]
      rintro x ⟨h1, h2⟩
      exact le_antisymm h1.2 h2.2)
  -- move the left part by `(s, 0)`; with the right part it forms the rectangle over `[c, c + s]`
  have hmain : ∀ c : ℝ, (∀ x, (x - s • u 0 ∈ pgram s t r ∩ {x | x 0 ≤ c} ∨
        x ∈ pgram s t r ∩ {x | c ≤ x 0}) ↔ x ∈ rect c (c + s) t) →
      (∀ x, x - s • u 0 ∈ pgram s t r ∩ {x | x 0 ≤ c} → x ∈ pgram s t r ∩ {x | c ≤ x 0} →
        t * x 0 - r * x 1 = s * t) → Ω (pgram s t r) = 0 := by
    intro c h2 h3
    have hu : motion 0 (s • u 0) '' (pgram s t r ∩ {x | x 0 ≤ c}) ∪
        pgram s t r ∩ {x | c ≤ x 0} = rect c (c + s) t := by
      ext x; rw [mem_union, mem_translate]; exact h2 x
    -- the common points lie on the line `t x - r y = s t`
    obtain ⟨φ, hφ⟩ := exists_polar !₂[t, -r]
    have hn : ‖(!₂[t, -r] : Plane)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; intro h
      have := congrArg (fun x : Plane => x 0) h
      simp at this; exact ht.ne' this
    have hi : motion 0 (s • u 0) '' (pgram s t r ∩ {x | x 0 ≤ c}) ∩
        (pgram s t r ∩ {x | c ≤ x 0}) ⊆ lineSet φ (s * t / ‖(!₂[t, -r] : Plane)‖) := by
      rintro x ⟨hx1, hx2⟩
      rw [mem_translate] at hx1
      have h4 := h3 x hx1 hx2
      rw [mem_lineSet, eq_div_iff hn, mul_comm, ← real_inner_smul_right, ← hφ, inner_eq, ← h4]
      simp; ring
    have h4 := hΩ.cut (isBody_rect c (c + s) t) (isBody_motion (hle c) 0 (s • u 0)) (hge c) hu hi
    rw [hΩ.civ.inv _ (hle c), ← hcut c] at h4
    rw [← h4]
    have h5 := hΩ.civ.inv _ (isBody_rect 0 s t) 0 (c • u 0)
    rw [rect_translate, zero_add, add_comm s] at h5
    rw [h5, rect_zero hΩ h1 hs ht]
  rcases le_total 0 r with h0 | h0
  · apply hmain r
    · intro x
      simp only [pgram, rect, mem_ofPred_eq, mem_inter_iff, PiLp.sub_apply, PiLp.smul_apply,
        u_zero, u_one, cos_zero, sin_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
      constructor
      · rintro (⟨⟨h1, h2, h3, h4⟩, h5⟩ | ⟨⟨h1, h2, h3, h4⟩, h5⟩)
        · refine ⟨?_, by linarith, h1, h2⟩
          have : r * t ≤ x 0 * t := by nlinarith [mul_nonneg h0 h1]
          exact le_of_mul_le_mul_right this ht
        · refine ⟨h5, ?_, h1, h2⟩
          have : x 0 * t ≤ (r + s) * t := by nlinarith [mul_le_mul_of_nonneg_left h2 h0]
          exact le_of_mul_le_mul_right this ht
      · rintro ⟨h1, h2, h3, h4⟩
        have h6 := mul_le_mul_of_nonneg_left h4 h0
        have h7 := mul_le_mul_of_nonneg_left h1 ht.le
        have h8 := mul_le_mul_of_nonneg_left h2 ht.le
        have h9 := mul_nonneg h0 h3
        have h10 := mul_le_mul_of_nonneg_left hr2.le ht.le
        rcases le_total (t * x 0 - r * x 1) (s * t) with h | h
        · exact Or.inr ⟨⟨h3, h4, by linarith, h⟩, h1⟩
        · exact Or.inl ⟨⟨h3, h4, by linarith, by linarith⟩, by linarith⟩
    · intro x hx1 hx2
      simp only [pgram, mem_ofPred_eq, mem_inter_iff, PiLp.sub_apply, PiLp.smul_apply,
        u_zero, u_one, cos_zero, sin_zero, smul_eq_mul, mul_one, mul_zero, sub_zero] at hx1 hx2
      linarith [hx1.1.2.2.1, hx2.1.2.2.2]
  · apply hmain 0
    · intro x
      simp only [pgram, rect, mem_ofPred_eq, mem_inter_iff, PiLp.sub_apply, PiLp.smul_apply,
        u_zero, u_one, cos_zero, sin_zero, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_add]
      constructor
      · rintro (⟨⟨h1, h2, h3, h4⟩, h5⟩ | ⟨⟨h1, h2, h3, h4⟩, h5⟩)
        · refine ⟨?_, by linarith, h1, h2⟩
          have : 0 * t ≤ x 0 * t := by nlinarith [mul_le_mul_of_nonpos_left h2 h0]
          exact le_of_mul_le_mul_right this ht
        · refine ⟨h5, ?_, h1, h2⟩
          have : x 0 * t ≤ s * t := by nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 h1]
          exact le_of_mul_le_mul_right this ht
      · rintro ⟨h1, h2, h3, h4⟩
        have h6 := mul_le_mul_of_nonpos_left h4 h0
        have h7 := mul_nonneg ht.le h1
        have h8 := mul_le_mul_of_nonneg_left h2 ht.le
        have h9 := mul_nonpos_of_nonpos_of_nonneg h0 h3
        have h10 : -(s * t) < r * t := by nlinarith
        rcases le_total (t * x 0 - r * x 1) (s * t) with h | h
        · exact Or.inr ⟨⟨h3, h4, by linarith, h⟩, h1⟩
        · exact Or.inl ⟨⟨h3, h4, by linarith, by linarith⟩, by linarith⟩
    · intro x hx1 hx2
      simp only [pgram, mem_ofPred_eq, mem_inter_iff, PiLp.sub_apply, PiLp.smul_apply,
        u_zero, u_one, cos_zero, sin_zero, smul_eq_mul, mul_one, mul_zero, sub_zero] at hx1 hx2
      linarith [hx1.1.2.2.1, hx2.1.2.2.2]

/-! ### Step 5: triangles -/

/-- A convex set contains the combinations of three of its points. -/
lemma three_mem {C : Set Plane} (hC : Convex ℝ C) {a b c : Plane} (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ C) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    α • a + β • b + γ • c ∈ C := by
  have := hC.sum_mem (t := Finset.univ) (w := ![α, β, γ]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> assumption) (by simp [Fin.sum_univ_three, h])
    (by intro i _; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_three] using this

/-- The triangle with the corners `(0,0)`, `(s,0)`, `(r,t)`. -/
def tri (s t r : ℝ) : Set Plane :=
  {x | 0 ≤ x 1 ∧ 0 ≤ t * x 0 - r * x 1 ∧ t * x 0 - r * x 1 + s * x 1 ≤ s * t}

lemma tri_eq (hs : 0 < s) (ht : 0 < t) :
    tri s t r = convexHull ℝ {0, s • u 0, !₂[r, t]} := by
  apply Subset.antisymm
  · rintro x ⟨h1, h2, h3⟩
    have hst : 0 < s * t := by positivity
    have hsum : (1 - (t * x 0 - r * x 1) / (s * t) - x 1 / t) + (t * x 0 - r * x 1) / (s * t) +
      x 1 / t = 1 := by ring
    have h0 : 0 ≤ 1 - (t * x 0 - r * x 1) / (s * t) - x 1 / t := by
      have : (t * x 0 - r * x 1) / (s * t) + x 1 / t = (t * x 0 - r * x 1 + s * x 1) / (s * t) := by
        field_simp
      have h4 : (t * x 0 - r * x 1 + s * x 1) / (s * t) ≤ 1 := (div_le_one hst).2 h3
      linarith
    have hx : x = (1 - (t * x 0 - r * x 1) / (s * t) - x 1 / t) • (0 : Plane) +
        ((t * x 0 - r * x 1) / (s * t)) • (s • u 0) + (x 1 / t) • !₂[r, t] := by
      apply plane_ext
      · simp; field_simp; ring
      · simp; field_simp
    rw [hx]
    have hc := convex_convexHull ℝ ({0, s • u 0, !₂[r, t]} : Set Plane)
    exact three_mem hc (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) h0
      (div_nonneg h2 hst.le) (div_nonneg h1 ht.le) hsum
  · have he : tri s t r = {x | 0 * x 0 + (-1) * x 1 ≤ 0} ∩
        ({x | (-t) * x 0 + r * x 1 ≤ 0} ∩ {x | t * x 0 + (s - r) * x 1 ≤ s * t}) := by
      ext x
      simp only [tri, mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
      · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    refine convexHull_min ?_ ?_
    · have := mul_pos hs ht
      rintro x (rfl | rfl | rfl)
      · simp [tri, this.le]
      · simp [tri]; constructor <;> nlinarith
      · simp only [tri, mem_ofPred_eq, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨ht.le, ?_, ?_⟩ <;> nlinarith
    · rw [he]
      exact (convex_ineq _ _ _).inter ((convex_ineq _ _ _).inter (convex_ineq _ _ _))

/-- `Ω` is `0` on a triangle: with its image under a half turn it forms a parallelogram. -/
theorem tri_zero (hΩ : IsSimple Ω) (h1 : Ω (rect 0 1 1) = 0) (hs : 0 < s) (ht : 0 < t)
    (hr : |r| < s) : Ω (tri s t r) = 0 := by
  have hT : IsBody (tri s t r) := by rw [tri_eq hs ht]; exact isBody_convexHull (by simp)
  -- the half turn around the midpoint of the side from `(s,0)` to `(r,t)`
  have hmem : ∀ x : Plane, x ∈ motion π !₂[r + s, t] '' tri s t r ↔
      x 1 ≤ t ∧ t * x 0 - r * x 1 ≤ s * t ∧ s * t ≤ t * x 0 - r * x 1 + s * x 1 := by
    intro x
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      simp only [motion, PiLp.add_apply, rot_zero, rot_one, cos_pi, sin_pi, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨!₂[r + s - x 0, t - x 1], ⟨?_, ?_, ?_⟩, ?_⟩
      · change 0 ≤ t - x 1; linarith
      · change 0 ≤ t * (r + s - x 0) - r * (t - x 1); nlinarith
      · change t * (r + s - x 0) - r * (t - x 1) + s * (t - x 1) ≤ s * t; nlinarith
      · apply plane_ext <;> simp [motion]
  have hU : tri s t r ∪ motion π !₂[r + s, t] '' tri s t r = pgram s t r := by
    ext x
    rw [mem_union, hmem]
    simp only [tri, pgram, mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨h1, ?_, h2, by nlinarith⟩
        exact le_of_mul_le_mul_left (by linarith) hs
      · refine ⟨?_, h1, by nlinarith, h2⟩
        exact le_of_mul_le_mul_left (by linarith) hs
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (t * x 0 - r * x 1 + s * x 1) (s * t) with h | h
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨h2, h4, h⟩
  obtain ⟨φ, hφ⟩ := exists_polar !₂[t, s - r]
  have hn : ‖(!₂[t, s - r] : Plane)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h
    have := congrArg (fun x : Plane => x 0) h
    simp at this; exact ht.ne' this
  have hI : tri s t r ∩ motion π !₂[r + s, t] '' tri s t r ⊆
      lineSet φ (s * t / ‖(!₂[t, s - r] : Plane)‖) := by
    rintro x ⟨hx1, hx2⟩
    rw [hmem] at hx2
    have h4 : t * x 0 - r * x 1 + s * x 1 = s * t := le_antisymm hx1.2.2 hx2.2.2
    rw [mem_lineSet, eq_div_iff hn, mul_comm, ← real_inner_smul_right, ← hφ, inner_eq, ← h4]
    simp; ring
  have h2 := hΩ.cut (isBody_pgram ht) hT (isBody_motion hT π _) hU hI
  rw [hΩ.civ.inv _ hT, pgram_zero hΩ h1 hs ht hr] at h2
  linarith

end Arche.Lessons.IntegralGeometry.Hadwiger
