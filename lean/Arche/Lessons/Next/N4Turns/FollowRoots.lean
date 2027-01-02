import Mathlib
import Arche.Lessons.CompactSpaces.HeineCantor

/-!
`top.turns.follow-roots.proof`: the three roots of `z³ - 3z = w` stay apart on a compact set of
parameters that avoids `2` and `-2`, and they can be followed along a path and over the square in
exactly one way.
-/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Turns.FollowRoots

/-- The space `X`: the plane without the two points `2` and `-2`. -/
abbrev X := {w : ℂ // w ≠ 2 ∧ w ≠ -2}

/-- The left side of the equation `z³ - 3z = w`. -/
def cub (z : ℂ) : ℂ := z ^ 3 - 3 * z

@[fun_prop] lemma continuous_cub : Continuous cub := by unfold cub; fun_prop

/-! ### Step 1 -/

/-- The three roots for a number `w`, each as often as it occurs. -/
lemma three_roots (w : ℂ) : ∃ z₁ z₂ z₃ : ℂ, ∀ z,
    (z - z₁) * (z - z₂) * (z - z₃) = z ^ 3 - 3 * z - w := by
  -- the fundamental theorem of algebra gives one root `x`
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X - Polynomial.C w : Polynomial ℂ) (by
      have : (Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X - Polynomial.C w :
        Polynomial ℂ).degree = 3 := by compute_degree!
      rw [this]; norm_num)
  have h1 : x ^ 3 - 3 * x - w = 0 := by simpa using hx
  -- the other two are the roots of `z² + xz + x² - 3`
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (12 - 3 * x ^ 2) (n := 2) (by norm_num)
  refine ⟨x, (-x + s) / 2, (-x - s) / 2, fun z => ?_⟩
  linear_combination (-(z - x) / 4) * hs - h1

/-- The product of the squares of the differences of the roots. -/
lemma discriminant {w z₁ z₂ z₃ : ℂ}
    (h : ∀ z, (z - z₁) * (z - z₂) * (z - z₃) = z ^ 3 - 3 * z - w) :
    (z₁ - z₂) ^ 2 * (z₂ - z₃) ^ 2 * (z₃ - z₁) ^ 2 = 27 * (4 - w ^ 2) := by
  have s1 : z₁ + z₂ + z₃ = 0 := by linear_combination h 0 - h 1 / 2 - h (-1) / 2
  have s2 : z₁ * z₂ + z₂ * z₃ + z₃ * z₁ = -3 := by linear_combination h 1 / 2 - h (-1) / 2
  -- the difference of the other two roots besides `x`
  have pair {x y z : ℂ} (t1 : x + y + z = 0) (t2 : x * y + y * z + z * x = -3) :
      (y - z) ^ 2 = 3 * (2 - x) * (2 + x) := by
    linear_combination (y + z - x) * t1 - 4 * (t2 - x * t1)
  have d1 := pair s1 s2
  have d2 := pair (x := z₂) (y := z₃) (z := z₁) (by linear_combination s1)
    (by linear_combination s2)
  have d3 := pair (x := z₃) (y := z₁) (z := z₂) (by linear_combination s1)
    (by linear_combination s2)
  -- put `2` and `-2` for `z`
  have m : (2 - z₁) * (2 - z₂) * (2 - z₃) = 2 - w := by linear_combination h 2
  have q : (2 + z₁) * (2 + z₂) * (2 + z₃) = 2 + w := by linear_combination -h (-2)
  rw [d1, d2, d3]
  linear_combination 27 * ((2 + z₁) * (2 + z₂) * (2 + z₃)) * m + 27 * (2 - w) * q

/-- The number `27(4 - w²)` is not `0` for `w ≠ 2, -2`. -/
lemma discriminant_ne {w : ℂ} (h2 : w ≠ 2) (h2' : w ≠ -2) : 27 * (4 - w ^ 2) ≠ 0 := by
  refine mul_ne_zero (by norm_num) fun h => ?_
  have : (w - 2) * (w + 2) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h | h
  · exact h2 (sub_eq_zero.mp h)
  · exact h2' (eq_neg_of_add_eq_zero_left h)

/-- Part (a): for `w ≠ 2, -2` the equation has three different roots. -/
lemma three_different {w : ℂ} (h2 : w ≠ 2) (h2' : w ≠ -2) : {z : ℂ | cub z = w}.ncard = 3 := by
  obtain ⟨z₁, z₂, z₃, h⟩ := three_roots w
  have d := discriminant_ne h2 h2'
  rw [← discriminant h] at d
  refine Set.ncard_eq_three.mpr ⟨z₁, z₂, z₃, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp at d
  · rintro rfl; simp at d
  · rintro rfl; simp at d
  · ext z
    change cub z = w ↔ z = z₁ ∨ z = z₂ ∨ z = z₃
    rw [← sub_eq_zero, show cub z - w = _ from (h z).symm]
    simp [sub_eq_zero, or_assoc]

/-- The roots are bounded: `|z| ≥ 2` gives `|w| ≥ |z|`. -/
lemma bounded {w z : ℂ} (h : cub z = w) : ‖z‖ ≤ max 2 ‖w‖ := by
  rcases le_total ‖z‖ 2 with h2 | h2
  · exact h2.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 1 ≤ ‖z ^ 2 - 3‖ := by
    have := norm_sub_norm_le (z ^ 2) 3
    rw [norm_pow] at this
    norm_num at this
    nlinarith
  rw [← h, show cub z = z * (z ^ 2 - 3) by unfold cub; ring, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h1

/-- A lower bound for one of three distances, from the product of the squares. -/
lemma one_pair {μ B x y t : ℝ} (hB : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hyB : y ≤ 2 * B) (htB : t ≤ 2 * B) (h : μ ≤ x ^ 2 * y ^ 2 * t ^ 2) :
    √(μ / (2 * B) ^ 4) ≤ x := by
  refine Real.sqrt_le_iff.mpr ⟨hx, (div_le_iff₀ (by positivity)).mpr (h.trans ?_)⟩
  have a : y ^ 2 ≤ (2 * B) ^ 2 := by gcongr
  have b : t ^ 2 ≤ (2 * B) ^ 2 := by gcongr
  calc x ^ 2 * y ^ 2 * t ^ 2 ≤ x ^ 2 * (2 * B) ^ 2 * (2 * B) ^ 2 := by gcongr
    _ = x ^ 2 * (2 * B) ^ 4 := by ring

/-- Part (a). Over a compact space `K` the three roots have distances
of at least some `δ > 0` from each other. -/
theorem roots_apart {K : Type*} [TopologicalSpace K] [CompactSpace K] (w : C(K, X)) :
    ∃ δ > 0, ∀ p, ∃ z₁ z₂ z₃ : ℂ,
      (∀ z, (z - z₁) * (z - z₂) * (z - z₃) = z ^ 3 - 3 * z - (w p).1) ∧
      δ ≤ ‖z₁ - z₂‖ ∧ δ ≤ ‖z₂ - z₃‖ ∧ δ ≤ ‖z₃ - z₁‖ := by
  have cw : Continuous fun p => (w p).1 := continuous_subtypeVal.comp w.continuous
  let D : K → ℝ := fun p => ‖27 * (4 - (w p).1 ^ 2)‖
  have cD : ContinuousOn D Set.univ :=
    (continuous_const.mul (continuous_const.sub (cw.pow 2))).norm.continuousOn
  have pD : ∀ p ∈ Set.univ, (0 : ℝ) < D p := by
    exact fun p _ => norm_pos_iff.mpr (discriminant_ne (w p).2.1 (w p).2.2)
  obtain ⟨μ, hμ, hm⟩ := IsCompact.exists_forall_le' isCompact_univ cD pD
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun p : K => (w p).1) cw.continuousOn
  let B := max 2 M
  have hB : 0 < B := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨√(μ / (2 * B) ^ 4), Real.sqrt_pos.mpr (by positivity), fun p => ?_⟩
  obtain ⟨z₁, z₂, z₃, h⟩ := three_roots (w p).1
  refine ⟨z₁, z₂, z₃, h, ?_⟩
  have bd (z : ℂ) (hz : (z - z₁) * (z - z₂) * (z - z₃) = 0) : ‖z‖ ≤ B := by
    rw [h] at hz
    exact (bounded (sub_eq_zero.mp hz)).trans (max_le_max le_rfl (hM p trivial))
  have b1 := bd z₁ (by ring)
  have b2 := bd z₂ (by ring)
  have b3 := bd z₃ (by ring)
  have two {x y : ℂ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ 2 * B :=
    (norm_sub_le x y).trans (by linarith)
  have hp : μ ≤ ‖27 * (4 - (w p).1 ^ 2)‖ := hm p trivial
  rw [← discriminant h, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow] at hp
  exact ⟨one_pair hB (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (two b2 b3) (two b3 b1) hp,
    one_pair hB (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (two b1 b2) (two b3 b1)
      (by linarith),
    one_pair hB (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (two b1 b2) (two b2 b3)
      (by linarith)⟩

/-- Different roots for `w` have at least the distance `δ`. -/
def Apart (δ : ℝ) (w : ℂ) : Prop :=
  ∀ z z', cub z = w → cub z' = w → ‖z - z'‖ < δ → z = z'

lemma apart {K : Type*} [TopologicalSpace K] [CompactSpace K] (w : C(K, X)) :
    ∃ δ > 0, ∀ p, Apart δ (w p).1 := by
  obtain ⟨δ, hδ, h⟩ := roots_apart w
  refine ⟨δ, hδ, fun p z z' hz hz' hd => ?_⟩
  obtain ⟨z₁, z₂, z₃, hr, h12, h23, h31⟩ := h p
  have one (x : ℂ) (hx : cub x = (w p).1) : x = z₁ ∨ x = z₂ ∨ x = z₃ := by
    have := hr x
    rw [show x ^ 3 - 3 * x - (w p).1 = 0 from sub_eq_zero.mpr hx] at this
    simpa [sub_eq_zero, or_assoc] using this
  rcases one z hz with rfl | rfl | rfl <;> rcases one z' hz' with rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; linarith)
    | (exfalso; rw [norm_sub_rev] at hd; linarith)

/-! ### Step 2 -/

/-- If the parameters differ by less than `ρ³`, some root for `w` is nearer than `ρ` to `z`. -/
lemma neighbour {z w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ‖cub z - w‖ < ρ ^ 3) :
    ∃ r, cub r = w ∧ ‖r - z‖ < ρ := by
  obtain ⟨z₁, z₂, z₃, hr⟩ := three_roots w
  have root (x : ℂ) (hx : (x - z₁) * (x - z₂) * (x - z₃) = 0) : cub x = w := by
    rw [hr] at hx; exact sub_eq_zero.mp hx
  by_contra hn
  push Not at hn
  have g1 := hn z₁ (root _ (by ring))
  have g2 := hn z₂ (root _ (by ring))
  have g3 := hn z₃ (root _ (by ring))
  rw [norm_sub_rev] at g1 g2 g3
  have e : cub z - w = (z - z₁) * (z - z₂) * (z - z₃) := (hr z).symm
  rw [e, norm_mul, norm_mul] at h
  have : ρ ^ 3 ≤ ‖z - z₁‖ * ‖z - z₂‖ * ‖z - z₃‖ := by
    rw [show ρ ^ 3 = ρ * ρ * ρ by ring]; gcongr
  linarith

/-! ### Step 3 -/

/-- One step: from the root at the time `u` to its neighbour at the time `v`. -/
lemma step {Y : Type*} [TopologicalSpace Y] {δ : ℝ} (hδ : 0 < δ) {f g : Y → ℂ}
    (hg : Continuous g) (ha : ∀ q, Apart δ (g q))
    (hfg : ∀ q, ‖f q - g q‖ < (δ / 4) ^ 3) {Z : Y → ℂ} (hZ : Continuous Z)
    (h : ∀ q, cub (Z q) = f q) :
    ∃ Z' : Y → ℂ, Continuous Z' ∧ (∀ q, cub (Z' q) = g q) ∧ ∀ q, ‖Z' q - Z q‖ < δ / 4 := by
  choose Z' h1 h2 using fun q => neighbour (z := Z q) (w := g q) (ρ := δ / 4) (by positivity)
    (by rw [h]; exact hfg q)
  refine ⟨Z', continuous_iff_continuousAt.mpr fun q => Metric.continuousAt_iff'.mpr ?_, h1, h2⟩
  intro ε hε
  let η := min ε (δ / 8)
  have hη : 0 < η := lt_min hε (by positivity)
  have near1 := Metric.continuousAt_iff'.mp (hZ.continuousAt (x := q)) (δ / 8) (by positivity)
  have near2 := Metric.continuousAt_iff'.mp (hg.continuousAt (x := q)) (η ^ 3) (by positivity)
  filter_upwards [near1, near2] with q' n1 n2
  rw [dist_eq_norm] at n1 n2 ⊢
  -- The neighbour of `Z' q` at `q'` is near `Z' q`; it is the root `Z' q'`.
  obtain ⟨r, hr, hd⟩ := neighbour (z := Z' q) (w := g q') hη (by rw [h1, norm_sub_rev]; exact n2)
  have hd8 : ‖r - Z' q‖ < δ / 8 := hd.trans_le (min_le_right _ _)
  have half : ‖r - Z q'‖ < δ / 2 := by
    calc ‖r - Z q'‖ = ‖(r - Z' q) + (Z' q - Z q) - (Z q' - Z q)‖ := by congr 1; ring
      _ ≤ ‖r - Z' q‖ + ‖Z' q - Z q‖ + ‖Z q' - Z q‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < δ / 2 := by linarith [h2 q]
  have e : r = Z' q' := by
    refine ha q' _ _ hr (h1 q') ?_
    calc ‖r - Z' q'‖ = ‖(r - Z q') - (Z' q' - Z q')‖ := by congr 1; ring
      _ ≤ ‖r - Z q'‖ + ‖Z' q' - Z q'‖ := norm_sub_le _ _
      _ < δ := by linarith [h2 q']
  rw [← e]
  exact hd.trans_le (min_le_left _ _)

/-! ### Step 4 -/

/-- The segment from `x` to `y` in the unit interval. -/
def seg (x y : I) : C(I, I) :=
  ⟨fun t => ⟨(1 - (t : ℝ)) * x + t * y,
    convex_Icc (0 : ℝ) 1 x.2 y.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩, by fun_prop⟩

@[simp] lemma seg_zero (x y : I) : seg x y 0 = x := by ext; simp [seg]
@[simp] lemma seg_one (x y : I) : seg x y 1 = y := by ext; simp [seg]

/-- Two continuous choices of a root that agree at the beginning of a segment `s` agree at its end:
their distance is `0` or at least `δ` at each place, and it takes no value between. -/
lemma follow_along {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (w : C(Y, X)) {Z Z' : Y → ℂ} (hZ : Continuous Z) (hZ' : Continuous Z')
    (h : ∀ p, cub (Z p) = w p) (h' : ∀ p, cub (Z' p) = w p) (s : C(I, Y))
    (h₀ : Z (s 0) = Z' (s 0)) : Z (s 1) = Z' (s 1) := by
  obtain ⟨δ, hδ, ha⟩ := apart w
  by_contra hne
  have far : δ ≤ ‖Z (s 1) - Z' (s 1)‖ :=
    not_lt.mp fun hd => hne (ha _ _ _ (h _) (h' _) hd)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
    (f := fun t => ‖Z (s t) - Z' (s t)‖) (c := δ / 2) (by fun_prop)
    ⟨0, by simp only [h₀, sub_self, norm_zero]; positivity⟩ ⟨1, by linarith⟩
  have ht : ‖Z (s t) - Z' (s t)‖ = δ / 2 := ht
  have e := ha _ _ _ (h (s t)) (h' (s t)) (by rw [ht]; linarith)
  rw [e, sub_self, norm_zero] at ht
  linarith

/-- Two continuous choices of a root along a path that agree at one place `p₀` are equal. -/
lemma follow_unique (w : C(I, X)) {Z Z' : I → ℂ} (hZ : Continuous Z) (hZ' : Continuous Z')
    (h : ∀ p, cub (Z p) = w p) (h' : ∀ p, cub (Z' p) = w p) {p₀ : I} (h₀ : Z p₀ = Z' p₀) :
    Z = Z' :=
  funext fun q => by simpa using follow_along w hZ hZ' h h' (seg p₀ q) (by simpa using h₀)

/-- The same over the square. -/
lemma follow_unique_square (w : C(I × I, X)) {Z Z' : I × I → ℂ} (hZ : Continuous Z)
    (hZ' : Continuous Z') (h : ∀ p, cub (Z p) = w p) (h' : ∀ p, cub (Z' p) = w p)
    {p₀ : I × I} (h₀ : Z p₀ = Z' p₀) : Z = Z' :=
  funext fun q => by
    simpa using follow_along w hZ hZ' h h' ((seg p₀.1 q.1).prodMk (seg p₀.2 q.2))
      (by simpa using h₀)

/-! ### Parts (b) and (c) -/

/-- Part (c): Step 3 gives the map over the square, and Step 4 says that it is the only one. -/
theorem follow_square (w : C(I × I, X)) (z₀ : ℂ) (h₀ : cub z₀ = w (0, 0)) :
    ∃! Z : C(I × I, ℂ), Z (0, 0) = z₀ ∧ ∀ p, cub (Z p) = w p := by
  obtain ⟨δ, hδ, ha⟩ := apart w
  obtain ⟨η, hη, hu⟩ := CompactSpaces.HeineCantor.uniform (fun p => (w p).1)
    (continuous_subtypeVal.comp w.continuous)
    ((δ / 4) ^ 3) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  -- The number `N` of steps is `n + 1`, and `m k q` is the point `(k/N) q`.
  let t (k : ℕ) : I := ⟨min ((k : ℝ) / (n + 1)) 1, le_min (by positivity) zero_le_one,
    min_le_right _ _⟩
  let m (k : ℕ) (q : I × I) : I × I := (t k * q.1, t k * q.2)
  have cm (k) : Continuous (m k) := by unfold m; fun_prop
  have m0 (k) : m k (0, 0) = (0, 0) := by simp [m]
  have t0 : t 0 = 0 := by ext; simp [t]
  have tN : t (n + 1) = 1 := by ext; simp [t, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
  have ht (k) : |(t k : ℝ) - t (k + 1)| < η := by
    refine lt_of_le_of_lt ((abs_min_sub_min_le_max _ _ _ _).trans ?_) hn
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div]
    push_cast
    rw [sub_add_cancel_left, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
  have hs (k) (s : I) : dist (t k * s) (t (k + 1) * s) < η := by
    change |(t k : ℝ) * s - t (k + 1) * s| < η
    rw [← sub_mul, abs_mul, abs_of_nonneg s.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) s.2.2) (ht k)
  have key (k : ℕ) : ∃ Z : I × I → ℂ, Continuous Z ∧ (∀ q, cub (Z q) = w (m k q)) ∧
      Z (0, 0) = z₀ := by
    induction k with
    | zero => exact ⟨fun _ => z₀, continuous_const, fun q => by simp [m, t0, h₀], rfl⟩
    | succ k ih =>
      obtain ⟨Z, cZ, hZ, hz⟩ := ih
      obtain ⟨Z', c', h', hd⟩ := step hδ (f := fun q => (w (m k q)).1)
        (g := fun q => (w (m (k + 1) q)).1)
        (continuous_subtypeVal.comp (w.continuous.comp (cm _))) (fun q => ha _)
        (fun q => by
          rw [← dist_eq_norm]
          exact hu _ _ (by rw [Prod.dist_eq]; exact max_lt (hs k q.1) (hs k q.2))) cZ hZ
      refine ⟨Z', c', h', ?_⟩
      have := ha (0, 0) (Z' (0, 0)) (Z (0, 0)) (by rw [h', m0]) (by rw [hZ, m0])
        ((hd _).trans (by linarith))
      rw [this, hz]
  obtain ⟨Z, cZ, hZ, hz⟩ := key (n + 1)
  have hZ' (q) : cub (Z q) = w q := by rw [hZ]; simp [m, tN]
  refine ⟨⟨Z, cZ⟩, ⟨hz, hZ'⟩, fun Z' h' => ?_⟩
  exact ContinuousMap.coe_injective
    (follow_unique_square w Z'.continuous cZ h'.2 hZ' (h'.1.trans hz.symm))

/-- Part (b), from the map over the square for `(s,t) ↦ w(s)`. -/
theorem follow_path (w : C(I, X)) (z₀ : ℂ) (h₀ : cub z₀ = w 0) :
    ∃! Z : C(I, ℂ), Z 0 = z₀ ∧ ∀ s, cub (Z s) = w s := by
  obtain ⟨Z, ⟨hz, hZ⟩, -⟩ := follow_square ⟨fun p => w p.1, by fun_prop⟩ z₀ h₀
  refine ⟨⟨fun s => Z (s, 0), by fun_prop⟩, ⟨hz, fun s => hZ (s, 0)⟩, fun Z' h' => ?_⟩
  exact ContinuousMap.coe_injective
    (follow_unique w (p₀ := 0) Z'.continuous (by fun_prop) h'.2 (fun s => hZ (s, 0))
      (h'.1.trans hz.symm))

/-- Certifies `top.turns.follow-roots.proof`, for the equation `z³ - 3z = w` and the space `X`, the
plane without `2` and `-2`. (a) There are three different roots for `w ≠ 2, -2`, and over a compact
space different roots for the same point have distances of at least some `δ > 0`. (b) Along a path in
`X` each root for the first point can be followed in exactly one way. (c) The same over the square,
beginning at the corner `(0,0)`. -/
theorem follow_roots :
    -- (a)
    ((∀ w : ℂ, w ≠ 2 → w ≠ -2 → {z : ℂ | z ^ 3 - 3 * z = w}.ncard = 3) ∧
      ∀ (K : Type*) [TopologicalSpace K] [CompactSpace K] (w : C(K, X)),
        ∃ δ > 0, ∀ p, ∀ z z' : ℂ, z ^ 3 - 3 * z = w p → z' ^ 3 - 3 * z' = w p → z ≠ z' →
          δ ≤ ‖z - z'‖) ∧
    -- (b)
    (∀ (w : C(I, X)) (z₀ : ℂ), z₀ ^ 3 - 3 * z₀ = w 0 →
      ∃! Z : C(I, ℂ), Z 0 = z₀ ∧ ∀ s, Z s ^ 3 - 3 * Z s = w s) ∧
    -- (c)
    ∀ (w : C(I × I, X)) (z₀ : ℂ), z₀ ^ 3 - 3 * z₀ = w (0, 0) →
      ∃! Z : C(I × I, ℂ), Z (0, 0) = z₀ ∧ ∀ p, Z p ^ 3 - 3 * Z p = w p := by
  refine ⟨⟨fun w => three_different, fun K _ _ w => ?_⟩, follow_path, follow_square⟩
  obtain ⟨δ, hδ, ha⟩ := apart w
  exact ⟨δ, hδ, fun p z z' hz hz' hne => not_lt.mp fun hd => hne (ha p z z' hz hz' hd)⟩

end Arche.Lessons.Next.N4Turns.FollowRoots
