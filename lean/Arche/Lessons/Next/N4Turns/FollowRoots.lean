import Mathlib
import Arche.Lessons.CompactSpaces.HeineCantor

/-!
Steps 2 and 3 of `top.turns.two-nails.proof`: the three roots of `z³ - 3z = w` stay apart on a
compact set of parameters that avoids `2` and `-2`, and they can be followed over the square and
along a path in exactly one way.
-/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Turns.FollowRoots

/-- The space `X`: the plane without the two points `2` and `-2`. -/
abbrev X := {w : ℂ // w ≠ 2 ∧ w ≠ -2}

/-- The left side of the equation `z³ - 3z = w`. -/
def cub (z : ℂ) : ℂ := z ^ 3 - 3 * z

@[fun_prop] lemma continuous_cub : Continuous cub := by unfold cub; fun_prop

/-- The three roots for a number `w`, each as often as it occurs. -/
lemma three_roots (w : ℂ) : ∃ z₁ z₂ z₃ : ℂ, ∀ z,
    (z - z₁) * (z - z₂) * (z - z₃) = z ^ 3 - 3 * z - w := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4) (n := 2) (by norm_num)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((w + t) / 2) (n := 3) (by norm_num)
  have hv : (w + t) / 2 * ((w - t) / 2) = 1 := by linear_combination (-1 / 4) * ht
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [← hu] at hv
    norm_num at hv
  have h1 : (u + u⁻¹) ^ 3 - 3 * (u + u⁻¹) = w := by
    have h3 : u⁻¹ ^ 3 = (w - t) / 2 := by
      rw [inv_pow, hu]; exact inv_eq_of_mul_eq_one_right hv
    have h4 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination hu + h3 + 3 * (u + u⁻¹) * h4
  generalize u + u⁻¹ = x at h1
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (12 - 3 * x ^ 2) (n := 2) (by norm_num)
  refine ⟨x, (-x + s) / 2, (-x - s) / 2, fun z => ?_⟩
  linear_combination (-(z - x) / 4) * hs - h1

/-- The product of the squares of the differences of the roots. -/
lemma discriminant {w z₁ z₂ z₃ : ℂ}
    (h : ∀ z, (z - z₁) * (z - z₂) * (z - z₃) = z ^ 3 - 3 * z - w) :
    (z₁ - z₂) ^ 2 * (z₂ - z₃) ^ 2 * (z₃ - z₁) ^ 2 = 27 * (4 - w ^ 2) := by
  have a := h 0
  have b := h 1
  have c := h (-1)
  have s1 : z₁ + z₂ + z₃ = 0 := by linear_combination a - b / 2 - c / 2
  have s2 : z₁ * z₂ + z₂ * z₃ + z₃ * z₁ = -3 := by linear_combination b / 2 - c / 2
  have s3 : w = z₁ * z₂ * z₃ := by linear_combination a
  have e3 : z₃ = -z₁ - z₂ := by linear_combination s1
  subst e3
  have q : z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 = 3 := by linear_combination -s2
  rw [s3]
  -- `-4p³ - 27w²` for the coefficient `p` with `p = -3`.
  have p3 : 4 * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) ^ 3 = 4 * 3 ^ 3 := by rw [q]
  linear_combination p3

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

/-- Step 2 of `top.turns.two-nails.proof`. Over a compact space `K` the three roots have distances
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
    intro p _
    refine norm_pos_iff.mpr (mul_ne_zero (by norm_num) fun h => ?_)
    have : ((w p).1 - 2) * ((w p).1 + 2) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h | h
    · exact (w p).2.1 (sub_eq_zero.mp h)
    · exact (w p).2.2 (eq_neg_of_add_eq_zero_left h)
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

/-- The points where two continuous choices of a root agree are all points or none. -/
lemma follow_unique {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y]
    (w : C(Y, X)) {Z Z' : Y → ℂ} (hZ : Continuous Z) (hZ' : Continuous Z')
    (h : ∀ p, cub (Z p) = w p) (h' : ∀ p, cub (Z' p) = w p) {p₀ : Y} (h₀ : Z p₀ = Z' p₀) :
    Z = Z' := by
  obtain ⟨δ, hδ, ha⟩ := apart w
  have closed : IsClosed {p | Z p = Z' p} := isClosed_eq hZ hZ'
  have same : {p | Z p = Z' p} = {p | ‖Z p - Z' p‖ < δ} := by
    ext p
    exact ⟨fun e => by simpa [show Z p = Z' p from e] using hδ, ha p _ _ (h p) (h' p)⟩
  have op : IsOpen {p | Z p = Z' p} := by
    rw [same]; exact isOpen_lt (by fun_prop) continuous_const
  have all := (show IsClopen {p | Z p = Z' p} from ⟨closed, op⟩).eq_univ ⟨p₀, h₀⟩
  exact funext fun p => (all ▸ Set.mem_univ p : p ∈ {p | Z p = Z' p})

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

/-- Step 3 of `top.turns.two-nails.proof`, for the square. -/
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
    (follow_unique w Z'.continuous cZ h'.2 hZ' (h'.1.trans hz.symm))

/-- Step 3 of `top.turns.two-nails.proof`, for a path. -/
theorem follow_path (w : C(I, X)) (z₀ : ℂ) (h₀ : cub z₀ = w 0) :
    ∃! Z : C(I, ℂ), Z 0 = z₀ ∧ ∀ s, cub (Z s) = w s := by
  obtain ⟨Z, ⟨hz, hZ⟩, -⟩ := follow_square ⟨fun p => w p.1, by fun_prop⟩ z₀ h₀
  refine ⟨⟨fun s => Z (s, 0), by fun_prop⟩, ⟨hz, fun s => hZ (s, 0)⟩, fun Z' h' => ?_⟩
  exact ContinuousMap.coe_injective
    (follow_unique w (p₀ := 0) Z'.continuous (by fun_prop) h'.2 (fun s => hZ (s, 0))
      (h'.1.trans hz.symm))

end Arche.Lessons.Next.N4Turns.FollowRoots
