import Arche.Lessons.Shor.Shared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Finding a period with one measurement

`ana.quantum.period-finding.proof`. The space `H` with the orthonormal basis `e_x ⊗ g_s`
(`0 ≤ x < N`, `s ∈ S`) is modelled by the functions `Fin N × S → ℂ`, the basis vector `e_x ⊗ g_s`
being the indicator of `(x, s)`. The state `v` and the map `Φ ⊗ 1` are written in coordinates.
The probability `P y` of the outcome `y` of the measurement of the first factor is the squared
norm of the projection of `(Φ ⊗ 1) v` to the span of the `e_y ⊗ g_s`, that is
`∑ s, ‖((Φ ⊗ 1) v) (y, s)‖²`, and the probability of a set of outcomes is the sum of the `P y`.
-/

open Finset Real

namespace Arche.Lessons.Shor.PeriodFinding

open Shared

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The state `v = N^{-1/2} ∑_x e_x ⊗ g_{f(x)}`. -/
noncomputable def state (N : ℕ) (f : ℤ → S) : Fin N × S → ℂ :=
  fun p => if f (p.1 : ℕ) = p.2 then 1 / Real.sqrt N else 0

/-- `Φ ⊗ 1`, with `Φ e_x = N^{-1/2} ∑_y e^{2πixy/N} e_y`. -/
noncomputable def fourier (N : ℕ) (w : Fin N × S → ℂ) : Fin N × S → ℂ :=
  fun p => (1 / Real.sqrt N) * ∑ x : Fin N, ex ((x : ℕ) * (p.1 : ℕ) / N) * w (x, p.2)

/-- The probability of the outcome `y`: the squared norm of the projection of `(Φ ⊗ 1) v` to the
span of the `e_y ⊗ g_s`. -/
noncomputable def prob (N : ℕ) (f : ℤ → S) (y : Fin N) : ℝ :=
  ∑ s, ‖fourier N (state N f) (y, s)‖ ^ 2

/-- The number `K_b` of the `x ≡ b` modulo `r` with `0 ≤ x < N`. -/
def K (N r b : ℕ) : ℕ := #((range N).filter fun x => x % r = b)

omit [Fintype S] in
/-- The coefficient of `e_y ⊗ g_s` is `1/N ∑_{x < N, f(x) = s} e^{2πixy/N}`. -/
lemma coeff (N : ℕ) (hN : 0 < N) (f : ℤ → S) (y : Fin N) (s : S) :
    fourier N (state N f) (y, s) =
      (1 / N) * ∑ x ∈ (range N).filter (fun x : ℕ => f (x : ℤ) = s), ex (x * (y : ℕ) / N) := by
  unfold fourier state
  rw [sum_filter, ← Fin.sum_univ_eq_sum_range (fun x => if f (x : ℤ) = s then ex (x * (y : ℕ) / N) else 0),
    mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hs : (Real.sqrt N : ℂ) * Real.sqrt N = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have hs0 : (Real.sqrt N : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact_mod_cast hN
  split_ifs with h
  · rw [← hs]; field_simp
  · simp

/-- The members `x < N` with `x ≡ b` are `b + j r` for `j < ⌈(N - b)/r⌉`. -/
lemma mem_class (N r b j : ℕ) (hb : b < r) : b + r * j < N ↔ j < (N + r - 1 - b) / r := by
  rw [Nat.lt_div_iff_mul_lt (by omega), Nat.mul_comm r j]
  omega

lemma class_eq (N r b : ℕ) (hb : b < r) :
    (range N).filter (fun x => x % r = b) = (range ((N + r - 1 - b) / r)).image (fun j => b + r * j) := by
  ext x
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨x / r, ?_, Nat.mod_add_div x r⟩
    rw [← mem_class N r (x % r) (x / r) hb, Nat.mod_add_div]; exact hx
  · rintro ⟨j, hj, rfl⟩
    rw [← mem_class N r b j hb] at hj
    refine ⟨hj, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

lemma K_eq (N r b : ℕ) (hb : b < r) : K N r b = (N + r - 1 - b) / r := by
  unfold K; rw [class_eq N r b hb, card_image_of_injective _ (fun i j h => by
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)), card_range]

/-- `|K_b - N/r| < 1`. -/
lemma K_near (N r b : ℕ) (hb : b < r) : |(K N r b : ℝ) - N / r| < 1 := by
  rw [K_eq N r b hb]
  set k := (N + r - 1 - b) / r
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h1 : N + r - 1 - b < (k + 1) * r := by
    have := Nat.lt_div_mul_add (a := N + r - 1 - b) (show 0 < r by omega)
    rw [add_mul, one_mul]; omega
  have h2 : k * r ≤ N + r - 1 - b := Nat.div_mul_le_self _ _
  -- `N - r < k r < N + r`, in the integers
  have h3 : ((N : ℤ) - r) < k * r ∧ (k : ℤ) * r < N + r := by
    rw [add_mul, one_mul] at h1
    constructor <;> omega
  have h3' : ((N : ℝ) - r) < k * r ∧ (k : ℝ) * r < N + r := by exact_mod_cast h3
  rw [abs_lt, show (k : ℝ) - N / r = (k * r - N) / r by field_simp, lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> linarith [h3'.1, h3'.2]

omit [Fintype S] [DecidableEq S] in
/-- `f x = f b` for `x ≥ 0` and `0 ≤ b < r` exactly if `x % r = b`. -/
lemma f_eq_iff {r : ℕ} {f : ℤ → S} (hf : ∀ x x' : ℤ, f x = f x' ↔ x ≡ x' [ZMOD r]) {b : ℕ}
    (hb : b < r) (x : ℕ) : f x = f b ↔ x % r = b := by
  rw [hf, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hb]
  exact_mod_cast Iff.rfl

/-- Step 1: the outcome `y` has the probability
`P(y) = ∑_{b < r} 1/N² |∑_{j < K_b} e^{2πijry/N}|²`. -/
theorem step1 (N r : ℕ) (hN : 0 < N) (hr : 1 ≤ r) (f : ℤ → S)
    (hf : ∀ x x' : ℤ, f x = f x' ↔ x ≡ x' [ZMOD r]) (y : Fin N) :
    prob N f y = ∑ b ∈ range r,
      (1 / (N : ℝ) ^ 2) * ‖∑ j ∈ range (K N r b), ex (j * r * (y : ℕ) / N)‖ ^ 2 := by
  classical
  let F : S → ℝ := fun s =>
    ‖(1 / (N : ℂ)) * ∑ x ∈ (range N).filter (fun x : ℕ => f (x : ℤ) = s), ex (x * (y : ℕ) / N)‖ ^ 2
  have hP : prob N f y = ∑ s, F s := by
    unfold prob; exact sum_congr rfl fun s _ => by rw [coeff N hN f y s]
  -- the values `f(0), …, f(r-1)` are different, and other values are not taken by `x < N`
  have hinj : Set.InjOn (fun b : ℕ => f (b : ℤ)) (range r) := by
    intro b hb b' hb' h
    simp only [coe_range, Set.mem_Iio] at hb hb'
    have := (f_eq_iff hf hb' b).mp h
    rwa [Nat.mod_eq_of_lt hb] at this
  have hsub : ∑ s, F s = ∑ s ∈ (range r).image (fun b : ℕ => f (b : ℤ)), F s := by
    symm; apply sum_subset (subset_univ _)
    intro s _ hs
    have : (range N).filter (fun x : ℕ => f (x : ℤ) = s) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x _ hx
      apply hs
      rw [mem_image]
      refine ⟨x % r, mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      rw [← hx]; exact ((f_eq_iff hf (Nat.mod_lt _ (by omega)) x).mpr rfl).symm
    simp [F, this]
  rw [hP, hsub, sum_image hinj]
  refine sum_congr rfl fun b hb => ?_
  have hb : b < r := mem_range.mp hb
  -- the `x` with `f x = f b` are `b + j r`, `j < K_b`
  have hcl : (range N).filter (fun x : ℕ => f (x : ℤ) = f (b : ℤ)) =
      (range ((N + r - 1 - b) / r)).image (fun j => b + r * j) := by
    rw [← class_eq N r b hb]
    exact filter_congr fun x _ => f_eq_iff hf hb x
  simp only [F]
  rw [hcl, sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)),
    K_eq N r b hb]
  have hfac : ∀ j : ℕ, ex (((b + r * j : ℕ) : ℝ) * (y : ℕ) / N) =
      ex (b * (y : ℕ) / N) * ex (j * r * (y : ℕ) / N) := by
    intro j; rw [← ex_add]; congr 1; push_cast; ring
  simp_rw [hfac, ← mul_sum, norm_mul, norm_ex, one_mul, mul_pow]
  congr 1
  rw [norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow]

/-! ### Step 2: good outcomes are likely -/

/-- `t ↦ sin t / t` decreases on `(0, π]`, since `sin` is concave there and `sin 0 = 0`. -/
lemma sin_div_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ π) : sin v / v ≤ sin u / u := by
  have hv0 : 0 < v := hu.trans_le huv
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have h := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_refl 0, pi_pos.le⟩)
    (show v ∈ Set.Icc 0 π from ⟨hv0.le, hv⟩)
    (show 0 ≤ 1 - u / v by rw [sub_nonneg, div_le_one hv0]; exact huv)
    (show 0 ≤ u / v from div_nonneg hu.le hv0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at h
  rw [div_mul_cancel₀ _ hv0.ne'] at h
  rw [div_le_div_iff₀ hv0 hu]
  calc sin v * u = u / v * sin v * v := by field_simp
    _ ≤ sin u * v := by nlinarith

/-- The modulus of the geometric sum: `|∑_{j<K} e^{2πijθ}| = |sin πKθ| / |sin πθ|` for
`0 < |θ| < 1`. -/
lemma norm_geom (K : ℕ) {θ : ℝ} (h0 : θ ≠ 0) (h1 : |θ| < 1) :
    ‖∑ j ∈ range K, ex (j * θ)‖ = |sin (π * K * θ)| / |sin (π * θ)| := by
  have hs : sin (π * θ) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff_of_lt_of_lt]
    · exact mul_ne_zero pi_ne_zero h0
    · have := neg_abs_le θ; nlinarith [pi_pos, abs_lt.mp h1]
    · nlinarith [pi_pos, abs_lt.mp h1]
  have hz : ex θ ≠ 1 := by
    intro h
    have := norm_ex_sub_one θ
    rw [h, sub_self, norm_zero] at this
    exact hs (abs_eq_zero.mp (by linarith))
  simp_rw [ex_nat_mul]
  rw [geom_sum_eq hz, norm_div, ← ex_nat_mul, norm_ex_sub_one, norm_ex_sub_one]
  rw [mul_div_mul_left _ _ two_ne_zero]; congr 3; ring

/-- `sin (π K δ / 2) ≥ cos (π δ / 2)` when `K δ` differs from `1` by at most `δ ≤ 1`. -/
lemma sin_ge_cos {K δ : ℝ} (hδ : δ ≤ 1) (hK : |K * δ - 1| ≤ δ) :
    cos (π * δ / 2) ≤ sin (π * K * δ / 2) := by
  have : sin (π * K * δ / 2) = cos |π * (K * δ - 1) / 2| := by
    rw [cos_abs, ← sin_add_pi_div_two]; congr 1; ring
  rw [this]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · nlinarith [pi_pos]
  · rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_two]
    have := pi_pos
    rw [div_le_div_iff_of_pos_right two_pos]
    exact mul_le_mul_of_nonneg_left hK pi_pos.le

/-- Step 2, the key inequality: with `0 < δ ≤ 1`, `|θ| ≤ δ/2` and `|K δ - 1| < δ`, the sum
`∑_{j<K} e^{2πijθ}` has a modulus of at least `sin(πKδ/2)/(πδ/2) ≥ 2 cos(πδ/2)/(πδ)`. -/
lemma geom_lower (K : ℕ) {δ θ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 15) (hθ : |θ| ≤ δ / 2)
    (hK : |K * δ - 1| < δ) :
    2 * cos (π * δ / 2) / (π * δ) ≤ ‖∑ j ∈ range K, ex (j * θ)‖ := by
  have hKδ := abs_lt.mp hK
  have hKpos : (0 : ℝ) < K := by
    by_contra h; push Not at h
    have : (K : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this] at hKδ; linarith
  have hpd : 0 < π * δ / 2 := by positivity
  -- the bound at `δ / 2`
  have hmid : 2 * cos (π * δ / 2) / (π * δ) ≤ sin (π * K * δ / 2) / (π * δ / 2) := by
    rw [show 2 * cos (π * δ / 2) / (π * δ) = cos (π * δ / 2) / (π * δ / 2) by field_simp]
    exact div_le_div_of_nonneg_right (sin_ge_cos (by linarith) hK.le) hpd.le
  refine hmid.trans ?_
  by_cases h0 : θ = 0
  · -- the sum is `K`, and `sin x ≤ x`
    subst h0
    simp only [mul_zero, show ex 0 = 1 by simpa using ex_int 0, sum_const, card_range, nsmul_eq_mul,
      mul_one, Complex.norm_natCast]
    rw [div_le_iff₀ hpd]
    calc sin (π * K * δ / 2) ≤ π * K * δ / 2 := sin_le (by positivity)
      _ = K * (π * δ / 2) := by ring
  · have hθpos : 0 < |θ| := abs_pos.mpr h0
    rw [norm_geom K h0 (by linarith)]
    have hu : 0 < π * K * |θ| := by positivity
    have huv : π * K * |θ| ≤ π * K * δ / 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hθ (by positivity)
    have hvπ : π * K * δ / 2 ≤ π := by
      rw [show π * K * δ / 2 = π * ((K * δ) / 2) by ring]
      exact mul_le_of_le_one_right pi_pos.le (by linarith)
    -- `|sin πKθ| = sin πK|θ|` and `|sin πθ| ≤ π|θ|`
    have hnum : |sin (π * K * θ)| = sin (π * K * |θ|) := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by rw [← abs_of_nonneg h]; linarith))]
      · rw [abs_of_neg h, show π * K * -θ = -(π * K * θ) by ring, sin_neg, abs_of_nonpos]
        apply sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos])
        have : π * K * |θ| = -(π * K * θ) := by rw [abs_of_neg h]; ring
        linarith
    have hden : |sin (π * θ)| ≤ π * |θ| := by
      have := abs_sin_le_abs (x := π * θ); rwa [abs_mul, abs_of_pos pi_pos] at this
    have hden0 : 0 < |sin (π * θ)| := by
      rcases (abs_nonneg (sin (π * θ))).lt_or_eq with h | h
      · exact h
      · exfalso
        have hs : sin (π * θ) ≠ 0 := by
          rw [Ne, sin_eq_zero_iff_of_lt_of_lt]
          · exact mul_ne_zero pi_ne_zero h0
          · nlinarith [pi_pos, abs_le.mp hθ, neg_abs_le θ]
          · nlinarith [pi_pos, abs_le.mp hθ, le_abs_self θ]
        exact hs (abs_eq_zero.mp h.symm)
    have hsnum : 0 ≤ sin (π * K * |θ|) := sin_nonneg_of_nonneg_of_le_pi hu.le (huv.trans hvπ)
    rw [hnum]
    calc sin (π * K * δ / 2) / (π * δ / 2)
        = K * (sin (π * K * δ / 2) / (π * K * δ / 2)) := by field_simp
      _ ≤ K * (sin (π * K * |θ|) / (π * K * |θ|)) :=
          mul_le_mul_of_nonneg_left (sin_div_anti hu huv hvπ) hKpos.le
      _ = sin (π * K * |θ|) / (π * |θ|) := by field_simp
      _ ≤ sin (π * K * |θ|) / |sin (π * θ)| := div_le_div_of_nonneg_left hsnum hden0 hden

/-- The numbers: `4 cos²(πδ/2) / π² > 1/3` for `0 < δ ≤ 1/15`, by `π² < 9.9` and
`cos²(π/30) ≥ 1 - (π/30)² > 0.98`. -/
lemma numbers {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 15) : 1 / 3 < 4 * cos (π * δ / 2) ^ 2 / π ^ 2 := by
  have hpi := pi_lt_d4
  have hpi0 := pi_pos
  have hpi2 : π ^ 2 < 9.9 := by nlinarith
  have hc : cos (π / 30) ≤ cos (π * δ / 2) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    nlinarith
  have hc1 : 1 - (π / 30) ^ 2 / 2 ≤ cos (π / 30) := one_sub_sq_div_two_le_cos
  have hc0 : 0 ≤ 1 - (π / 30) ^ 2 / 2 := by nlinarith
  have hsq : 1 - (π / 30) ^ 2 ≤ cos (π * δ / 2) ^ 2 := by nlinarith
  have h98 : 0.98 < 1 - (π / 30) ^ 2 := by nlinarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Step 2: if `|y/N - s/r| ≤ 1/(2N)` for an integer `s`, then `P(y) ≥ 1/(3r)`. -/
theorem step2 (N r n : ℕ) (hn : 15 ≤ n) (hr : 1 ≤ r) (hrn : r < n) (hN : n ^ 2 ≤ N) (f : ℤ → S)
    (hf : ∀ x x' : ℤ, f x = f x' ↔ x ≡ x' [ZMOD r]) (y : Fin N) (s : ℤ)
    (hy : |((y : ℕ) : ℝ) / N - s / r| ≤ 1 / (2 * N)) : 1 / (3 * r) ≤ prob N f y := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  -- `δ = r/N < 1/n ≤ 1/15`
  set δ : ℝ := r / N with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 15 := by
    have : (r : ℝ) * 15 ≤ N := by
      have : r * 15 ≤ N := by nlinarith
      exact_mod_cast this
    rw [hδ, div_le_iff₀ hNr]; linarith
  set θ : ℝ := r * (y : ℕ) / N - s with hθ
  have hθb : |θ| ≤ δ / 2 := by
    have : θ = r * ((y : ℕ) / N - s / r) := by rw [hθ]; field_simp
    rw [this, abs_mul, abs_of_pos hrr]
    calc (r : ℝ) * |((y : ℕ) : ℝ) / N - s / r| ≤ r * (1 / (2 * N)) :=
          mul_le_mul_of_nonneg_left hy hrr.le
      _ = δ / 2 := by rw [hδ]; field_simp
  have hshift : ∀ j : ℕ, ex (j * r * (y : ℕ) / N) = ex (j * θ) := by
    intro j
    rw [show (j : ℝ) * r * (y : ℕ) / N = j * θ + ((j * s : ℤ) : ℝ) by rw [hθ]; push_cast; ring,
      ex_add, ex_int, mul_one]
  have hterm : ∀ b ∈ range r, (1 / (N : ℝ) ^ 2) * (2 * cos (π * δ / 2) / (π * δ)) ^ 2 ≤
      (1 / (N : ℝ) ^ 2) * ‖∑ j ∈ range (K N r b), ex (j * r * (y : ℕ) / N)‖ ^ 2 := by
    intro b hb
    have hK := K_near N r b (mem_range.mp hb)
    have hKδ : |(K N r b : ℝ) * δ - 1| < δ := by
      have : (K N r b : ℝ) * δ - 1 = ((K N r b : ℝ) - N / r) * δ := by rw [hδ]; field_simp
      rw [this, abs_mul, abs_of_pos hδ0]
      exact mul_lt_of_lt_one_left hδ0 hK
    simp_rw [hshift]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (geom_lower _ hδ0 hδ1 hθb hKδ) 2)
      (by positivity)
    have : 0 ≤ cos (π * δ / 2) :=
      cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    positivity
  rw [step1 N r hN0 hr f hf y]
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_const, card_range, nsmul_eq_mul]
  have hval : (r : ℝ) * ((1 / (N : ℝ) ^ 2) * (2 * cos (π * δ / 2) / (π * δ)) ^ 2) =
      4 * cos (π * δ / 2) ^ 2 / π ^ 2 / r := by
    rw [hδ]; field_simp; ring
  rw [hval]
  calc 1 / (3 * (r : ℝ)) = (1 / 3) / r := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (numbers hδ0 hδ1).le hrr.le

lemma prob_nonneg (N : ℕ) (f : ℤ → S) (y : Fin N) : 0 ≤ prob N f y :=
  sum_nonneg fun _ _ => by positivity

/-- The event of part (a): there is an `s` with `0 ≤ s < r`, prime to `r`, and
`|y/N - s/r| ≤ 1/(2N)`. -/
def Event (N r : ℕ) (y : Fin N) : Prop :=
  ∃ s : ℕ, s < r ∧ Nat.Coprime s r ∧ |((y : ℕ) : ℝ) / N - s / r| ≤ 1 / (2 * N)

noncomputable instance (N r : ℕ) : DecidablePred (Event N r) := Classical.decPred _

/-! ### Step 3: count the good outcomes -/

/-- The integer `y_s` nearest to `sN/r`. -/
def yOf (N r s : ℕ) : ℕ := (2 * s * N + r) / (2 * r)

lemma yOf_near (N r s : ℕ) (hr : 1 ≤ r) : |(yOf N r s : ℝ) - s * N / r| ≤ 1 / 2 := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := Nat.lt_div_mul_add (a := 2 * s * N + r) (show 0 < 2 * r by omega)
  have h2 := Nat.div_mul_le_self (2 * s * N + r) (2 * r)
  have h1' : (2 * s * N + r : ℝ) < yOf N r s * (2 * r) + 2 * r := by
    unfold yOf; exact_mod_cast h1
  have h2' : (yOf N r s : ℝ) * (2 * r) ≤ 2 * s * N + r := by
    unfold yOf; exact_mod_cast h2
  rw [abs_le, show (yOf N r s : ℝ) - s * N / r = ((yOf N r s : ℝ) * r - s * N) / r by field_simp,
    le_div_iff₀ hrr, div_le_iff₀ hrr]
  constructor <;> nlinarith

/-- Step 3, part (a): the event has a probability of at least `φ(r) / (3r)`. -/
theorem step3 (N r n : ℕ) (hn : 15 ≤ n) (hr : 1 ≤ r) (hrn : r < n) (hN : n ^ 2 ≤ N) (f : ℤ → S)
    (hf : ∀ x x' : ℤ, f x = f x' ↔ x ≡ x' [ZMOD r]) :
    (Nat.totient r : ℝ) / (3 * r) ≤ ∑ y ∈ univ.filter (Event N r), prob N f y := by
  classical
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  -- `N / r > n > 1`
  have hNr1 : (1 : ℝ) < N / r := by
    rw [lt_div_iff₀ hrr, one_mul]
    have : r < N := by nlinarith
    exact_mod_cast this
  -- `y_s` lies in `[0, N)` for `0 ≤ s < r`
  have hlt : ∀ s ∈ (range r).filter (fun s => Nat.Coprime r s), yOf N r s < N := by
    intro s hs
    have hs : s + 1 ≤ r := mem_range.mp (mem_filter.mp hs).1
    have h := abs_le.mp (yOf_near N r s hr)
    have : (yOf N r s : ℝ) < N := by
      have hsr : (s : ℝ) * N / r ≤ N - N / r := by
        rw [div_le_iff₀ hrr, sub_mul, div_mul_cancel₀ _ hrr.ne']
        have : (s : ℝ) + 1 ≤ r := by exact_mod_cast hs
        nlinarith
      linarith [h.2]
    exact_mod_cast this
  let g : ℕ → Fin N := fun s => if h : yOf N r s < N then ⟨yOf N r s, h⟩ else ⟨0, hN0⟩
  have hg : ∀ s ∈ (range r).filter (fun s => Nat.Coprime r s), ((g s : Fin N) : ℕ) = yOf N r s := by
    intro s hs; simp [g, hlt s hs]
  -- different `s` give different `y_s`
  have hinj : Set.InjOn g ((range r).filter fun s => Nat.Coprime r s) := by
    intro s hs s' hs' h
    have h := congrArg Fin.val h
    rw [hg s hs, hg s' hs'] at h
    by_contra hne
    have h1 := abs_le.mp (yOf_near N r s hr)
    have h2 := abs_le.mp (yOf_near N r s' hr)
    rw [h] at h1
    have : |((s : ℝ) - s') * (N / r)| ≤ 1 := by
      rw [show ((s : ℝ) - s') * (N / r) = s * N / r - s' * N / r by ring, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < N / r)] at this
    have hss : (1 : ℝ) ≤ |(s : ℝ) - s'| := by
      have : (s : ℤ) ≠ s' := by exact_mod_cast hne
      have : (1 : ℤ) ≤ |(s : ℤ) - s'| := Int.one_le_abs (sub_ne_zero.mpr this)
      exact_mod_cast this
    nlinarith
  -- they lie in the event, and step 2 applies to each
  have hsub : ((range r).filter fun s => Nat.Coprime r s).image g ⊆ univ.filter (Event N r) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨s, mem_range.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2.symm, ?_⟩
    rw [hg s hs]
    have := yOf_near N r s hr
    rw [show ((yOf N r s : ℕ) : ℝ) / N - s / r = ((yOf N r s : ℝ) - s * N / r) / N by field_simp,
      abs_div, abs_of_pos hNr, div_le_div_iff₀ hNr (by positivity)]
    nlinarith
  calc (Nat.totient r : ℝ) / (3 * r)
      = ∑ s ∈ (range r).filter (fun s => Nat.Coprime r s), 1 / (3 * (r : ℝ)) := by
        rw [sum_const, nsmul_eq_mul, Nat.totient]; ring
    _ ≤ ∑ s ∈ (range r).filter (fun s => Nat.Coprime r s), prob N f (g s) := by
        refine sum_le_sum fun s hs => step2 N r n hn hr hrn hN f hf _ s ?_
        rw [hg s hs]
        have := yOf_near N r s hr
        rw [show ((yOf N r s : ℕ) : ℝ) / N - ((s : ℤ) : ℝ) / r = ((yOf N r s : ℝ) - s * N / r) / N by
          push_cast; field_simp, abs_div, abs_of_pos hNr, div_le_div_iff₀ hNr (by positivity)]
        nlinarith
    _ = ∑ y ∈ ((range r).filter fun s => Nat.Coprime r s).image g, prob N f y :=
        (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => prob_nonneg N f y

/-! ### Step 4: the fraction is determined -/

/-- Step 4, part (b): if `|y/N - s/r| ≤ 1/(2N)` with `1 ≤ r < n` and `n² ≤ N`, then every
fraction `s'/r'` with `1 ≤ r' < n` and `|y/N - s'/r'| ≤ 1/(2N)` is equal to `s/r`; if `s` is prime
to `r`, then `r` is the denominator of this fraction in lowest terms. -/
theorem step4 (N r n : ℕ) (hr : 1 ≤ r) (hrn : r < n) (hN : n ^ 2 ≤ N) (y : ℕ) (s : ℤ)
    (hy : |(y : ℝ) / N - s / r| ≤ 1 / (2 * N)) (s' : ℤ) (r' : ℕ) (hr' : 1 ≤ r') (hr'n : r' < n)
    (hy' : |(y : ℝ) / N - s' / r'| ≤ 1 / (2 * N)) :
    (s' : ℚ) / r' = s / r ∧ (Int.gcd s r = 1 → ((s' : ℚ) / r').den = r) := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hrr' : (0 : ℝ) < r' := by exact_mod_cast hr'
  have hN0 : 0 < N := lt_of_lt_of_le (pow_pos (by omega) 2) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have heq : (s' : ℝ) / r' = s / r := by
    by_contra hne
    -- `|s/r - s'/r'| ≥ 1/(r r') > 1/n² ≥ 1/N`
    have hint : s * r' ≠ s' * r := by
      intro h; apply hne
      rw [div_eq_div_iff hrr'.ne' hrr.ne']
      exact_mod_cast h.symm
    have h1 : (1 : ℝ) ≤ |(s : ℝ) * r' - s' * r| := by
      have : (1 : ℤ) ≤ |s * r' - s' * r| := Int.one_le_abs (sub_ne_zero.mpr hint)
      exact_mod_cast this
    have hrr'n : (r : ℝ) * r' + 1 ≤ n ^ 2 := by
      have : r * r' + 1 ≤ n ^ 2 := by nlinarith
      exact_mod_cast this
    have hnN : (n : ℝ) ^ 2 ≤ N := by exact_mod_cast hN
    have hdist : |(s : ℝ) / r - s' / r'| = |(s : ℝ) * r' - s' * r| / (r * r') := by
      rw [show (s : ℝ) / r - s' / r' = ((s : ℝ) * r' - s' * r) / (r * r') by field_simp,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < r * r')]
    have htri : |(s : ℝ) / r - s' / r'| ≤ 1 / N := by
      calc |(s : ℝ) / r - s' / r'| = |((y : ℝ) / N - s' / r') - ((y : ℝ) / N - s / r)| := by
            congr 1; ring
        _ ≤ |(y : ℝ) / N - s' / r'| + |(y : ℝ) / N - s / r| := abs_sub _ _
        _ ≤ 1 / (2 * N) + 1 / (2 * N) := add_le_add hy' hy
        _ = 1 / N := by field_simp; ring
    rw [hdist, div_le_div_iff₀ (by positivity) hNr] at htri
    nlinarith
  have hq : (s' : ℚ) / r' = s / r := by
    have : (((s' : ℚ) / r' : ℚ) : ℝ) = (((s : ℚ) / r : ℚ) : ℝ) := by push_cast; exact heq
    exact_mod_cast this
  refine ⟨hq, fun hcop => ?_⟩
  rw [hq]
  have := Rat.den_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast hr)
    (by rw [Int.natAbs_natCast]; exact hcop)
  exact_mod_cast this

/-- `ana.quantum.period-finding.proof`: with `n ≥ 15`, `1 ≤ r < n`, `f` of exact period `r`,
`N = 2 ^ ℓ ≥ n²`: (a) the outcome `y` lies in the event with a probability of at least
`φ(r)/(3r)`; (b) if it does, with the fraction `s/r`, every fraction `s'/r'` with `1 ≤ r' < n`
within `1/(2N)` of `y/N` equals `s/r`, and `r` is its denominator. -/
theorem certificate (n ℓ r : ℕ) (hn : 15 ≤ n) (hr : 1 ≤ r) (hrn : r < n) (hN : n ^ 2 ≤ 2 ^ ℓ)
    (f : ℤ → S) (hf : ∀ x x' : ℤ, f x = f x' ↔ x ≡ x' [ZMOD r]) :
    (Nat.totient r : ℝ) / (3 * r) ≤ ∑ y ∈ univ.filter (Event (2 ^ ℓ) r), prob (2 ^ ℓ) f y ∧
    ∀ y : Fin (2 ^ ℓ), ∀ s : ℕ, s < r → Nat.Coprime s r →
      |((y : ℕ) : ℝ) / (2 ^ ℓ : ℕ) - s / r| ≤ 1 / (2 * (2 ^ ℓ : ℕ)) →
      ∀ (s' : ℤ) (r' : ℕ), 1 ≤ r' → r' < n →
        |((y : ℕ) : ℝ) / (2 ^ ℓ : ℕ) - s' / r'| ≤ 1 / (2 * (2 ^ ℓ : ℕ)) →
        (s' : ℚ) / r' = (s : ℤ) / r ∧ ((s' : ℚ) / r').den = r := by
  refine ⟨step3 _ r n hn hr hrn hN f hf, fun y s _ hcop hy s' r' hr' hr'n hy' => ?_⟩
  have h := step4 (2 ^ ℓ) r n hr hrn hN y s (by rw [Int.cast_natCast]; exact_mod_cast hy) s' r' hr' hr'n hy'
  exact ⟨h.1, h.2 (by simpa [Int.gcd] using hcop)⟩

end Arche.Lessons.Shor.PeriodFinding
