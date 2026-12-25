import Arche.Lessons.Rings.NineteenNorm
import Arche.Lessons.Rings.AlmostEuclidean
import Mathlib.Analysis.Complex.Basic

/-!
# The numbers `a + b θ` with `θ = (1 + i √(4m - 1))/2`

For `m = 5` they form a principal ideal domain, by doubling the quotient. For `m = 11` no function
makes division with remainder possible.
-/

namespace Arche.Lessons.Next.N1Circle.Quadratic

open QuadraticAlgebra Complex

/-! ## The ring as a set of complex numbers -/

/-- The number `(1 + i √(4m - 1))/2`. -/
noncomputable def root (m : ℤ) : ℂ := (1 + I * (Real.sqrt (4 * m - 1) : ℝ)) / 2

theorem root_sq {m : ℤ} (hm : 1 ≤ m) : root m * root m = root m - m := by
  have hm' : (0 : ℝ) ≤ 4 * m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h : ((Real.sqrt (4 * m - 1) : ℝ) : ℂ) * (Real.sqrt (4 * m - 1) : ℝ) = 4 * m - 1 := by
    rw [← ofReal_mul, Real.mul_self_sqrt hm']; push_cast; ring
  unfold root
  linear_combination (1 / 4) * ((Real.sqrt (4 * m - 1) : ℝ) : ℂ) ^ 2 * I_sq - (1 / 4) * h

/-- The number `a + b θ` for the element with the coordinates `a` and `b`. -/
noncomputable def emb (m : ℤ) (hm : 1 ≤ m) : QuadraticAlgebra ℤ (-m) 1 →+* ℂ where
  toFun z := z.re + z.im * root m
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [re_add, im_add]; push_cast; ring
  map_mul' x y := by
    simp only [re_mul, im_mul]
    push_cast
    linear_combination -(x.im * y.im : ℂ) * root_sq hm

theorem emb_apply {m : ℤ} (hm : 1 ≤ m) (z : QuadraticAlgebra ℤ (-m) 1) :
    emb m hm z = z.re + z.im * root m := rfl

/-- The square of the absolute value of `r + s i √(4m-1)/2`. -/
theorem normSq_coords {m : ℤ} (hm : 1 ≤ m) (r s : ℝ) :
    normSq (r + s * (I * (Real.sqrt (4 * m - 1) : ℝ) / 2)) = r ^ 2 + (4 * m - 1) / 4 * s ^ 2 := by
  have hm' : (0 : ℝ) ≤ 4 * m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have e : (r + s * (I * (Real.sqrt (4 * m - 1) : ℝ) / 2) : ℂ) =
      (r : ℝ) + ((s * Real.sqrt (4 * m - 1) / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, normSq_add_mul_I]
  linear_combination s ^ 2 / 4 * Real.sq_sqrt hm'

theorem normSq_emb {m : ℤ} (hm : 1 ≤ m) (z : QuadraticAlgebra ℤ (-m) 1) :
    normSq (emb m hm z) = ((z.re ^ 2 + z.re * z.im + m * z.im ^ 2 : ℤ) : ℝ) := by
  have e : emb m hm z = ((z.re + z.im / 2 : ℝ) : ℂ) +
      ((z.im : ℝ) : ℂ) * (I * (Real.sqrt (4 * m - 1) : ℝ) / 2) := by
    rw [emb_apply, root]; push_cast; ring
  rw [e, normSq_coords hm]
  push_cast
  ring

theorem emb_injective {m : ℤ} (hm : 1 ≤ m) : Function.Injective (emb m hm) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  have h1 := normSq_emb hm z
  rw [h, normSq_zero] at h1
  have h2 : z.re ^ 2 + z.re * z.im + m * z.im ^ 2 = 0 := by exact_mod_cast h1.symm
  have h3 : z.im = 0 := by
    by_contra hi
    nlinarith [sq_nonneg (2 * z.re + z.im), sq_pos_of_ne_zero hi]
  rw [h3] at h2
  exact QuadraticAlgebra.ext (by simpa using h2) h3

/-! ## Minus nineteen -/

section Nineteen

open Arche.Minus19 (R θ N mult pos nz)

/-- The inclusion of `R = ℤ + ℤ θ` in the complex numbers. -/
noncomputable def φ : R →+* ℂ := emb 5 (by norm_num)

theorem normSq_φ (z : R) : normSq (φ z) = N z := normSq_emb (m := 5) (by norm_num) z

/-- A number of the ring that is `t a` with `N(t) < 1` has a smaller norm than `a`. -/
theorem norm_lt {a c : R} (ha : a ≠ 0) {t : ℂ} (h : φ c = t * φ a) (ht : normSq t < 1) :
    N c < N a := by
  have h1 := congrArg normSq h
  rw [normSq_mul, normSq_φ, normSq_φ] at h1
  have h2 : (0 : ℝ) < N a := by exact_mod_cast pos ha
  have h3 : (N c : ℝ) < N a := by rw [h1]; exact mul_lt_of_lt_one_left h2 ht
  exact_mod_cast h3

theorem φ_ne_zero {a : R} (ha : a ≠ 0) : φ a ≠ 0 :=
  (map_ne_zero_iff φ (emb_injective (m := 5) (by norm_num))).mpr ha

/-- Step 1. If `N(z - γ) < 1` for `z = b/a`, then `b - γ a` is not `0` and has a smaller norm than
`a`. -/
theorem near {a b γ : R} (ha : a ≠ 0) (nd : ¬ a ∣ b) (h : normSq (φ b / φ a - φ γ) < 1) :
    b - γ * a ≠ 0 ∧ N (b - γ * a) < N a := by
  refine ⟨fun e => nd ⟨γ, by linear_combination e⟩, norm_lt ha ?_ h⟩
  have := φ_ne_zero ha
  rw [map_sub, map_mul]
  field_simp

/-- Step 2. If no `γ` in the ring has `N(z - γ) < 1`, then some `δ` has `N(2z - δ) < 1`. -/
theorem double_near (z : ℂ) (far : ∀ γ : R, ¬ normSq (z - φ γ) < 1) :
    ∃ δ : R, normSq (2 * z - φ δ) < 1 := by
  have h19 : (0 : ℝ) < Real.sqrt (4 * (5 : ℤ) - 1) := Real.sqrt_pos.mpr (by norm_num)
  -- coordinates of a difference
  have key (x y : ℝ) (m n : ℤ) :
      normSq ((x + y * (I * (Real.sqrt (4 * (5 : ℤ) - 1) : ℝ) / 2) : ℂ) - φ ⟨m, n⟩) =
        (x - n / 2 - m) ^ 2 + 19 / 4 * (y - n) ^ 2 := by
    have h := normSq_coords (m := 5) (by norm_num) (x - n / 2 - m) (y - n)
    have e : (x + y * (I * (Real.sqrt (4 * (5 : ℤ) - 1) : ℝ) / 2) : ℂ) - φ ⟨m, n⟩ =
        ((x - n / 2 - m : ℝ) : ℂ) + ((y - n : ℝ) : ℂ) *
          (I * (Real.sqrt (4 * (5 : ℤ) - 1) : ℝ) / 2) := by
      rw [φ, emb_apply, root]; push_cast; ring
    rw [e, h]; push_cast; ring
  obtain ⟨x, y, hz⟩ : ∃ x y : ℝ,
      z = x + y * (I * (Real.sqrt (4 * (5 : ℤ) - 1) : ℝ) / 2) := by
    refine ⟨z.re, 2 * z.im / Real.sqrt (4 * (5 : ℤ) - 1), ?_⟩
    have h0 : ((Real.sqrt (4 * (5 : ℤ) - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h19.ne'
    conv_lhs => rw [← re_add_im z]
    rw [ofReal_div]
    field_simp
    push_cast
    ring
  -- subtract first a multiple of `θ` and then a whole number
  let n := round y
  let m := round (x - n / 2)
  let r := x - n / 2 - m
  let s := y - n
  have hr : |r| ≤ 1 / 2 := abs_sub_round _
  have hs : |s| ≤ 1 / 2 := abs_sub_round _
  have h1 : 1 ≤ r ^ 2 + 19 / 4 * s ^ 2 := by
    have := far ⟨m, n⟩
    rwa [hz, key, not_lt] at this
  have r2 : r ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  have s2 : 3 / 19 ≤ |s| ^ 2 := by rw [sq_abs]; linarith
  have s39 : 0.39 < |s| := by
    by_contra h
    nlinarith [abs_nonneg s, not_lt.mp h]
  -- `2 s` is near `1` or `-1`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |2 * s - k| ≤ 0.22 := by
    rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at s39 hs
    · exact ⟨1, by rw [abs_le]; push_cast; constructor <;> linarith⟩
    · exact ⟨-1, by rw [abs_le]; push_cast; constructor <;> linarith⟩
  have k2 : (2 * s - k) ^ 2 ≤ 0.22 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  let l := round (2 * r - k / 2)
  have l2 : (2 * r - k / 2 - l) ^ 2 ≤ 1 / 4 := by
    have := abs_sub_round (2 * r - k / 2)
    rw [← sq_abs]; nlinarith [abs_nonneg (2 * r - k / 2 - l)]
  refine ⟨⟨2 * m + l, 2 * n + k⟩, ?_⟩
  have e : 2 * z = ((2 * x : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) *
      (I * (Real.sqrt (4 * (5 : ℤ) - 1) : ℝ) / 2) := by rw [hz]; push_cast; ring
  rw [e, key]
  have e1 : 2 * x - ((2 * n + k : ℤ) : ℝ) / 2 - ((2 * m + l : ℤ) : ℝ) = 2 * r - k / 2 - l := by
    simp only [r]; push_cast; ring
  have e2 : 2 * y - ((2 * n + k : ℤ) : ℝ) = 2 * s - k := by simp only [s]; push_cast; ring
  rw [e1, e2]
  have : (2 * r - k / 2 - l) ^ 2 + 19 / 4 * (2 * s - k) ^ 2 < 0.48 := by linarith
  linarith

/-- Step 3. `θ (1 + θ)` is `1` modulo `2`. -/
theorem θ_mul : θ * (1 + θ) = 1 + 2 * (θ - 3) := by
  linear_combination Arche.Minus19.coordinates.1

/-- Step 3. An element that is not a multiple of `2` has an inverse modulo `2`. -/
theorem inverse_mod_two {δ : R} (h : ¬ 2 ∣ δ) : ∃ ε γ : R, ε * δ = 1 + 2 * γ := by
  obtain ⟨p, q⟩ := δ
  -- the element is `0`, `1`, `θ` or `1 + θ` modulo `2`
  have split (i j : ℤ) (hp : p % 2 = i) (hq : q % 2 = j) :
      (⟨p, q⟩ : R) = i + j * θ + 2 * ⟨p / 2, q / 2⟩ := by
    ext <;> simp [θ] <;> omega
  rcases Int.emod_two_eq_zero_or_one p with hp | hp <;>
    rcases Int.emod_two_eq_zero_or_one q with hq | hq <;>
    have e := split _ _ hp hq <;> rw [e] at h ⊢ <;> push_cast at h ⊢
  · exact absurd ⟨⟨p / 2, q / 2⟩, by ring⟩ h
  · exact ⟨1 + θ, θ - 3 + (1 + θ) * ⟨p / 2, q / 2⟩, by linear_combination θ_mul⟩
  · exact ⟨1, ⟨p / 2, q / 2⟩, by ring⟩
  · exact ⟨θ, θ - 3 + θ * ⟨p / 2, q / 2⟩, by linear_combination θ_mul⟩

/-- Steps 1 to 3. If `a` does not divide `b`, some `a x + b y` is not `0` and has a smaller norm
than `a`. -/
theorem smaller {a b : R} (ha : a ≠ 0) (nd : ¬ a ∣ b) :
    ∃ x y : R, a * x + b * y ≠ 0 ∧ N (a * x + b * y) < N a := by
  by_cases h : ∃ γ : R, normSq (φ b / φ a - φ γ) < 1
  · obtain ⟨γ, h⟩ := h
    have := near ha nd h
    exact ⟨-γ, 1, by rwa [show a * -γ + b * 1 = b - γ * a by ring]⟩
  obtain ⟨δ, hδ⟩ := double_near (φ b / φ a) (not_exists.mp h)
  -- `2 b - δ a = (2 z - δ) a`
  have hlt : N (2 * b - δ * a) < N a := norm_lt ha (by
    have := φ_ne_zero ha
    rw [map_sub, map_mul, map_mul, map_ofNat]
    field_simp) hδ
  by_cases h0 : 2 * b - δ * a = 0
  · have h2 : (2 : R) ≠ 0 := Arche.Minus19.arithmetic.2.2.1.ne_zero
    have hd : ¬ 2 ∣ δ := by
      rintro ⟨c, rfl⟩
      exact nd ⟨c, mul_left_cancel₀ h2 (by linear_combination h0)⟩
    obtain ⟨ε, γ, e⟩ := inverse_mod_two hd
    -- `ε b - γ a` is one half of `a`
    have half : 2 * (a * -γ + b * ε) = a := by linear_combination ε * h0 + a * e
    refine ⟨-γ, ε, fun h => ha (by rw [← half, h, mul_zero]), ?_⟩
    have h4 := congrArg N half
    rw [mult, show N (2 : R) = 4 by norm_num [N]] at h4
    have := pos ha
    omega
  · have e : a * -δ + b * 2 = 2 * b - δ * a := by ring
    exact ⟨-δ, 2, by rwa [e], by rwa [e]⟩

/-- **`ring.euclid.nineteen-principal.proof-double`**. The ring `R` is given by the coordinates in
`c + d θ`; `φ` is its inclusion in `ℂ`. With the function `N(c + d θ) = c² + c d + 5 d²`, which is the
square of the absolute value, it is an almost Euclidean pair, and it is a principal ideal domain. -/
theorem nineteen_principal :
    (∀ c d : ℤ, φ ⟨c, d⟩ = c + d * ((1 + I * (Real.sqrt 19 : ℝ)) / 2)) ∧
    Function.Injective φ ∧
    (∀ c d : ℤ, N ⟨c, d⟩ = c ^ 2 + c * d + 5 * d ^ 2 ∧
      normSq (φ ⟨c, d⟩) = ((c ^ 2 + c * d + 5 * d ^ 2 : ℤ) : ℝ)) ∧
    (∃ δ : R → ℕ, (∀ z, (δ z : ℤ) = N z) ∧ Arche.Almost.Pair δ) ∧
    IsDomain R ∧ IsPrincipalIdealRing R := by
  have nn (z : R) : ((N z).toNat : ℤ) = N z := Int.toNat_of_nonneg (by
    by_cases h : z = 0
    · exact ((nz z).mpr h).ge
    · exact (pos h).le)
  have pair : Arche.Almost.Pair fun z : R => (N z).toNat := by
    refine ⟨fun a => ?_, fun a b hb => ?_, fun a b ha nd => ?_⟩
    · rw [← nz, ← nn a]
      exact Int.natCast_eq_zero.symm
    · have h := nn a
      have h' := nn (a * b)
      have := pos hb
      zify
      rw [h, h', mult]
      nlinarith [nn a, Int.natCast_nonneg (N a).toNat]
    · obtain ⟨x, y, h, hlt⟩ := smaller ha nd
      have := pos h
      exact ⟨x, y, by omega, by omega⟩
  refine ⟨fun c d => ?_, emb_injective (m := 5) (by norm_num), fun c d => ⟨rfl, normSq_φ ⟨c, d⟩⟩,
    ⟨_, nn, pair⟩, inferInstance, Arche.Almost.principal pair⟩
  rw [φ, emb_apply, root]
  norm_num

end Nineteen

/-! ## Minus forty-three -/

section FortyThree

/-- The ring `R = {a + b η}` with `η = (1 + i √43)/2`, by coordinates. -/
abbrev R43 := QuadraticAlgebra ℤ (-11) 1

/-- The number `η`. -/
def η : R43 := ⟨0, 1⟩

/-- `N(a + b η) = a² + a b + 11 b²`. -/
def M (z : R43) : ℤ := z.re ^ 2 + z.re * z.im + 11 * z.im ^ 2

/-- The inclusion of `R` in the complex numbers. -/
noncomputable def ψ : R43 →+* ℂ := emb 11 (by norm_num)

theorem M_mul (x y : R43) : M (x * y) = M x * M y := by
  simp only [M, re_mul, im_mul]
  ring

theorem four_M (z : R43) : 4 * M z = (2 * z.re + z.im) ^ 2 + 43 * z.im ^ 2 := by
  unfold M; ring

/-- Step 1. `N(z) ≥ 11` for `b ≠ 0`, and `N(z) = a²` for `b = 0`. -/
theorem M_cases (z : R43) : 11 ≤ M z ∨ z.im = 0 ∧ M z = z.re ^ 2 := by
  by_cases h : z.im = 0
  · exact Or.inr ⟨h, by simp [M, h]⟩
  · have := sq_pos_of_ne_zero h
    exact Or.inl (by nlinarith [four_M z, sq_nonneg (2 * z.re + z.im)])

theorem M_pos {z : R43} (h : z ≠ 0) : 0 < M z := by
  rcases M_cases z with h1 | ⟨h1, h2⟩
  · omega
  · rw [h2]
    exact sq_pos_of_ne_zero fun h3 => h (QuadraticAlgebra.ext h3 h1)

/-- Step 1. A number of norm less than `4` is `0`, `1` or `-1`. -/
theorem M_small {z : R43} (h : M z < 4) : z = 0 ∨ z = 1 ∨ z = -1 := by
  rcases M_cases z with h1 | ⟨h1, h2⟩
  · omega
  · have l : -1 ≤ z.re := by nlinarith
    have u : z.re ≤ 1 := by nlinarith
    rcases (show z.re = 0 ∨ z.re = 1 ∨ z.re = -1 by omega) with e | e | e
    · exact Or.inl (QuadraticAlgebra.ext e h1)
    · exact Or.inr (Or.inl (QuadraticAlgebra.ext e h1))
    · exact Or.inr (Or.inr (QuadraticAlgebra.ext e (by simpa using h1)))

/-- Step 1. The only units are `1` and `-1`. -/
theorem unit_iff (z : R43) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have hz : z ≠ 0 := by rintro rfl; simp at hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have h1 : M z * M y = 1 := by rw [← M_mul, hy]; simp [M]
    exact (M_small (by nlinarith [M_pos hz, M_pos hy0])).resolve_left hz
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- Step 1. No element has the norm `2` or `3`. -/
theorem M_ne (z : R43) : M z ≠ 2 ∧ M z ≠ 3 := by
  by_cases h : M z < 4
  · rcases M_small h with rfl | rfl | rfl <;> simp [M]
  · omega

/-- The function `δ` makes division with remainder possible. -/
def Division (δ : {z : R43 // z ≠ 0} → ℕ) : Prop :=
  ∀ (b : R43) (a : {z : R43 // z ≠ 0}), ∃ q : R43,
    b - q * a = 0 ∨ ∃ h : b - q * a ≠ 0, δ ⟨b - q * a, h⟩ < δ a

/-- Step 2. An element `z` of least size among those that are neither `0` nor units: one of `c`,
`c - 1`, `c + 1` is a multiple of `z`, for every `c`. -/
theorem exists_side {δ : {z : R43 // z ≠ 0} → ℕ} (H : Division δ) :
    ∃ z : R43, z ≠ 0 ∧ ¬ IsUnit z ∧ ∀ c, z ∣ c ∨ z ∣ c - 1 ∨ z ∣ c + 1 := by
  have h2 : (2 : R43) ≠ 0 := by decide
  have u2 : ¬ IsUnit (2 : R43) := by rw [unit_iff]; decide
  obtain ⟨z, hz, least⟩ := WellFounded.has_min (measure δ).wf {z | ¬ IsUnit z.1} ⟨⟨2, h2⟩, u2⟩
  refine ⟨z.1, z.2, hz, fun c => ?_⟩
  obtain ⟨q, h | ⟨h, hlt⟩⟩ := H c z
  · exact Or.inl ⟨q, by linear_combination h⟩
  · have hu : IsUnit (c - q * z.1) := by
      by_contra hu
      exact least ⟨_, h⟩ hu hlt
    rcases (unit_iff _).mp hu with e | e
    · exact Or.inr (Or.inl ⟨q, by linear_combination e⟩)
    · exact Or.inr (Or.inr ⟨q, by linear_combination e⟩)

/-- Step 3. There is no such `z`. -/
theorem no_side {z : R43} (hz : z ≠ 0) (hu : ¬ IsUnit z)
    (H : ∀ c, z ∣ c ∨ z ∣ c - 1 ∨ z ∣ c + 1) : False := by
  have dvd {c : R43} (h : z ∣ c) : M z ∣ M c := by
    obtain ⟨y, rfl⟩ := h
    exact ⟨M y, M_mul _ _⟩
  have h1 : M z ≠ 1 := fun h => hu ((unit_iff z).mpr ((M_small (by omega)).resolve_left hz))
  have hp := M_pos hz
  have hn := M_ne z
  -- the norm divides `4` or `9`, so it is `4` or `9`
  have h49 : M z = 4 ∨ M z = 9 := by
    have h : M z ∣ 4 ∨ M z ∣ 9 := by
      rcases H 2 with h | h | h
      · exact Or.inl (by simpa [M] using dvd h)
      · rw [show (2 : R43) - 1 = 1 by ring] at h
        exact absurd (isUnit_of_dvd_one h) hu
      · exact Or.inr (by simpa [M, show (2 : R43) + 1 = 3 by ring] using dvd h)
    rcases h with h | h
    · have := Int.le_of_dvd (by norm_num) h
      interval_cases M z <;> simp_all
    · have := Int.le_of_dvd (by norm_num) h
      interval_cases M z <;> simp_all
  have e : M η = 11 ∧ M (η - 1) = 11 ∧ M (η + 1) = 13 := by simp [M, η]
  have h : M z ∣ 11 ∨ M z ∣ 13 := by
    rcases H η with h | h | h
    · exact Or.inl (e.1 ▸ dvd h)
    · exact Or.inl (e.2.1 ▸ dvd h)
    · exact Or.inr (e.2.2 ▸ dvd h)
  rcases h49 with h4 | h4 <;> rw [h4] at h <;> norm_num at h

/-- **`x.ring.euclid.forty-three.solution`**. The ring `R` is given by the coordinates in `a + b η`;
`ψ` is its inclusion in `ℂ`, and the norm is the square of the absolute value. For every function `δ`
from the nonzero elements to the natural numbers there are `b` and `a ≠ 0` such that `b - q a` is
neither `0` nor smaller than `a` for any `q`. The units are `±1`, and no element has the norm `2` or
`3`. -/
theorem forty_three :
    ((∀ a b : ℤ, ψ ⟨a, b⟩ = a + b * (1 / 2 * (1 + I * (Real.sqrt 43 : ℝ)))) ∧
      Function.Injective ψ ∧
      ∀ a b : ℤ, normSq (ψ ⟨a, b⟩) = ((a ^ 2 + a * b + 11 * b ^ 2 : ℤ) : ℝ)) ∧
    ((∀ z : R43, IsUnit z ↔ z = 1 ∨ z = -1) ∧ ∀ z : R43, normSq (ψ z) ≠ 2 ∧ normSq (ψ z) ≠ 3) ∧
    ∀ δ : {z : R43 // z ≠ 0} → ℕ, ∃ (b : R43) (a : {z : R43 // z ≠ 0}),
      ∀ q : R43, ∃ h : b - q * a ≠ 0, ¬ δ ⟨b - q * a, h⟩ < δ a := by
  have hN (z : R43) : normSq (ψ z) = (M z : ℝ) := normSq_emb (m := 11) (by norm_num) z
  refine ⟨⟨fun a b => ?_, emb_injective (m := 11) (by norm_num), fun a b => hN ⟨a, b⟩⟩,
    ⟨unit_iff, fun z => ?_⟩, fun δ => ?_⟩
  · rw [ψ, emb_apply, root, show (4 * ((11 : ℤ) : ℝ) - 1) = 43 by norm_num]
    ring
  · rw [hN]
    exact ⟨by exact_mod_cast (M_ne z).1, by exact_mod_cast (M_ne z).2⟩
  · by_contra H
    push Not at H
    obtain ⟨z, hz, hu, h⟩ := exists_side (δ := δ) fun b a => by
      obtain ⟨q, hq⟩ := H b a
      by_cases h : b - q * a = 0
      · exact ⟨q, Or.inl h⟩
      · exact ⟨q, Or.inr ⟨h, hq h⟩⟩
    exact no_side hz hu h

end FortyThree

end Arche.Lessons.Next.N1Circle.Quadratic
