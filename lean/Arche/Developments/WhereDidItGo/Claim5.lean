import Arche.Lessons.First.G1Affine.LinesWitnesses
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim5

open Arche.Lessons.First.G1Affine.Lines
open Arche.Lessons.First.G1Affine.LinesConverse
open Arche.Lessons.First.G1Affine.LinesWitnesses
open Filter Topology

/-!
Certificate for the claim `m5` of `dev.geo.affine.lines.where-did-it-go`, stated in the section
"Numbers that can move".
-/

theorem sq_root : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- The numbers `a` and `b` are determined by `a + b √2`, because `√2` is irrational. -/
theorem form_unique {a b c d : ℚ} (h : (a : ℝ) + b * √2 = c + d * √2) : a = c ∧ b = d := by
  have hb : b = d := by
    by_contra hne
    have h1 : ((b - d : ℚ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
    refine irrational_sqrt_two ⟨(c - a) / (b - d), ?_⟩
    rw [Rat.cast_div, div_eq_iff h1]
    push_cast
    linear_combination -h
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

/-- `F` is the set of all real numbers `a + b √2` with rational `a`, `b`. That it is a field is
proved here: it is a subfield of `ℝ`. -/
def F : Subfield ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + 2 * b * d, a * d + b * c, by
      push_cast; linear_combination (b * d : ℝ) * sq_root⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h0 : (a : ℝ) + b * √2 = 0
    · exact ⟨0, 0, by rw [h0]; simp⟩
    -- `(a + b √2) (a - b √2) = a² - 2 b²`, and this is not 0
    have h1 : (a : ℝ) - b * √2 ≠ 0 := by
      intro h
      have h2 : (a : ℝ) + (-b : ℚ) * √2 = (0 : ℚ) + (0 : ℚ) * √2 := by
        push_cast; linear_combination h
      obtain ⟨h3, h4⟩ := form_unique h2
      exact h0 (by rw [h3, neg_eq_zero.1 h4]; simp)
    have h2 : ((a : ℝ) + b * √2) * (a - b * √2) = a ^ 2 - 2 * b ^ 2 := by
      linear_combination -(b ^ 2 : ℝ) * sq_root
    have h3 : (a : ℝ) ^ 2 - 2 * b ^ 2 ≠ 0 := h2 ▸ mul_ne_zero h0 h1
    refine ⟨a / (a ^ 2 - 2 * b ^ 2), -b / (a ^ 2 - 2 * b ^ 2), ?_⟩
    push_cast
    refine inv_eq_of_mul_eq_one_right ?_
    calc ((a : ℝ) + b * √2) * (a / (a ^ 2 - 2 * b ^ 2) + -b / (a ^ 2 - 2 * b ^ 2) * √2)
        = (a + b * √2) * (a - b * √2) / (a ^ 2 - 2 * b ^ 2) := by ring
      _ = 1 := by rw [h2, div_self h3]

theorem mem_F (x : ℝ) : x ∈ F ↔ ∃ a b : ℚ, x = a + b * √2 := Iff.rfl

/-- The element `a + b √2` of `F`. -/
noncomputable def el (a b : ℚ) : F := ⟨a + b * √2, a, b, rfl⟩

theorem el_surj (x : F) : ∃ a b : ℚ, x = el a b := by
  obtain ⟨_, a, b, rfl⟩ := x
  exact ⟨a, b, rfl⟩

theorem el_inj {a b c d : ℚ} (h : el a b = el c d) : a = c ∧ b = d :=
  form_unique (congrArg Subtype.val h)

theorem el_add (a b c d : ℚ) : el a b + el c d = el (a + c) (b + d) :=
  Subtype.ext (by simp only [el, Subfield.coe_add]; push_cast; ring)

theorem el_mul (a b c d : ℚ) : el a b * el c d = el (a * c + 2 * b * d) (a * d + b * c) :=
  Subtype.ext (by
    simp only [el, Subfield.coe_mul]; push_cast; linear_combination (b * d : ℝ) * sq_root)

/-- The rational number `a` in the form `a + 0 √2`. -/
noncomputable def ra (x : F) : ℚ := (el_surj x).choose

/-- The rational number `b` in the form `a + b √2`. -/
noncomputable def ir (x : F) : ℚ := (el_surj x).choose_spec.choose

theorem eq_el (x : F) : x = el (ra x) (ir x) := (el_surj x).choose_spec.choose_spec

/-- The map `a + b √2 ↦ a - b √2`. -/
noncomputable def flip (x : F) : F := el (ra x) (-ir x)

theorem flip_el (a b : ℚ) : flip (el a b) = el a (-b) := by
  obtain ⟨h1, h2⟩ := el_inj (eq_el (el a b))
  rw [flip, ← h1, ← h2]

/-- The same map as an automorphism of the field `F`. -/
noncomputable def sigma : F ≃+* F where
  toFun := flip
  invFun := flip
  left_inv x := by
    obtain ⟨a, b, rfl⟩ := el_surj x
    rw [flip_el, flip_el, neg_neg]
  right_inv x := by
    obtain ⟨a, b, rfl⟩ := el_surj x
    rw [flip_el, flip_el, neg_neg]
  map_mul' x y := by
    obtain ⟨a, b, rfl⟩ := el_surj x
    obtain ⟨c, d, rfl⟩ := el_surj y
    rw [el_mul, flip_el, flip_el, flip_el, el_mul]
    congr 1 <;> ring
  map_add' x y := by
    obtain ⟨a, b, rfl⟩ := el_surj x
    obtain ⟨c, d, rfl⟩ := el_surj y
    rw [el_add, flip_el, flip_el, flip_el, el_add]
    congr 1
    ring

theorem sigma_el (a b : ℚ) : sigma (el a b) = el a (-b) := flip_el a b

/-- The element `√2` of `F`. -/
noncomputable def root : F := el 0 1

theorem root_val : (root : ℝ) = √2 := by simp [root, el]

theorem sigma_root : sigma root = -root := by
  rw [root, sigma_el]
  exact Subtype.ext (by simp [el])

theorem root_ne : root ≠ 0 := fun h => by
  have h1 := congrArg Subtype.val h
  rw [root_val] at h1
  exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne' h1

/-- If `√2` were `y²` with `y` in `F`, then `-√2 = σ(y)²` would not be negative. -/
theorem root_not_square : ¬ ∃ y : F, root = y ^ 2 := by
  rintro ⟨y, hy⟩
  have h1 : -root = sigma y ^ 2 := by rw [← map_pow, ← hy, sigma_root]
  have h2 : -√2 = (sigma y : ℝ) ^ 2 := by
    rw [← root_val]
    exact congrArg Subtype.val h1
  have h3 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  nlinarith [sq_nonneg (sigma y : ℝ)]

section Lines
variable {K : Type*} [Field K]

/-- The lines of the plane `K²` are the sets `y = m x + c` and `x = c`. -/
theorem isLine_iff (s : Set (K × K)) : IsLine K s ↔
    (∃ m c : K, s = {p | p.2 = m * p.1 + c}) ∨ ∃ c : K, s = {p | p.1 = c} := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨v, w⟩, hv, rfl⟩
    by_cases h : v = 0
    · subst h
      have hw : w ≠ 0 := fun h => hv (by rw [h]; rfl)
      refine Or.inr ⟨a, Set.ext fun ⟨x, y⟩ => ?_⟩
      simp only [line, Set.mem_ofPred_eq, vadd_eq_add, Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul, mul_zero, zero_add]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨(y - b) / w, h, by field_simp; ring⟩⟩
    · refine Or.inl ⟨w / v, b - w / v * a, Set.ext fun ⟨x, y⟩ => ?_⟩
      simp only [line, Set.mem_ofPred_eq, vadd_eq_add, Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul]
      constructor
      · rintro ⟨t, rfl, rfl⟩
        field_simp
        ring
      · rintro rfl
        exact ⟨(x - a) / v, by field_simp; ring, by field_simp; ring⟩
  · rintro (⟨m, c, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨(0, c), (1, m), by simp, Set.ext fun ⟨x, y⟩ => ?_⟩
      simp only [line, Set.mem_ofPred_eq, vadd_eq_add, Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul, mul_one, add_zero]
      exact ⟨fun h => ⟨x, rfl, by rw [h, mul_comm]⟩, by rintro ⟨t, rfl, rfl⟩; ring⟩
    · refine ⟨(c, 0), (0, 1), by simp, Set.ext fun ⟨x, y⟩ => ?_⟩
      simp only [line, Set.mem_ofPred_eq, vadd_eq_add, Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem image_slope (σ : K ≃+* K) (m c : K) :
    both σ '' {p | p.2 = m * p.1 + c} = {p | p.2 = σ m * p.1 + σ c} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, h, h1⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    change b = m * a + c at h
    change σ b = σ m * σ a + σ c
    rw [h, map_add, map_mul]
  · intro h
    change y = σ m * x + σ c at h
    refine ⟨(σ.symm x, m * σ.symm x + c), rfl, ?_⟩
    rw [h]
    simp [both]

theorem image_vertical (σ : K ≃+* K) (c : K) :
    both σ '' {p | p.1 = c} = {p | p.1 = σ c} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, b⟩, h, h1⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    exact congrArg σ h
  · intro h
    change x = σ c at h
    refine ⟨(c, σ.symm y), rfl, ?_⟩
    rw [h]
    simp [both]

end Lines

theorem val_pow (x : F) (n : ℕ) : ((x ^ n : F) : ℝ) = (x : ℝ) ^ n := rfl

theorem one_lt_root : 1 < √2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem root_lt_two : √2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The claim `m5`. -/
theorem certificate :
    -- `F`, a subfield of `ℝ`, is the set of all `a + b √2` with rational `a`, `b`
    ((∀ x : ℝ, x ∈ F ↔ ∃ a b : ℚ, x = a + b * √2) ∧
      -- every element has exactly one such form
      (∀ x : F, ∃! p : ℚ × ℚ, (x : ℝ) = p.1 + p.2 * √2)) ∧
    -- there are the element `r = √2` of `F` and a map `σ` of `F` to itself such that
    ∃ (r : F) (σ : F → F), (r : ℝ) = √2 ∧
      -- `r` is not a square in `F`
      (¬ ∃ y : F, r = y ^ 2) ∧
      -- `σ(a + b √2) = a - b √2`
      (∀ (x : F) (a b : ℚ), (x : ℝ) = a + b * √2 → (σ x : ℝ) = a - b * √2) ∧
      -- `σ` is a bijection and respects sums and products
      Function.Bijective σ ∧ (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ x y, σ (x * y) = σ x * σ y) ∧
      -- the map `(x, y) ↦ (σ x, σ y)` of `F²`
      (∀ f : F × F → F × F, (∀ x y, f (x, y) = (σ x, σ y)) →
        -- is a bijection that sends lines onto lines
        Function.Bijective f ∧ KeepsLines F F f ∧
        -- the lines are the sets `y = m x + c` and `x = c`, and go to the lines named in the claim
        (∀ s : Set (F × F), IsLine F s ↔
          (∃ m c : F, s = {p | p.2 = m * p.1 + c}) ∨ ∃ c : F, s = {p | p.1 = c}) ∧
        (∀ m c : F, f '' {p | p.2 = m * p.1 + c} = {p | p.2 = σ m * p.1 + σ c}) ∧
        (∀ c : F, f '' {p | p.1 = c} = {p | p.1 = σ c}) ∧
        -- it fixes the points with rational coordinates and sends `(√2, 0)` to `(-√2, 0)`
        (∀ a b : ℚ, f ((a : F), (b : F)) = ((a : F), (b : F))) ∧ f (r, 0) = (-r, 0) ∧
        -- it is not affine
        ¬ IsAffine F f) ∧
      -- `σ((√2 - 1)^n) = (-√2 - 1)^n`
      (∀ n : ℕ, σ ((r - 1) ^ n) = (-r - 1) ^ n) ∧
      -- the first tends to 0, the absolute value of the second to infinity
      Tendsto (fun n : ℕ => (((r - 1) ^ n : F) : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => |(((-r - 1) ^ n : F) : ℝ)|) atTop atTop ∧
    -- complex conjugation of both coordinates of `ℂ²`: a bijection that sends complex lines onto
    -- complex lines and is not affine
    ∀ f : ℂ × ℂ → ℂ × ℂ, (∀ z w, f (z, w) = (star z, star w)) →
      Function.Bijective f ∧ KeepsLines ℂ ℂ f ∧ ¬ IsAffine ℂ f := by
  refine ⟨⟨mem_F, fun x => ?_⟩, root, sigma, root_val, root_not_square, fun x a b h => ?_,
    sigma.bijective, map_add sigma, map_mul sigma, fun f hf => ?_, fun n => ?_, ?_, ?_,
    fun f hf => ?_⟩
  · obtain ⟨a, b, h⟩ := x.2
    refine ⟨(a, b), h, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := form_unique (hp.symm.trans h)
    exact Prod.ext h1 h2
  · obtain rfl : x = el a b := Subtype.ext h
    rw [sigma_el]
    simp only [el]
    push_cast
    ring
  · obtain rfl : f = both sigma := funext fun p => hf p.1 p.2
    refine ⟨both_bijective _, both_keepsLines _, isLine_iff, image_slope _, image_vertical _,
      fun a b => ?_, ?_, both_not_affine sigma (a := root) ?_⟩
    · rw [hf, map_ratCast, map_ratCast]
    · rw [hf, sigma_root, map_zero]
    · rw [sigma_root]
      exact fun h => root_ne (self_eq_neg.1 h.symm)
  · rw [map_pow, map_sub, map_one, sigma_root]
  · simp only [val_pow, Subfield.coe_sub, Subfield.coe_one, root_val]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [one_lt_root])
      (by linarith [root_lt_two])
  · simp only [val_pow, Subfield.coe_sub, Subfield.coe_neg, Subfield.coe_one, root_val,
      abs_pow]
    refine tendsto_pow_atTop_atTop_of_one_lt ?_
    rw [abs_of_neg] <;> linarith [one_lt_root]
  · obtain rfl : f = conjBoth := funext fun p => hf p.1 p.2
    exact ⟨conjBoth_bijective, conjBoth_keepsLines, conjBoth_not_affine⟩

end Arche.Developments.WhereDidItGo.Claim5
