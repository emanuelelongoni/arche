import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Admit the half, and twenty-one factors in one way

The proof of `ring.factors.five-half`. The rings `R = {a + b w}`, `w = i √5`, and `R[1/2]` are
subrings of `ℂ`.
-/

namespace Arche.Lessons.Next.N1Circle.FiveHalf

open Complex

/-- The number `w = i √5`. -/
noncomputable def w : ℂ := I * (Real.sqrt 5 : ℝ)

theorem w_sq : w * w = -5 := by
  have h : ((Real.sqrt 5 : ℝ) : ℂ) * (Real.sqrt 5 : ℝ) = 5 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc w * w = (I * I) * (((Real.sqrt 5 : ℝ) : ℂ) * (Real.sqrt 5 : ℝ)) := by unfold w; ring
    _ = -5 := by rw [h, I_mul_I]; ring

/-- The square of the absolute value of `x + y w` is `x² + 5 y²`. -/
theorem normSq_add (x y : ℝ) : normSq (x + y * w) = x ^ 2 + 5 * y ^ 2 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  simp only [w, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  linear_combination y ^ 2 * h

/-- Every complex number is `x + y w` with real `x` and `y`. -/
theorem exists_coords (z : ℂ) : ∃ x y : ℝ, z = x + y * w := by
  have h : Real.sqrt 5 ≠ 0 := by positivity
  refine ⟨z.re, z.im / Real.sqrt 5, ?_⟩
  apply Complex.ext <;> simp [w, h]

theorem coords_unique {a b c d : ℤ} (h : (a + b * w : ℂ) = c + d * w) : a = c ∧ b = d := by
  have e := normSq_add ((a - c : ℤ) : ℝ) ((b - d : ℤ) : ℝ)
  have z : (((a - c : ℤ) : ℝ) : ℂ) + (((b - d : ℤ) : ℝ) : ℂ) * w = 0 := by
    push_cast
    linear_combination h
  rw [z, map_zero] at e
  have e' : (a - c) ^ 2 + 5 * (b - d) ^ 2 = 0 := by exact_mod_cast e.symm
  constructor <;> nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]

/-- The ring `R = {a + b w : a, b ∈ ℤ}`. -/
def R : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * w}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - 5 * (b * d), a * d + b * c, by push_cast; linear_combination b * d * w_sq⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

@[simp] theorem two_R : ((2 : R) : ℂ) = 2 := rfl

/-- The number `a + b w` as an element of `R`. -/
noncomputable def el (a b : ℤ) : R := ⟨a + b * w, a, b, rfl⟩

theorem exists_el (r : R) : ∃ a b, r = el a b := by
  obtain ⟨_, a, b, rfl⟩ := r
  exact ⟨a, b, rfl⟩

/-- The ring `R[1/2] = {z / 2 ^ k : z ∈ R, k ≥ 0}`. -/
def H : Subring ℂ where
  carrier := {z | ∃ (r : R) (k : ℕ), z = r / 2 ^ k}
  mul_mem' := by
    rintro _ _ ⟨r, k, rfl⟩ ⟨s, l, rfl⟩
    exact ⟨r * s, k + l, by push_cast; rw [pow_add, div_mul_div_comm]⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r, k, rfl⟩ ⟨s, l, rfl⟩
    refine ⟨r * 2 ^ l + s * 2 ^ k, k + l, ?_⟩
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, two_R]
    rw [pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨r, k, rfl⟩
    exact ⟨-r, k, by push_cast; ring⟩

@[simp] theorem two_H : ((2 : H) : ℂ) = 2 := rfl

@[simp] theorem five_H : ((5 : H) : ℂ) = 5 := rfl

/-- The inclusion of `R` in `R[1/2]`. -/
def inc : R →+* H := Subring.inclusion fun z hz => ⟨⟨z, hz⟩, 0, by simp⟩

@[simp] theorem inc_coe (r : R) : (inc r : ℂ) = r := rfl

/-- The number `1/2` in `R[1/2]`. -/
noncomputable def half : H := ⟨1 / 2, 1, 1, by simp⟩

theorem two_half : (2 : H) * half = 1 := Subtype.ext (by simp [half])

theorem exists_inc (x : H) : ∃ (r : R) (k : ℕ), 2 ^ k * x = inc r := by
  obtain ⟨_, r, k, rfl⟩ := x
  exact ⟨r, k, Subtype.ext (by simp only [Subring.coe_mul, Subring.coe_pow, two_H, inc_coe]; field_simp)⟩

theorem half_pow_mul (x : H) (k : ℕ) : half ^ k * (2 ^ k * x) = x := by
  rw [← mul_assoc, ← mul_pow, mul_comm half, two_half, one_pow, one_mul]

/-- Every ideal `I ≠ 0` has an element `α ≠ 0` of least absolute value. -/
theorem exists_least {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ ∀ β ∈ I, β ≠ 0 → ‖(α : ℂ)‖ ≤ ‖(β : ℂ)‖ := by
  obtain ⟨β₀, h₀, n₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have nat (r : R) : ∃ n : ℕ, normSq (r : ℂ) = n := by
    obtain ⟨a, b, rfl⟩ := exists_el r
    refine ⟨(a ^ 2 + 5 * b ^ 2).toNat, ?_⟩
    have h : ((a ^ 2 + 5 * b ^ 2).toNat : ℤ) = a ^ 2 + 5 * b ^ 2 := Int.toNat_of_nonneg (by positivity)
    have h' : (((a ^ 2 + 5 * b ^ 2).toNat : ℕ) : ℝ) = (a : ℝ) ^ 2 + 5 * (b : ℝ) ^ 2 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
    rw [h', ← normSq_add]
    simp [el]
  choose n hn using nat
  obtain ⟨α, ⟨hα, α0⟩, least⟩ := WellFounded.has_min (measure n).wf
    {r : R | r ∈ I ∧ r ≠ 0} ⟨β₀, h₀, n₀⟩
  refine ⟨α, hα, α0, fun β hβ β0 => ?_⟩
  have h : n α ≤ n β := not_lt.mp (least β ⟨hβ, β0⟩)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, hn, hn]
  exact_mod_cast h

section Least

variable {I : Ideal R} {α : R}

/-- Step 1. If `N(β/α - γ) < 1`, then `β = γ α`: the number `β - γ α` lies in `I` and has a smaller
absolute value than `α`. -/
theorem eq_of_near (hα : α ∈ I) (α0 : α ≠ 0)
    (least : ∀ β ∈ I, β ≠ 0 → ‖(α : ℂ)‖ ≤ ‖(β : ℂ)‖) {β γ : R} (hβ : β ∈ I)
    (near : normSq ((β : ℂ) / α - γ) < 1) : β = γ * α := by
  have a0 : (α : ℂ) ≠ 0 := fun h => α0 (Subtype.ext h)
  by_contra ne
  have h := least (β - γ * α) (I.sub_mem hβ (I.mul_mem_left γ hα)) (sub_ne_zero.mpr ne)
  have e : ((β - γ * α : R) : ℂ) = ((β : ℂ) / α - γ) * α := by
    push_cast
    field_simp
  rw [e, norm_mul] at h
  have l : ‖(β : ℂ) / α - γ‖ < 1 := by
    rw [normSq_eq_norm_sq] at near
    exact (sq_lt_one_iff₀ (norm_nonneg _)).mp near
  exact absurd h (not_le.mpr (mul_lt_of_lt_one_left (norm_pos_iff.mpr a0) l))

/-- Step 2. If `x + y w` is far from `0`, then `2 (x + y w)` is near a point of `R`. -/
theorem double_near {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2)
    (far : 1 ≤ x ^ 2 + 5 * y ^ 2) :
    ∃ m n : ℤ, (2 * x - m) ^ 2 + 5 * (2 * y - n) ^ 2 ≤ 0.538 := by
  have x2 : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have y2 : 3 / 20 ≤ |y| ^ 2 := by rw [sq_abs]; linarith
  have y38 : 0.38 < |y| := by
    by_contra h
    nlinarith [abs_nonneg y, not_lt.mp h]
  have m := abs_sub_round (2 * x)
  have m2 : (2 * x - round (2 * x)) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (2 * x - round (2 * x))]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |2 * y - n| ≤ 0.24 := by
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at y38 hy
    · exact ⟨1, by rw [abs_le]; push_cast; constructor <;> linarith⟩
    · exact ⟨-1, by rw [abs_le]; push_cast; constructor <;> linarith⟩
  have n2 : (2 * y - n) ^ 2 ≤ 0.24 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
  exact ⟨round (2 * x), n, by linarith⟩

/-- Part (a). `2 β` is a multiple of `α`. -/
theorem dvd_two_mul (hα : α ∈ I) (α0 : α ≠ 0)
    (least : ∀ β ∈ I, β ≠ 0 → ‖(α : ℂ)‖ ≤ ‖(β : ℂ)‖) {β : R} (hβ : β ∈ I) : α ∣ 2 * β := by
  obtain ⟨x, y, hz⟩ := exists_coords ((β : ℂ) / α)
  let γ := el (round x) (round y)
  have e : (β : ℂ) / α - γ = ((x - round x : ℝ) : ℂ) + ((y - round y : ℝ) : ℂ) * w := by
    rw [hz]; simp only [γ, el]; push_cast; ring
  by_cases near : normSq ((β : ℂ) / α - γ) < 1
  · exact ⟨2 * γ, by rw [eq_of_near hα α0 least hβ near]; ring⟩
  · rw [e, normSq_add, not_lt] at near
    obtain ⟨m, n, h⟩ := double_near (abs_sub_round x) (abs_sub_round y) near
    refine ⟨2 * γ + el m n, ?_⟩
    rw [mul_comm α]
    refine eq_of_near hα α0 least (I.mul_mem_left 2 hβ) ?_
    have e2 : ((2 * β : R) : ℂ) / α - ((2 * γ + el m n : R) : ℂ) =
        ((2 * (x - round x) - m : ℝ) : ℂ) + ((2 * (y - round y) - n : ℝ) : ℂ) * w := by
      have : ((2 * β : R) : ℂ) / α - ((2 * γ + el m n : R) : ℂ) =
          2 * ((β : ℂ) / α - γ) - (m + n * w) := by
        simp only [el]; push_cast [two_R]; ring
      rw [this, e]; push_cast; ring
    rw [e2, normSq_add]
    exact h.trans_lt (by norm_num)

end Least

/-- Step 3. Every ideal `J` of `R[1/2]` has one generator. -/
theorem principal (J : Ideal H) : ∃ g, J = Ideal.span {g} := by
  by_cases hJ : J = ⊥
  · exact ⟨0, by simp [hJ]⟩
  let I : Ideal R := J.comap inc
  have mem (x : H) (hx : x ∈ J) : ∃ β ∈ I, ∃ k : ℕ, x = half ^ k * inc β := by
    obtain ⟨r, k, e⟩ := exists_inc x
    refine ⟨r, ?_, k, by rw [← e, half_pow_mul]⟩
    change inc r ∈ J
    exact e ▸ J.mul_mem_left _ hx
  have hI : I ≠ ⊥ := by
    intro h
    refine hJ (eq_bot_iff.mpr fun x hx => ?_)
    obtain ⟨β, hβ, k, rfl⟩ := mem x hx
    rw [h, Ideal.mem_bot] at hβ
    simp [hβ]
  obtain ⟨α, hα, α0, least⟩ := exists_least hI
  refine ⟨inc α, le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hα)⟩
  obtain ⟨β, hβ, k, rfl⟩ := mem x hx
  obtain ⟨δ, e⟩ := dvd_two_mul hα α0 least hβ
  refine Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr ⟨half * inc δ, ?_⟩)
  calc inc β = half * inc (2 * β) := by
        rw [map_mul, map_ofNat, ← mul_assoc, mul_comm half, two_half, one_mul]
    _ = inc α * (half * inc δ) := by rw [e, map_mul]; ring

instance : IsPrincipalIdealRing H := ⟨fun J => ⟨principal J⟩⟩

/-- Step 4. In `R` the number `a + b w` is a multiple of `c + w` exactly if `c² + 5` divides
`a - c b`. For `c = 1` this is `R/(1+w) = ℤ/6`, for `c = 3` it is `R/(3+w) = ℤ/14`. -/
theorem dvd_el_iff (c a b : ℤ) : el c 1 ∣ el a b ↔ c ^ 2 + 5 ∣ a - c * b := by
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨x, y, rfl⟩ := exists_el r
    have h := congrArg (Subtype.val : R → ℂ) e
    have h' : (a + b * w : ℂ) = ((c * x - 5 * y : ℤ) : ℂ) + ((x + c * y : ℤ) : ℂ) * w := by
      simp only [el, Subring.coe_mul] at h
      rw [h]; push_cast; linear_combination y * w_sq
    obtain ⟨rfl, rfl⟩ := coords_unique h'
    exact ⟨-y, by ring⟩
  · rintro ⟨k, e⟩
    refine ⟨el (c * k + b) (-k), Subtype.ext ?_⟩
    have ha : (a : ℂ) = (c ^ 2 + 5) * k + c * b := by
      have : a = (c ^ 2 + 5) * k + c * b := by linarith
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    simp only [el, Subring.coe_mul]
    rw [ha]; push_cast; linear_combination k * w_sq

theorem el_mul (a b c d : ℤ) : el a b * el c d = el (a * c - 5 * (b * d)) (a * d + b * c) :=
  Subtype.ext (by simp only [el, Subring.coe_mul]; push_cast; linear_combination b * d * w_sq)

/-- Step 4. If `2` is made a unit, `ℤ/2p` becomes `ℤ/p`: in `R[1/2]` the number `a + b w` is a
multiple of `c + w` exactly if the odd prime `p` divides `a - c b`. -/
theorem inc_dvd_iff {c p : ℤ} (hp : Prime p) (h2 : ¬ p ∣ 2) (hc : c ^ 2 + 5 = 2 * p) (a b : ℤ) :
    inc (el c 1) ∣ inc (el a b) ↔ p ∣ a - c * b := by
  constructor
  · rintro ⟨x, e⟩
    obtain ⟨r, k, hr⟩ := exists_inc x
    have h : el c 1 ∣ el (2 ^ k * a) (2 ^ k * b) := by
      refine ⟨r, Subtype.ext ?_⟩
      have h := congrArg (fun y : H => (2 ^ k * y : H)) e
      rw [mul_left_comm, hr] at h
      have := congrArg (Subtype.val : H → ℂ) h
      simp only [el, Subring.coe_mul, inc_coe, Subring.coe_pow] at this ⊢
      push_cast at this ⊢
      rw [← this]
      change _ = (2 : ℂ) ^ k * _
      ring
    rw [dvd_el_iff, hc] at h
    have h' : p ∣ 2 ^ k * (a - c * b) := (dvd_mul_left p 2).trans (by convert h using 1; ring)
    exact (hp.dvd_or_dvd h').resolve_left fun h => h2 (hp.dvd_of_dvd_pow h)
  · rintro h
    have h' : el c 1 ∣ el (2 * a) (2 * b) := by
      rw [dvd_el_iff, hc]
      convert mul_dvd_mul_left 2 h using 1; ring
    have e : inc (el a b) = half * inc (el (2 * a) (2 * b)) :=
      Subtype.ext (by simp only [half, el, Subring.coe_mul, inc_coe]; push_cast; ring)
    exact e ▸ (map_dvd inc h').mul_left _

/-- Step 4. So `c + w` is prime in `R[1/2]`, because `a + b w ↦ a - c b` respects products modulo
`p`. -/
theorem prime_el {c p : ℤ} (hp : Prime p) (h2 : ¬ p ∣ 2) (hc : c ^ 2 + 5 = 2 * p) :
    Prime (inc (el c 1)) := by
  have half_dvd (x : H) (k : ℕ) (r : R) (e : 2 ^ k * x = inc r) (h : inc (el c 1) ∣ inc r) :
      inc (el c 1) ∣ x := by
    rw [← half_pow_mul x k, e]
    exact h.mul_left _
  refine ⟨fun h => ?_, fun h => ?_, fun x y h => ?_⟩
  · have h1 := (inc_dvd_iff hp h2 hc 1 0).mp ?_
    · exact hp.not_isUnit (isUnit_of_dvd_one (by simpa using h1))
    · have e : el c 1 = 0 := Subtype.ext (congrArg (Subtype.val : H → ℂ) h)
      have : (c + (1 : ℤ) * w : ℂ) = ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * w := by
        simpa [el] using congrArg (Subtype.val : R → ℂ) e
      exact absurd (coords_unique this).2 one_ne_zero
  · have h1 := (inc_dvd_iff hp h2 hc 1 0).mp (h.dvd)
    exact hp.not_isUnit (isUnit_of_dvd_one (by simpa using h1))
  · obtain ⟨r, k, hr⟩ := exists_inc x
    obtain ⟨s, l, hs⟩ := exists_inc y
    obtain ⟨a, b, rfl⟩ := exists_el r
    obtain ⟨a', b', rfl⟩ := exists_el s
    have h' : inc (el c 1) ∣ inc (el a b * el a' b') := by
      rw [map_mul, ← hr, ← hs]
      exact (h.mul_left (2 ^ k * 2 ^ l)).trans (dvd_of_eq (by ring))
    rw [el_mul, inc_dvd_iff hp h2 hc] at h'
    have m : p ∣ (a - c * b) * (a' - c * b') := by
      have : (a - c * b) * (a' - c * b') =
          (a * a' - 5 * (b * b') - c * (a * b' + b * a')) + p * (2 * (b * b')) := by
        linear_combination b * b' * hc
      rw [this]
      exact dvd_add h' (dvd_mul_right _ _)
    rcases hp.dvd_or_dvd m with h | h
    · exact Or.inl (half_dvd x k _ hr ((inc_dvd_iff hp h2 hc a b).mpr h))
    · exact Or.inr (half_dvd y l _ hs ((inc_dvd_iff hp h2 hc a' b').mpr h))

/-- The number `w` in `R[1/2]`. -/
noncomputable def wH : H := inc (el 0 1)

theorem wH_sq : wH * wH = -5 := Subtype.ext (by simp [wH, el, w_sq])

theorem inc_el (c : ℤ) : inc (el c 1) = c + wH := Subtype.ext (by simp [wH, el])

theorem prime_neg {x : H} (h : Prime x) : Prime (-x) :=
  (show Associated x (-x) from ⟨-1, by simp⟩).prime h

/-- `ring.factors.five-half`, all parts. -/
theorem fiveHalf :
    -- (a), and there is such an `α`
    (∀ I : Ideal R, I ≠ ⊥ →
      (∃ α ∈ I, α ≠ 0 ∧ ∀ β ∈ I, β ≠ 0 → ‖(α : ℂ)‖ ≤ ‖(β : ℂ)‖) ∧
      ∀ α ∈ I, α ≠ 0 → (∀ β ∈ I, β ≠ 0 → ‖(α : ℂ)‖ ≤ ‖(β : ℂ)‖) → ∀ β ∈ I, α ∣ 2 * β) ∧
    -- (b)
    ((∀ J : Ideal H, ∃ g, J = Ideal.span {g}) ∧ UniqueFactorizationMonoid H) ∧
    -- (c)
    (Prime (1 + wH) ∧ Prime (1 - wH) ∧ Prime (3 + wH) ∧ Prime (3 - wH)) ∧
    (2 * half = 1 ∧ 3 = half * (1 + wH) * (1 - wH) ∧ 7 = half * (3 + wH) * (3 - wH) ∧
      1 - 2 * wH = -half * (1 + wH) * (3 + wH) ∧ 1 + 2 * wH = -half * (1 - wH) * (3 - wH)) ∧
    ((21 : H) = 3 * 7 ∧ (21 : H) = (1 + 2 * wH) * (1 - 2 * wH)) := by
  have p3 : Prime (3 : ℤ) := by norm_num
  have p7 : Prime (7 : ℤ) := by norm_num
  have a := prime_el (c := 1) p3 (by norm_num) (by norm_num)
  have b := prime_neg (prime_el (c := -1) p3 (by norm_num) (by norm_num))
  have c := prime_el (c := 3) p7 (by norm_num) (by norm_num)
  have d := prime_neg (prime_el (c := -3) p7 (by norm_num) (by norm_num))
  rw [inc_el] at a b c d
  have h := two_half
  have s := wH_sq
  refine ⟨fun I hI => ⟨exists_least hI, fun α hα α0 least β hβ => dvd_two_mul hα α0 least hβ⟩,
    ⟨principal, inferInstance⟩, ⟨by simpa using a, ?_, by simpa using c, ?_⟩,
    ⟨h, ?_, ?_, ?_, ?_⟩, by norm_num, by linear_combination 4 * s⟩
  · convert b using 1; push_cast; ring
  · convert d using 1; push_cast; ring
  · linear_combination half * s - 3 * h
  · linear_combination half * s - 7 * h
  · linear_combination half * s + (2 * wH - 1) * h
  · linear_combination half * s - (2 * wH + 1) * h

end Arche.Lessons.Next.N1Circle.FiveHalf
