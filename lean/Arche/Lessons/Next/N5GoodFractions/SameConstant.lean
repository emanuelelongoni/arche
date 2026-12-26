import Arche.Lessons.Next.N5GoodFractions.SameEnd
import Arche.Lessons.ContinuedFractions.Pairs

/-!
Numbers with the same end resist equally (`nt.good-fractions.same-constant`). `fractions x c` is the
set of the rational numbers `r`, in lowest terms, with `|x - r| < 1/(c · den(r)²)`.
-/

namespace Arche.Lessons.Next.N5GoodFractions.SameConstant

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.Pairs (fractions fractions_infinite good_iff)
open SameEnd (Unit2 denominator inverted unit_inv)

noncomputable section

/-- The supremum of all `c > 0` for which infinitely many fractions satisfy the inequality. -/
def M (x : ℝ) : EReal := sSup ((fun c : ℝ => (c : EReal)) '' {c | 0 < c ∧ (fractions x c).Infinite})

/-! ### Step 1: the error of the moved fraction -/

/-- The moved fraction is in lowest terms. -/
lemma coprime {a b c d : ℤ} (u : Unit2 a b c d) {x y : ℤ} (h : IsCoprime x y) :
    IsCoprime (a*x + b*y) (c*x + d*y) := by
  obtain ⟨r, s, e⟩ := h
  rcases u with u | u
  · exact ⟨r*d - s*c, s*a - r*b, by linear_combination (r*x + s*y)*u + e⟩
  · exact ⟨s*c - r*d, r*b - s*a, by linear_combination (-(r*x + s*y))*u + e⟩

/-- The square of the denominator of a fraction in lowest terms. -/
lemma den_sq {u v : ℤ} (h : IsCoprime u v) (hv : v ≠ 0) :
    (((u:ℚ)/v).den : ℤ)^2 = v^2 := by
  rcases lt_or_gt_of_ne hv with n | n
  · have := Rat.den_div_eq_of_coprime (a := -u) (b := -v) (by omega)
      (Int.isCoprime_iff_nat_coprime.mp h.neg_neg)
    push_cast at this
    rw [neg_div_neg_eq] at this
    rw [this]; ring
  · rw [Rat.den_div_eq_of_coprime n (Int.isCoprime_iff_nat_coprime.mp h)]

/-- The fraction that the matrix makes of `r`. -/
def move (a b c d : ℤ) (r : ℚ) : ℚ := (a*r + b)/(c*r + d)

variable {a b c d : ℤ}

/-- Step 1. The formula for the error times the square of the denominator. -/
theorem error (u : Unit2 a b c d) {x : ℝ} (n : (c:ℝ)*x + d ≠ 0) {r : ℚ} (hr : (c:ℚ)*r + d ≠ 0) :
    ((move a b c d r).den : ℝ)^2 * |(a*x + b)/(c*x + d) - move a b c d r| =
      (r.den:ℝ)^2 * |x - r| * (|(c:ℝ)*r + d| / |(c:ℝ)*x + d|) := by
  have y0 : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have er : (r.num:ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
  have ev : ((c*r.num + d*r.den : ℤ):ℚ) = r.den * (c*r + d) := by push_cast; rw [er]; ring
  have eu : ((a*r.num + b*r.den : ℤ):ℚ) = r.den * (a*r + b) := by push_cast; rw [er]; ring
  have v0 : c*r.num + d*r.den ≠ 0 := by
    have : ((c*r.num + d*r.den : ℤ):ℚ) ≠ 0 := by rw [ev]; exact mul_ne_zero y0 hr
    exact_mod_cast this
  have em : move a b c d r = ((a*r.num + b*r.den : ℤ):ℚ)/((c*r.num + d*r.den : ℤ):ℚ) := by
    rw [ev, eu, mul_div_mul_left _ _ y0, move]
  have D := den_sq (coprime u (Rat.isCoprime_num_den r)) v0
  rw [← em] at D
  have D' : ((move a b c d r).den : ℝ)^2 = (r.den:ℝ)^2 * ((c:ℝ)*r + d)^2 := by
    have h1 : ((move a b c d r).den : ℚ)^2 = (r.den * (c*r + d))^2 := by
      rw [← ev]; exact_mod_cast D
    have h2 := congrArg (Rat.cast : ℚ → ℝ) h1
    push_cast at h2
    rw [h2]; ring
  have hr' : (c:ℝ)*r + d ≠ 0 := by exact_mod_cast hr
  have F : (a*x + b)/(c*x + d) - ((move a b c d r : ℚ):ℝ) =
      (a*d - b*c)*(x - r)/((c*x + d)*(c*r + d)) := by
    unfold move
    push_cast
    rw [div_sub_div _ _ n hr']
    congr 1; ring
  have one : |(a:ℝ)*d - b*c| = 1 := by
    rcases u with u | u
    · have : (a:ℝ)*d - b*c = 1 := by exact_mod_cast u
      rw [this, abs_one]
    · have : (a:ℝ)*d - b*c = -1 := by exact_mod_cast u
      rw [this, abs_neg, abs_one]
  rw [F, D', abs_div, abs_mul, abs_mul, one, ← sq_abs ((c:ℝ)*r + d)]
  have := abs_ne_zero.mpr n
  have := abs_ne_zero.mpr hr'
  field_simp

/-- Different fractions give different fractions. -/
lemma move_inj (u : Unit2 a b c d) {r s : ℚ} (hr : (c:ℚ)*r + d ≠ 0) (hs : (c:ℚ)*s + d ≠ 0)
    (e : move a b c d r = move a b c d s) : r = s := by
  unfold move at e
  rw [div_eq_div_iff hr hs] at e
  have D : (a:ℚ)*d - b*c ≠ 0 := by
    have : a*d - b*c ≠ 0 := by rcases u with u | u <;> rw [u] <;> norm_num
    exact_mod_cast this
  exact mul_left_cancel₀ D (by linear_combination e)

/-! ### Step 2: the constant does not become smaller -/

/-- The fractions converge to `x`: only finitely many are farther away than `δ`. -/
lemma far {x C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) : {r ∈ fractions x C | δ ≤ |x - r|}.Finite := by
  obtain ⟨B, hB⟩ := exists_nat_gt (1/(C*δ))
  obtain ⟨K, hK⟩ := exists_nat_gt ((|x| + 1/C)*B)
  have inj : Set.InjOn (fun r : ℚ => (r.num, r.den)) {r ∈ fractions x C | δ ≤ |x - r|} := by
    intro r _ s _ e
    simp only [Prod.mk.injEq] at e
    exact Rat.ext e.1 e.2
  refine Set.Finite.of_finite_image
    (((Set.finite_Icc (-(K:ℤ)) K).prod (Set.finite_Iic B)).subset ?_) inj
  rintro _ ⟨r, ⟨h, h'⟩, rfl⟩
  change |x - r| < 1/(C*(r.den:ℝ)^2) at h
  have d1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have dB : (r.den:ℝ) ≤ B := by
    have h1 := h'.trans_lt h
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at hB
    have h2 : (r.den:ℝ) ≤ (r.den:ℝ)^2 := by nlinarith
    have : (r.den:ℝ) * (C*δ) < B * (C*δ) := by nlinarith [mul_pos hC hδ]
    exact (lt_of_mul_lt_mul_right this (by positivity)).le
  have near : |x - r| ≤ 1/C := by
    refine h.le.trans (one_div_le_one_div_of_le hC ?_)
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (r.den:ℝ)^2 by nlinarith) hC.le]
  have size : |(r:ℝ)| ≤ |x| + 1/C := by
    have := abs_sub_abs_le_abs_sub (r:ℝ) x
    rw [abs_sub_comm] at this
    linarith
  have num : |(r.num:ℝ)| ≤ K := by
    have e : (r.num:ℝ) = r * r.den := by exact_mod_cast (Rat.mul_den_eq_num r).symm
    rw [e, abs_mul, Nat.abs_cast]
    refine le_trans ?_ hK.le
    gcongr
  have num' : |r.num| ≤ (K:ℤ) := by exact_mod_cast num
  exact ⟨abs_le.mp num', by exact_mod_cast dB⟩

/-- For `0 < c₁ < c₀` infinitely many fractions for `x` and `c₀` give infinitely many for the moved
number and `c₁`. -/
theorem moved_infinite (u : Unit2 a b c d) {x : ℝ} (n : (c:ℝ)*x + d ≠ 0) {c₀ c₁ : ℝ} (h1 : 0 < c₁)
    (h01 : c₁ < c₀) (H : (fractions x c₀).Infinite) :
    (fractions ((a*x + b)/(c*x + d)) c₁).Infinite := by
  have h0 : 0 < c₀ := h1.trans h01
  have L : 0 < |(c:ℝ)*x + d| := abs_pos.mpr n
  have q1 : 0 < c₀/c₁ - 1 := by rw [sub_pos, one_lt_div h1]; exact h01
  -- the last factor of the first step is near to one
  set m := min 1 (c₀/c₁ - 1)
  have m0 : 0 < m := lt_min one_pos q1
  set δ := |(c:ℝ)*x + d| * m / (|(c:ℝ)| + 1)
  have δ0 : 0 < δ := by positivity
  have cδ : |(c:ℝ)| * δ < |(c:ℝ)*x + d| * m := by
    have : (|(c:ℝ)| + 1) * δ = |(c:ℝ)*x + d| * m := by unfold δ; field_simp
    linarith
  have close (r : ℚ) (hr : |x - r| < δ) : (c:ℚ)*r + d ≠ 0 ∧
      |(c:ℝ)*r + d| / |(c:ℝ)*x + d| ≤ c₀/c₁ := by
    have D : |((c:ℝ)*r + d) - (c*x + d)| < |(c:ℝ)*x + d| * m := by
      rw [show ((c:ℝ)*r + d) - (c*x + d) = -(c*(x - r)) by ring, abs_neg, abs_mul]
      exact (mul_le_mul_of_nonneg_left hr.le (abs_nonneg _)).trans_lt cδ
    constructor
    · intro z
      have z' : (c:ℝ)*r + d = 0 := by exact_mod_cast z
      rw [z', zero_sub, abs_neg] at D
      have := mul_le_mul_of_nonneg_left (min_le_left 1 (c₀/c₁ - 1)) L.le
      linarith
    · rw [div_le_iff₀ L]
      have := mul_le_mul_of_nonneg_left (min_le_right 1 (c₀/c₁ - 1)) L.le
      have := abs_sub_abs_le_abs_sub ((c:ℝ)*r + d) (c*x + d)
      linarith
  have I := H.sdiff (far (x := x) h0 δ0)
  have get {r : ℚ} (hr : r ∈ fractions x c₀ \ {r ∈ fractions x c₀ | δ ≤ |x - r|}) :
      |x - r| < δ := by
    by_contra! h
    exact hr.2 ⟨hr.1, h⟩
  refine (I.image fun r hr s hs e =>
    move_inj u (close r (get hr)).1 (close s (get hs)).1 e).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨z, f⟩ := close r (get hr)
  have g : |x - r| < 1/(c₀*(r.den:ℝ)^2) := hr.1
  have E := error u n z
  have dp : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have dp' : (0:ℝ) < (move a b c d r).den := by exact_mod_cast (move a b c d r).den_pos
  change |(a*x + b)/(c*x + d) - (move a b c d r : ℝ)| < 1/(c₁*((move a b c d r).den:ℝ)^2)
  rw [lt_div_iff₀ (by positivity)] at g ⊢
  have B : (r.den:ℝ)^2 * |x - r| * (|(c:ℝ)*r + d| / |(c:ℝ)*x + d|) ≤
      (r.den:ℝ)^2 * |x - r| * (c₀/c₁) := by gcongr
  have G : c₁ * ((r.den:ℝ)^2 * |x - r| * (c₀/c₁)) = |x - r| * (c₀*(r.den:ℝ)^2) := by
    field_simp
  calc _ = c₁ * (((move a b c d r).den:ℝ)^2 * |(a*x + b)/(c*x + d) - move a b c d r|) := by ring
    _ ≤ c₁ * ((r.den:ℝ)^2 * |x - r| * (c₀/c₁)) := by
      rw [E]; exact mul_le_mul_of_nonneg_left B h1.le
    _ < 1 := by rw [G]; exact g

/-- `M(α) ≥ 1`, in particular the set of the constants is not empty. -/
lemma one_le {x : ℝ} (h : Irrational x) : 1 ≤ M x := by
  refine le_sSup ⟨1, ⟨one_pos, fractions_infinite h fun N => ⟨N, le_rfl, ?_⟩⟩, rfl⟩
  rw [good_iff h one_pos]
  linarith [large h N, ContinuedFractions.Error.beta_nonneg h N]

/-- Step 2. `M(β) ≥ M(α)`. -/
theorem le_moved (u : Unit2 a b c d) {x : ℝ} (n : (c:ℝ)*x + d ≠ 0) :
    M x ≤ M ((a*x + b)/(c*x + d)) := by
  refine sSup_le ?_
  rintro _ ⟨c₀, ⟨h0, H⟩, rfl⟩
  change (c₀:EReal) ≤ _
  refine le_of_forall_lt fun w hw => ?_
  obtain ⟨c₁, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hw
  have h2' : c₁ < c₀ := by exact_mod_cast h2
  have p : 0 < max c₁ (c₀/2) := lt_max_of_lt_right (by linarith)
  have I := moved_infinite u n p (max_lt h2' (by linarith)) H
  refine h1.trans_le (le_trans ?_ (le_sSup ⟨_, ⟨p, I⟩, rfl⟩))
  exact EReal.coe_le_coe_iff.mpr (le_max_left c₁ (c₀/2))

/-- The value `∞` occurs, for the digits `1, 2, 3, …`. -/
lemma infinite_value : ∃ x : ℝ, Irrational x ∧ M x = ⊤ := by
  obtain ⟨x, ⟨-, h⟩, D, -⟩ := ContinuedFractions.EverySequence.everySequence
    (s := fun k => (k:ℤ) + 1) fun k => by push_cast; omega
  refine ⟨x, h, EReal.eq_top_iff_forall_lt _ |>.mpr fun y => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max y 0)
  have n0 : (0:ℝ) < n := (le_max_right y 0).trans_lt hn
  refine lt_of_lt_of_le (b := ((n:ℝ):EReal))
    (by exact_mod_cast (le_max_left y 0).trans_lt hn) (le_sSup ⟨n, ⟨n0, ?_⟩, rfl⟩)
  refine fractions_infinite h fun N => ⟨max N n, le_max_left _ _, ?_⟩
  rw [good_iff h n0]
  have g := gap h (max N n + 1)
  rw [D] at g
  have : (n:ℝ) ≤ (max N n : ℕ) := by exact_mod_cast le_max_right N n
  push_cast at g this
  linarith [ContinuedFractions.Error.beta_nonneg h (max N n)]

/-- nt.good-fractions.same-constant.proof. `M x` is the supremum, in the extended real numbers, of
all `c > 0` for which there are infinitely many fractions `r` in lowest terms with
`|x - r| < 1/(c · den(r)²)`. If `β = (a x + b)/(c x + d)` with integers and `ad - bc = ±1`, then
`M β = M x`. The value is at least `1`, and it can be `∞`. -/
theorem same_constant :
    (∀ x : ℝ, Irrational x → ∀ a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) →
      M ((a*x + b)/(c*x + d)) = M x) ∧
    (∀ x : ℝ, Irrational x → 1 ≤ M x) ∧ ∃ x : ℝ, Irrational x ∧ M x = ⊤ := by
  refine ⟨fun x h a b c d u => le_antisymm ?_ (le_moved u (denominator h u)),
    fun x h => one_le h, infinite_value⟩
  -- Step 3: the inverse matrix
  have n := denominator h u
  have D : (a:ℝ)*d - b*c ≠ 0 := by
    have : a*d - b*c ≠ 0 := by rcases u with u | u <;> rw [u] <;> norm_num
    exact_mod_cast this
  have n' : ((-c:ℤ):ℝ)*((a*x + b)/(c*x + d)) + a ≠ 0 := by
    have : ((-c:ℤ):ℝ)*((a*x + b)/(c*x + d)) + a = (a*d - b*c)/(c*x + d) := by
      push_cast; field_simp; ring
    rw [this]; exact div_ne_zero D n
  have := le_moved (unit_inv u) n'
  rwa [← inverted h u] at this

end
end Arche.Lessons.Next.N5GoodFractions.SameConstant
