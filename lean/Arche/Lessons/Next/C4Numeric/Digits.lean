import Mathlib.Data.Int.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Floating-point numbers with `t` digits to the base `β` and rounding to a nearest one, as in
`lin.numeric.floating`, for the examples with three decimal digits.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Digits

/-- The floating-point numbers with `t` digits to the base `β`: `0` and all `± m β ^ e` with an
integer `e` and `β ^ (t - 1) ≤ m < β ^ t`. -/
def Fl (β t : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (m : ℕ) (e : ℤ), β ^ (t - 1) ≤ m ∧ m < β ^ t ∧
    (x = m * (β : ℝ) ^ e ∨ x = -(m * (β : ℝ) ^ e))}

/-- `y` is a number of `Fl β t` that is nearest to `x`. -/
def Nearest (β t : ℕ) (x y : ℝ) : Prop := y ∈ Fl β t ∧ ∀ f ∈ Fl β t, |x - y| ≤ |x - f|

/-- A rule `rd` for rounding: it gives a nearest number for each `x`. How it chooses between two
nearest numbers is left open. -/
def IsRounding (β t : ℕ) (rd : ℝ → ℝ) : Prop := ∀ x, Nearest β t x (rd x)

variable {β t : ℕ}

theorem neg_mem {x : ℝ} (h : x ∈ Fl β t) : -x ∈ Fl β t := by
  rcases h with h | ⟨m, e, h1, h2, h | h⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨m, e, h1, h2, Or.inr (by rw [h])⟩
  · exact Or.inr ⟨m, e, h1, h2, Or.inl (by rw [h, neg_neg])⟩

theorem Nearest.neg {x y : ℝ} (h : Nearest β t x y) : Nearest β t (-x) (-y) := by
  refine ⟨neg_mem h.1, fun f hf => ?_⟩
  have := h.2 _ (neg_mem hf)
  rw [← abs_neg (x - y), ← abs_neg (x - -f)] at this
  convert this using 2 <;> ring

/-- A number of `Fl β t` is at most `β ^ (t - 1) β ^ e` or a multiple of `β ^ e`. -/
theorem grid (hβ : 2 ≤ β) (ht : 1 ≤ t) (e : ℤ) {f : ℝ} (hf : f ∈ Fl β t) :
    f ≤ (β : ℝ) ^ (t - 1) * (β : ℝ) ^ e ∨ ∃ k : ℤ, f = k * (β : ℝ) ^ e := by
  have hb : (1 : ℝ) ≤ β := by exact_mod_cast (by omega : 1 ≤ β)
  have hb0 : (0 : ℝ) < β := by linarith
  rcases hf with rfl | ⟨m, e', -, h2, rfl | rfl⟩
  · exact Or.inl (by positivity)
  · rcases lt_or_ge e' e with h | h
    · left
      have h3 : (m : ℝ) ≤ (β : ℝ) ^ t := by exact_mod_cast h2.le
      calc (m : ℝ) * (β : ℝ) ^ e' ≤ (β : ℝ) ^ t * (β : ℝ) ^ e' := by gcongr
        _ = (β : ℝ) ^ (t - 1) * (β : ℝ) ^ (e' + 1) := by
          obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          rw [zpow_add_one₀ hb0.ne', pow_succ, Nat.add_sub_cancel]; ring
        _ ≤ _ := by gcongr; omega
    · right
      refine ⟨m * (β : ℤ) ^ (e' - e).toNat, ?_⟩
      have : (β : ℝ) ^ e' = (β : ℝ) ^ (e' - e).toNat * (β : ℝ) ^ e := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ hb0.ne']; congr 1; ring
      push_cast
      rw [this]; ring
  · exact Or.inl (le_trans (neg_nonpos.2 (by positivity)) (by positivity))

/-- If `y = m β ^ e` is in `Fl β t` and `x` is nearer to it than `β ^ e / 2`, where `x` and `y`
are at least `β ^ (t - 1) β ^ e`, then `y` is the only nearest number. -/
theorem nearest_iff (hβ : 2 ≤ β) (ht : 1 ≤ t) (e m : ℤ) {x y : ℝ} (hy : y ∈ Fl β t)
    (hm : y = m * (β : ℝ) ^ e) (h1 : (β : ℤ) ^ (t - 1) ≤ m)
    (hx : (β : ℝ) ^ (t - 1) * (β : ℝ) ^ e ≤ x) (hd : |x - y| < (β : ℝ) ^ e / 2) (z : ℝ) :
    Nearest β t x z ↔ z = y := by
  have hb0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have hg : (0 : ℝ) < (β : ℝ) ^ e := by positivity
  have key : ∀ f ∈ Fl β t, f ≠ y → |x - y| < |x - f| := by
    intro f hf hne
    have hmul : ∀ k : ℤ, k ≠ m → |x - y| < |x - k * (β : ℝ) ^ e| := by
      intro k hk
      have h2 : (1 : ℝ) ≤ |(m : ℝ) - k| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk.symm)
      have h3 : |y - k * (β : ℝ) ^ e| = |(m : ℝ) - k| * (β : ℝ) ^ e := by
        rw [hm, ← sub_mul, abs_mul, abs_of_pos hg]
      have h4 := abs_sub_le y x (k * (β : ℝ) ^ e)
      rw [abs_sub_comm y x] at h4
      nlinarith
    rcases grid hβ ht e hf with h | ⟨k, rfl⟩
    · have h5 : |x - f| = x - f := abs_of_nonneg (by linarith)
      rcases eq_or_lt_of_le h1 with h6 | h6
      · have h7 : y = (β : ℝ) ^ (t - 1) * (β : ℝ) ^ e := by rw [hm, ← h6]; push_cast; rfl
        rw [h5, abs_of_nonneg (by linarith)]
        have := lt_of_le_of_ne (h7 ▸ h) hne
        linarith
      · have h7 := hmul ((β : ℤ) ^ (t - 1)) h6.ne
        push_cast at h7
        rw [abs_of_nonneg (sub_nonneg.2 hx)] at h7
        rw [h5]; linarith
    · exact hmul k (by rintro rfl; exact hne hm.symm)
  constructor
  · intro h
    by_contra hne
    exact absurd (h.2 y hy) (not_le.2 (key z h.1 hne))
  · rintro rfl
    exact ⟨hy, fun f hf => by
      by_cases h : f = z
      · rw [h]
      · exact (key f hf h).le⟩

/-- A floating-point number is its own only nearest number. -/
theorem nearest_self {x : ℝ} (hx : x ∈ Fl β t) (z : ℝ) : Nearest β t x z ↔ z = x := by
  constructor
  · intro h
    have := h.2 x hx
    rw [sub_self, abs_zero] at this
    linarith [abs_nonpos_iff.1 this]
  · rintro rfl
    exact ⟨hx, fun f _ => by simp⟩

/-- Each real number has a nearest floating-point number, so rules for rounding exist. -/
theorem exists_nearest (hβ : 2 ≤ β) (ht : 1 ≤ t) (x : ℝ) : ∃ y, Nearest β t x y := by
  have hb0 : (0 : ℝ) < β := by exact_mod_cast (by omega : 0 < β)
  have pos : ∀ x : ℝ, 0 < x → ∃ y, Nearest β t x y := by
    intro x hx
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    set k := Int.log β x
    have hk1 : (β : ℝ) ^ k ≤ x := Int.zpow_log_le_self (by omega) hx
    have hk2 : x < (β : ℝ) ^ (k + 1) := Int.lt_zpow_succ_log_self (by omega) x
    set e : ℤ := k - s
    have hg : (0 : ℝ) < (β : ℝ) ^ e := by positivity
    have e1 : (β : ℝ) ^ k = (β : ℝ) ^ s * (β : ℝ) ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ hb0.ne']; congr 1; simp [e]
    have e2 : (β : ℝ) ^ (k + 1) = (β : ℝ) ^ (s + 1) * (β : ℝ) ^ e := by
      rw [zpow_add_one₀ hb0.ne', e1, pow_succ]; ring
    set m := round (x / (β : ℝ) ^ e)
    have hm := abs_le.1 (abs_sub_round (x / (β : ℝ) ^ e))
    have a1 : (β : ℝ) ^ s ≤ x / (β : ℝ) ^ e := by rw [le_div_iff₀ hg, ← e1]; exact hk1
    have a2 : x / (β : ℝ) ^ e < (β : ℝ) ^ (s + 1) := by rw [div_lt_iff₀ hg, ← e2]; exact hk2
    have m1 : (β : ℤ) ^ s ≤ m := by
      have : ((β : ℤ) ^ s : ℝ) < m + 1 := by push_cast; linarith [hm.2]
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    have m2 : m ≤ (β : ℤ) ^ (s + 1) := by
      have : (m : ℝ) < ((β : ℤ) ^ (s + 1) : ℤ) + 1 := by push_cast; linarith [hm.1]
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    have dist : ∀ j : ℤ, |x - m * (β : ℝ) ^ e| ≤ |x - j * (β : ℝ) ^ e| := by
      intro j
      have h := round_le (x / (β : ℝ) ^ e) j
      have h' : ∀ i : ℝ, |x - i * (β : ℝ) ^ e| = |x / (β : ℝ) ^ e - i| * (β : ℝ) ^ e := by
        intro i
        rw [← abs_of_pos hg, ← abs_mul, abs_of_pos hg, sub_mul, div_mul_cancel₀ _ hg.ne']
      rw [h', h']
      gcongr
    refine ⟨m * (β : ℝ) ^ e, ?_, ?_⟩
    · right
      rcases eq_or_lt_of_le m2 with h | h
      · refine ⟨β ^ s, e + 1, by simp, Nat.pow_lt_pow_right (by omega) (by omega),
          Or.inl ?_⟩
        rw [h, zpow_add_one₀ hb0.ne']; push_cast; ring
      · have h0 : (0 : ℤ) ≤ m := le_trans (by positivity) m1
        lift m to ℕ using h0 with n hn
        exact ⟨n, e, by simpa using (by exact_mod_cast m1 : β ^ s ≤ n), by exact_mod_cast h,
          Or.inl (by simp)⟩
    · intro f hf
      rcases grid hβ ht e hf with h | ⟨j, rfl⟩
      · simp only [Nat.add_sub_cancel] at h
        have h1 := dist ((β : ℤ) ^ s)
        push_cast at h1
        rw [← e1] at h1 h
        rw [abs_of_nonneg (sub_nonneg.2 hk1)] at h1
        rw [abs_of_nonneg (by linarith : 0 ≤ x - f)]
        linarith
      · exact dist j
  rcases lt_trichotomy x 0 with h | rfl | h
  · obtain ⟨y, hy⟩ := pos (-x) (by linarith)
    exact ⟨-y, by simpa using hy.neg⟩
  · exact ⟨0, (nearest_self (Or.inl rfl) 0).2 rfl⟩
  · exact pos x h

theorem exists_rounding (hβ : 2 ≤ β) (ht : 1 ≤ t) : ∃ rd, IsRounding β t rd :=
  ⟨fun x => (exists_nearest hβ ht x).choose, fun x => (exists_nearest hβ ht x).choose_spec⟩

/-! ### Three decimal digits -/

/-- `m 10 ^ e` with `100 ≤ m < 1000` has three digits. -/
theorem mem3 (m : ℕ) (e : ℤ) (h1 : 100 ≤ m) (h2 : m < 1000) {x : ℝ} (h : x = m * (10 : ℝ) ^ e) :
    x ∈ Fl 10 3 :=
  Or.inr ⟨m, e, by simpa using h1, by simpa using h2, Or.inl (by simpa using h)⟩

/-- Rounding with three decimal digits, for a number between `100 · 10 ^ e` and `1000 · 10 ^ e`
that is nearer to `m 10 ^ e` than `10 ^ e / 2`: there is one nearest number, `m 10 ^ e`. -/
theorem near3 (m : ℕ) (e : ℤ) {x y : ℝ} (hy : y ∈ Fl 10 3) (hm : y = m * (10 : ℝ) ^ e)
    (h1 : 100 ≤ m) (hx : 100 * (10 : ℝ) ^ e ≤ x) (hd : |x - y| < (10 : ℝ) ^ e / 2) (z : ℝ) :
    Nearest 10 3 x z ↔ z = y :=
  nearest_iff (by norm_num) (by norm_num) e m hy (by simpa using hm)
    (by norm_num; exact_mod_cast h1) (by norm_num; exact hx) (by simpa using hd) z

theorem IsRounding.fix {rd : ℝ → ℝ} (h : IsRounding β t rd) {x : ℝ} (hx : x ∈ Fl β t) :
    rd x = x := (nearest_self hx _).1 (h x)

end Arche.Lessons.Next.C4Numeric.Digits
