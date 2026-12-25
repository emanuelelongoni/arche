import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SameNumber.Claim5

open Function

/-!
Certificate for the claim `m5` of `dev.comb.tally.rules.same-number`, stated in the problems "Division
for nothing" and "Room for one more point". `ZMod 7` is the ring of the remainders on division by `7`.
-/

/-- `f` is the map of the problem "Room for one more point": `0` goes to `1/2`, `1/n` goes to
`1/(n + 1)` for each whole number `n ≥ 2`, and every other `x` with `0 ≤ x < 1` stays. -/
def Shift (f : ℝ → ℝ) : Prop :=
  f 0 = 1 / 2 ∧ (∀ n : ℕ, 2 ≤ n → f (1 / n) = 1 / (n + 1)) ∧
    ∀ x : ℝ, 0 ≤ x → x < 1 → x ≠ 0 → (∀ n : ℕ, 2 ≤ n → x ≠ 1 / n) → f x = x

/-- There is such a map. -/
theorem exists_shift : ∃ f, Shift f := by
  classical
  refine ⟨fun x => if x = 0 then 1 / 2 else if ∃ n : ℕ, 2 ≤ n ∧ x = 1 / n then x / (1 + x) else x,
    by simp, fun n hn => ?_, fun x _ _ h0 h => ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 / n : ℝ) ≠ 0 := by positivity
    have h2 : ∃ k : ℕ, 2 ≤ k ∧ (1 / n : ℝ) = 1 / k := ⟨n, hn, rfl⟩
    simp only [ite_eq_right h1, ite_eq_left h2]
    field_simp
  · have h2 : ¬ ∃ n : ℕ, 2 ≤ n ∧ x = 1 / n := fun ⟨n, hn, e⟩ => h n hn e
    simp only [ite_eq_right h0, ite_eq_right h2]

/-- Every such map matches `0 ≤ x < 1` with `0 < x < 1`. -/
theorem Shift.bijOn {f : ℝ → ℝ} (hf : Shift f) : Set.BijOn f (Set.Ico 0 1) (Set.Ioo 0 1) := by
  obtain ⟨h0, h1, h2⟩ := hf
  -- the row is `r 1 = 0` and `r n = 1 / n` for `n ≥ 2`; `f` sends `r n` to `1 / (n + 1)`
  let r : ℕ → ℝ := fun n => if n = 1 then 0 else 1 / n
  have fr : ∀ n, 1 ≤ n → f (r n) = 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    by_cases h : n = 1
    · subst h; simp only [r, ite_eq_left]; rw [h0]; norm_num
    · simp only [r, ite_eq_right h]; rw [h1 n (by omega)]; push_cast; rfl
  have fo : ∀ x ∈ Set.Ico (0 : ℝ) 1, (¬ ∃ n, 1 ≤ n ∧ x = r n) → f x = x := by
    intro x hx h
    refine h2 x hx.1 hx.2 (fun e => h ⟨1, le_rfl, by simp [r, e]⟩) fun n hn e => h ⟨n, by omega, ?_⟩
    simp only [r, ite_eq_right (show n ≠ 1 by omega), e]
  have inj : ∀ m n : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) → m = n := by
    intro m n h
    have h := inv_injective (by simpa only [one_div] using h)
    have : m + 1 = n + 1 := by exact_mod_cast h
    omega
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · by_cases h : ∃ n, 1 ≤ n ∧ x = r n
    · obtain ⟨n, hn, rfl⟩ := h
      rw [fr n hn]
      have : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
      exact ⟨by positivity, (div_lt_one (by linarith)).2 this⟩
    · rw [fo x hx h]
      refine ⟨lt_of_le_of_ne hx.1 fun e => h ⟨1, le_rfl, by simp [r, ← e]⟩, hx.2⟩
  · have key : ∀ z ∈ Set.Ico (0 : ℝ) 1, (¬ ∃ n, 1 ≤ n ∧ z = r n) →
        ∀ n, 1 ≤ n → z ≠ 1 / ((n + 1 : ℕ) : ℝ) := by
      intro z _ hz n hn e
      exact hz ⟨n + 1, by omega, by simp only [r, ite_eq_right (show n + 1 ≠ 1 by omega), e]⟩
    by_cases h : ∃ n, 1 ≤ n ∧ x = r n <;> by_cases h' : ∃ n, 1 ≤ n ∧ y = r n
    · obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨n, hn, rfl⟩ := h'
      rw [fr m hm, fr n hn] at hxy
      rw [inj m n hxy]
    · obtain ⟨m, hm, rfl⟩ := h
      rw [fr m hm, fo y hy h'] at hxy
      exact (key y hy h' m hm hxy.symm).elim
    · obtain ⟨n, hn, rfl⟩ := h'
      rw [fr n hn, fo x hx h] at hxy
      exact (key x hx h n hn hxy).elim
    · rwa [fo x hx h, fo y hy h'] at hxy
  · by_cases h : ∃ n : ℕ, 2 ≤ n ∧ y = 1 / n
    · obtain ⟨n, hn, rfl⟩ := h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      refine ⟨r m, ?_, fr m (by omega)⟩
      by_cases hm : m = 1
      · simp [r, hm]
      · have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
        simp only [r, ite_eq_right hm]
        exact ⟨by positivity, (div_lt_one (by linarith)).2 this⟩
    · exact ⟨y, ⟨hy.1.le, hy.2⟩, h2 y hy.1.le hy.2 hy.1.ne' fun n hn e => h ⟨n, hn, e⟩⟩

/-- The claim `m5`. -/
theorem certificate :
    -- a finite commutative ring in which a product is 0 only if a factor is 0 has inverses
    (∀ (R : Type*) [CommRing R] [Finite R], (∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
      ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) ∧
    -- for the integers `x ↦ 2x` is injective and `2 b = 1` has no solution
    ((Injective fun x : ℤ => 2 * x) ∧ ¬ ∃ b : ℤ, 2 * b = 1) ∧
    -- modulo 7; and there a product is 0 only if a factor is 0
    ((3 : ZMod 7) * 5 = 1 ∧ ∀ x y : ZMod 7, x * y = 0 → x = 0 ∨ y = 0) ∧
    -- there is a map as described, unique on `0 ≤ x < 1`, and it is a bijection
    (∃ f, Shift f) ∧ (∀ f g, Shift f → Shift g → Set.EqOn f g (Set.Ico 0 1)) ∧
    (∀ f, Shift f → Set.BijOn f (Set.Ico 0 1) (Set.Ioo 0 1)) := by
  refine ⟨?_, ⟨fun a b h => by simp only at h; omega, by omega⟩, by decide, exists_shift, ?_,
    fun f hf => hf.bijOn⟩
  · intro R _ _ h a ha
    have inj : Injective fun x : R => a * x := by
      intro x y hxy
      have hxy : a * x = a * y := hxy
      have : a * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
      exact sub_eq_zero.1 ((h _ _ this).resolve_left ha)
    exact Finite.surjective_of_injective inj 1
  · rintro f g ⟨f0, f1, f2⟩ ⟨g0, g1, g2⟩ x hx
    by_cases h0 : x = 0
    · rw [h0, f0, g0]
    by_cases h : ∃ n : ℕ, 2 ≤ n ∧ x = 1 / n
    · obtain ⟨n, hn, rfl⟩ := h
      rw [f1 n hn, g1 n hn]
    · have h : ∀ n : ℕ, 2 ≤ n → x ≠ 1 / n := fun n hn e => h ⟨n, hn, e⟩
      rw [f2 x hx.1 hx.2 h0 h, g2 x hx.1 hx.2 h0 h]

end Arche.Developments.SameNumber.Claim5
