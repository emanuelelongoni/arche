import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ThreeDots.Claim4

/-!
Certificate for the claim `m4` of `dev.set.numbers.reals.three-dots`, stated in the section
"The little that is left over". `Nines K` is the set of the elements `0.9, 0.99, 0.999, ...` of the
ordered field `K`.
-/

universe u

/-- The elements `1 - 1/10^n` of `K` with `n ≥ 1`. -/
def Nines (K : Type u) [Field K] : Set K := {y | ∃ n : ℕ, 1 ≤ n ∧ y = 1 - 1 / 10 ^ n}

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The step of the page: if `1 - d` is an upper bound of the list, so is `1 - 10 d`. -/
theorem ten_times {d : K} (h : 1 - d ∈ upperBounds (Nines K)) :
    1 - 10 * d ∈ upperBounds (Nines K) := by
  rintro _ ⟨n, -, rfl⟩
  have h1 := h ⟨n + 1, by omega, rfl⟩
  have e : (1 : K) / 10 ^ n = 10 * (1 / 10 ^ (n + 1)) := by rw [pow_succ]; field_simp
  rw [e]
  linarith

theorem one_bound : (1 : K) ∈ upperBounds (Nines K) := by
  rintro _ ⟨n, -, rfl⟩
  exact sub_le_self _ (by positivity)

/-- The proof of the page, with `d = 1 - s`. -/
theorem lub_eq_one {s : K} (hs : IsLUB (Nines K) s) : s = 1 := by
  have h0 : s ≤ 1 := hs.2 one_bound
  have h1 : 1 - (1 - s) ∈ upperBounds (Nines K) := by rw [sub_sub_cancel]; exact hs.1
  have h2 := hs.2 (ten_times h1)
  linarith

/-- If there is a remainder, the list has no least upper bound. -/
theorem no_lub {d : K} (hd : 0 < d) (h : ∀ n : ℕ, 1 ≤ n → d < 1 / 10 ^ n) :
    ¬ ∃ s, IsLUB (Nines K) s := by
  rintro ⟨s, hs⟩
  have h1 : (1 : K) - d ∈ upperBounds (Nines K) := by
    rintro _ ⟨n, hn, rfl⟩
    linarith [h n hn]
  have h2 := hs.2 h1
  rw [lub_eq_one hs] at h2
  linarith

/-- The claim `m4`. -/
theorem certificate :
    (∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      -- the step with `10 d`, and: if the list has a least upper bound, it is `1`
      (∀ d : K, 1 - d ∈ upperBounds (Nines K) → 1 - 10 * d ∈ upperBounds (Nines K)) ∧
      (∀ s : K, IsLUB (Nines K) s → s = 1) ∧
      -- with a positive element smaller than all `1/10^n`: ten times it is one too, and the list
      -- has no least upper bound
      (∀ d : K, 0 < d → (∀ n : ℕ, 1 ≤ n → d < 1 / 10 ^ n) →
        (∀ n : ℕ, 1 ≤ n → 10 * d < 1 / 10 ^ n) ∧ ¬ ∃ s, IsLUB (Nines K) s) ∧
      -- the calculation from school, and the one with the nines on the other side
      (∀ x : K, 10 * x = 9 + x → x = 1) ∧
      ∀ y : K, 10 * y + 9 = y → y = -1) ∧
    -- there is an ordered field with such an element
    ∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (d : K),
      0 < d ∧ ∀ n : ℕ, 1 ≤ n → d < 1 / 10 ^ n := by
  refine ⟨fun K _ _ _ => ⟨fun d => ten_times, fun s => lub_eq_one, fun d hd h => ⟨?_, no_lub hd h⟩,
    fun x h => by linarith, fun y h => by linarith⟩, ?_⟩
  · intro n _
    have h1 := h (n + 1) (by omega)
    have e : (1 : K) / 10 ^ n = 10 * (1 / 10 ^ (n + 1)) := by rw [pow_succ]; field_simp
    rw [e]
    linarith
  · refine ⟨Hyperreal, inferInstance, inferInstance, inferInstance, Hyperreal.epsilon,
      Hyperreal.epsilon_pos, fun n _ => ?_⟩
    have h := Hyperreal.epsilon_lt_of_pos (show (0 : ℝ) < 1 / 10 ^ n by positivity)
    have e : ((10 ^ n : ℝ) : Hyperreal) = 10 ^ n := by
      rw [← Hyperreal.coe_ofNat]; exact map_pow Hyperreal.coeRingHom _ n
    rwa [Hyperreal.coe_div, Hyperreal.coe_one, e] at h

end Arche.Developments.ThreeDots.Claim4
