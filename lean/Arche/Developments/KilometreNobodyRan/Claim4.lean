import Arche.Developments.KilometreNobodyRan.Claim3
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

set_option autoImplicit false

namespace Arche.Developments.KilometreNobodyRan.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.cont.universal-chord.kilometre-nobody-ran`, stated in "The
last point that is not above".
-/

open Set Claim3

/-- The argument of the text, with its two questions. -/
theorem value_at_sup {a b c s : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < c) (hb : c < f b) (hs : IsLUB {x ∈ Icc a b | f x ≤ c} s) :
    s ∈ Icc a b ∧ f s = c := by
  have start : a ∈ {x ∈ Icc a b | f x ≤ c} := ⟨left_mem_Icc.2 hab, ha.le⟩
  have mem : s ∈ Icc a b := ⟨hs.1 start, hs.2 fun _ h => h.1.2⟩
  have cont := (contAt_iff _ f s).2 (hf s mem)
  refine ⟨mem, le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)⟩
  · -- `f s > c`: a smaller number would be an upper bound
    obtain ⟨δ, hδ, H⟩ := stays_above cont h
    have : s ≤ s - δ := hs.2 fun y hy => not_lt.1 fun lt =>
      (H y hy.1 (abs_lt.2 ⟨by linarith, by linarith [hs.1 hy]⟩)).not_ge hy.2
    linarith
  · -- `f s < c`: there is something of the set to the right of `s`
    have sb : s < b := mem.2.lt_of_ne fun e => by rw [e] at h; linarith
    obtain ⟨δ, hδ, H⟩ := stays_below cont h
    obtain ⟨y, sy, hy⟩ := exists_between (lt_min sb (lt_add_of_pos_right s hδ))
    rw [lt_min_iff] at hy
    have hyI : y ∈ Icc a b := ⟨mem.1.trans sy.le, hy.1.le⟩
    exact sy.not_ge (hs.1 ⟨hyI, (H y hyI (abs_lt.2 ⟨by linarith, by linarith⟩)).le⟩)

/-- The claim `m4`. -/
theorem certificate :
    -- the least upper bound exists, the value there is `c`, and it is the largest such point
    (∀ (a b c : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Icc a b) → f a < c → c < f b →
      (∃ s, IsLUB {x ∈ Icc a b | f x ≤ c} s) ∧
      ∀ s, IsLUB {x ∈ Icc a b | f x ≤ c} s →
        f s = c ∧ IsGreatest {x ∈ Icc a b | f x = c} s) ∧
    -- the function among the rational numbers
    (Continuous (fun x : ℚ => x ^ 2 - 2) ∧ (1 : ℚ) ^ 2 - 2 = -1 ∧ (2 : ℚ) ^ 2 - 2 = 2 ∧
      ∀ x : ℚ, x ^ 2 - 2 ≠ 0) := by
  refine ⟨fun a b c f hab hf ha hb => ⟨?_, fun s hs => ?_⟩, by fun_prop, by norm_num, by norm_num,
    fun x hx => ?_⟩
  · exact ⟨_, isLUB_csSup ⟨a, left_mem_Icc.2 hab, ha.le⟩ ⟨b, fun _ h => h.1.2⟩⟩
  · obtain ⟨mem, e⟩ := value_at_sup hab hf ha hb hs
    exact ⟨e, ⟨mem, e⟩, fun x hx => hs.1 ⟨hx.1, hx.2.le⟩⟩
  · have sq : (x : ℝ) ^ 2 = 2 := by exact_mod_cast sub_eq_zero.1 hx
    refine irrational_sqrt_two ⟨|x|, ?_⟩
    rw [← sq, Real.sqrt_sq_eq_abs, Rat.cast_abs]

end Arche.Developments.KilometreNobodyRan.Claim4
