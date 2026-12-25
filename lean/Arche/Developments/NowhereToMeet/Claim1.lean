import Arche.Lessons.First.W5Near.MissingFunction

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.near.nested.nowhere-to-meet`, stated in the opening.

The time is counted in hours from half past seven, so that eight o'clock is `1/2`.
-/

namespace Arche.Developments.NowhereToMeet.Claim1

open Filter Topology Set
open Arche.Lessons.First.W5Near.MissingFunction

/-- The light on the `n`th evening at the time `x`: it grows evenly from 0 to 1, from `1/2` on,
for `1/(n+1)` of an hour. -/
noncomputable def evening (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (((n + 1 : ℕ) : ℝ) * (x - 1 / 2)))

/-- The evenings are the ramps of the atom `ana.near.eg-missing-function`, numbered from 1. -/
theorem evening_eq (n : ℕ) : evening n = rampFun (n + 1) := rfl

/-- The area between an evening and a continuous curve is the distance of the atom. -/
theorem area_eq (n : ℕ) (f : C(I, ℝ)) (g : ℝ → ℝ) (h : ∀ x : I, f x = g x) :
    intNorm (ramp (n + 1) - f) = ∫ x in (0 : ℝ)..1, |evening n x - g x| := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [ext_sub, ext_ramp _ hx, ext_of_mem f hx, h, evening_eq]

/-- The claim `m1`. -/
theorem certificate :
    -- the curve of the `n`th evening: 0 up to 1/2, then growing evenly to 1, then 1
    (∀ n : ℕ, 1 ≤ n → Continuous (evening n) ∧ ∀ x : ℝ,
      (x ≤ 1 / 2 → evening n x = 0) ∧
      (1 / 2 ≤ x → x ≤ 1 / 2 + 1 / ((n : ℝ) + 1) →
        evening n x = (x - 1 / 2) / (1 / ((n : ℝ) + 1))) ∧
      (1 / 2 + 1 / ((n : ℝ) + 1) ≤ x → evening n x = 1)) ∧
    (∀ n m : ℕ, 1 ≤ n → n ≤ m →
      -- two evenings differ only in the first `1/(n+1)` of an hour, by at most 1
      (∀ x : ℝ, evening m x ≠ evening n x → 1 / 2 < x ∧ x < 1 / 2 + 1 / ((n : ℝ) + 1)) ∧
      (∀ x : ℝ, |evening m x - evening n x| ≤ 1) ∧
      -- so the area between them is at most `1/(n+1)`
      ∫ x in (0 : ℝ)..1, |evening m x - evening n x| ≤ 1 / ((n : ℝ) + 1)) ∧
    -- and there is no continuous curve to which they converge
    ¬ ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧
      Tendsto (fun n => ∫ x in (0 : ℝ)..1, |evening n x - f x|) atTop (𝓝 0) := by
  refine ⟨fun n _ => ⟨by unfold evening; fun_prop, fun x => ⟨ramp_left (n + 1), fun h h' => ?_,
    fun h => ?_⟩⟩, fun n m hn hm => ⟨fun x hx => ?_, fun x => ?_, ?_⟩, ?_⟩
  · rw [evening_eq, ramp_middle n.succ_pos h (by push_cast; exact h')]
    push_cast
    field_simp
  · exact ramp_right n.succ_pos (by push_cast; exact h)
  · constructor
    · by_contra! h
      exact hx (by rw [evening_eq, evening_eq, ramp_left _ h, ramp_left _ h])
    · by_contra! h
      have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
      refine hx ?_
      rw [evening_eq, evening_eq, ramp_right n.succ_pos (by push_cast; exact h),
        ramp_right m.succ_pos (by push_cast; linarith)]
  · have h1 := ramp_mem (m + 1) x
    have h2 := ramp_mem (n + 1) x
    rw [evening_eq, evening_eq]
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · have h := ramp_dist (n := n + 1) (m := m + 1) (by omega) (by omega)
    rw [area_eq m (ramp (n + 1)) (evening n) fun _ => rfl] at h
    simpa using h
  · rintro ⟨f, hf, lim⟩
    let F : C(I, ℝ) := ⟨fun x => f x, hf.domRestrict⟩
    refine no_limit F ((tendsto_add_atTop_iff_nat 1).1 ?_)
    simpa only [area_eq _ F f fun _ => rfl] using lim

end Arche.Developments.NowhereToMeet.Claim1
