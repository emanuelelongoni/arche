import Mathlib
import Arche.Lessons.Next.N4Turns.CircleIntegers

/-!
The hands of a clock. The time runs from `0` to `1` in twelve hours, and `e t` is the direction after
`t` rounds forwards from the 12.
-/

open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Next.N4Turns.Clock
open Arche.Lessons.Loops Lifting CircleIntegers

lemma same_direction (x y : ℝ) : e x = e y ↔ ∃ n : ℤ, y - x = n := by
  rw [← integral,esub,div_eq_one,eq_comm]

/-- Step 1: the two hands agree exactly if `11 s` is an integer. -/
lemma two_hands (s : ℝ) : e s = e (12 * s) ↔ ∃ n : ℤ, 11 * s = n := by
  rw [same_direction]
  simp only [show 12 * s - s = 11 * s by ring]

/-- Step 1. The times before the end. -/
lemma times : {s : ℝ | 0 ≤ s ∧ s < 1 ∧ e s = e (12 * s)} =
    (fun k : ℕ => (k:ℝ) / 11) '' (Finset.range 11 : Set ℕ) := by
  ext s
  simp only [Set.mem_ofPred_eq,two_hands]
  constructor
  · rintro ⟨h0,h1,n,hn⟩
    have a : (0:ℝ) ≤ n := by linarith
    have b : (n:ℝ) < 11 := by linarith
    have a' : 0 ≤ n := by exact_mod_cast a
    have b' : n < 11 := by exact_mod_cast b
    lift n to ℕ using a'
    refine ⟨n,by simpa using by exact_mod_cast b',?_⟩
    push_cast at hn
    dsimp only
    linarith
  · rintro ⟨k,hk,rfl⟩
    have hk' : (k:ℝ) < 11 := by
      have : k < 11 := by simpa using hk
      exact_mod_cast this
    exact ⟨by positivity,by dsimp only; linarith,k,by push_cast; ring⟩

lemma partA : {s : ℝ | 0 ≤ s ∧ s < 1 ∧ e s = e (12 * s)}.encard = 11 := by
  rw [times,Function.Injective.encard_image,Set.encard_coe_eq_coe_finsetCard,Finset.card_range]
  · rfl
  · intro i j h
    have h' : (i:ℝ) / 11 = j / 11 := h
    have : (i:ℝ) = j := by linarith
    exact_mod_cast this

/-- Step 2: the lift of the movement of a hand from the 12 to the 12. It begins with `0`, and it ends
with the number of the rounds. -/
lemma rounds (H : Path (1:Circle) 1) : ∃ h : C(I,ℝ), h 0 = 0 ∧ h 1 = deg H ∧ ∀ s, e (h s) = H s := by
  obtain ⟨h,⟨h0,hh⟩,-⟩ := smallSteps H.toContinuousMap 0 (e0.trans H.source.symm)
  have d := deg_eq H h.continuous hh
  exact ⟨h,h0,by linarith,hh⟩

/-- Step 2. -/
lemma partB (hour minute : Path (1:Circle) 1) (h1 : deg hour = 1) (h12 : deg minute = 12) :
    11 ≤ {s : I | s ≠ 1 ∧ hour s = minute s}.encard := by
  obtain ⟨h,a0,a1,ha⟩ := rounds hour
  obtain ⟨m,b0,b1,hb⟩ := rounds minute
  rw [h1] at a1
  rw [h12] at b1
  -- `m - h` goes from `0` to `11`, so it takes each of the values `0, 1, …, 10`
  have value (k : Fin 11) : ∃ s : I, m s - h s = (k.val:ℝ) := by
    have hk : (k.val:ℝ) ≤ 11 := by exact_mod_cast k.2.le
    exact mem_range_of_exists_le_of_exists_ge (f := fun s => m s - h s) (by fun_prop)
      ⟨0,by simp [a0,b0]⟩ ⟨1,by simp only [a1,b1]; push_cast; linarith⟩
  choose t ht using value
  -- these times are different
  have inj : Function.Injective t := by
    intro i j hij
    have := (ht i).symm.trans ((by rw [hij] : m (t i) - h (t i) = m (t j) - h (t j)).trans (ht j))
    exact Fin.ext (by exact_mod_cast this)
  have sub : Set.range t ⊆ {s : I | s ≠ 1 ∧ hour s = minute s} := by
    rintro _ ⟨k,rfl⟩
    constructor
    · -- at the end the value is `11`
      intro hk
      have v := ht k
      rw [hk,a1,b1] at v
      have : (k.val:ℝ) < 11 := by exact_mod_cast k.2
      push_cast at v
      linarith
    · rw [← ha,← hb]
      exact (same_direction _ _).mpr ⟨k.val,by rw [ht]; simp⟩
  have count : (Set.range t).encard = 11 := by
    rw [← Set.image_univ,inj.encard_image,Set.encard_univ]
    simp
  exact count ▸ Set.encard_le_encard sub

/-- Step 3. -/
lemma partC (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (e s = e (12 * s) ∧ e s = e (720 * s)) ↔ s = 0 ∨ s = 1 := by
  constructor
  · rintro ⟨m,q⟩
    obtain ⟨k,hk⟩ := (two_hands s).mp m
    obtain ⟨n,hn⟩ := (same_direction _ _).mp q
    have a : (0:ℝ) ≤ k := by linarith
    have b : (k:ℝ) ≤ 11 := by linarith
    have a' : 0 ≤ k := by exact_mod_cast a
    have b' : k ≤ 11 := by exact_mod_cast b
    -- `719 k / 11` is an integer
    have whole : 719 * k = 11 * n := by
      have : (719:ℝ) * k = 11 * n := by linarith
      exact_mod_cast this
    have prime : Prime (11:ℤ) := by norm_num
    have div : (11:ℤ) ∣ k := by
      rcases prime.dvd_or_dvd (Dvd.intro n whole.symm) with h | h
      · norm_num at h
      · exact h
    obtain ⟨j,rfl⟩ := div
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · left; push_cast at hk; linarith
    · right; push_cast at hk; linarith
  · rintro (rfl | rfl)
    · simp
    · exact ⟨(same_direction _ _).mpr ⟨11,by norm_num⟩,(same_direction _ _).mpr ⟨719,by norm_num⟩⟩

/-- `x.top.turns.clock.solution`. (a) The hands meet 11 times before the end. (b) If the hands are
moved by hand, from the 12 to the 12, with one round and with twelve rounds, they agree at 11 times
before the end at least. (c) All three hands agree only at the beginning and at the end. -/
theorem clock :
    {s : ℝ | 0 ≤ s ∧ s < 1 ∧ e s = e (12 * s)}.encard = 11 ∧
    (∀ hour minute : Path (1:Circle) 1, deg hour = 1 → deg minute = 12 →
      11 ≤ {s : I | s ≠ 1 ∧ hour s = minute s}.encard) ∧
    {s : ℝ | (0 ≤ s ∧ s ≤ 1) ∧ e s = e (12 * s) ∧ e s = e (720 * s)} = {0,1} := by
  refine ⟨partA,partB,?_⟩
  ext s
  simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0,h1⟩,h⟩
    exact (partC s h0 h1).mp h
  · intro h
    have b : 0 ≤ s ∧ s ≤ 1 := by rcases h with rfl | rfl <;> norm_num
    exact ⟨b,(partC s b.1 b.2).mpr h⟩

end Arche.Lessons.Next.N4Turns.Clock
