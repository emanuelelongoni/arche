import Mathlib

namespace Arche.ArithmeticAndOrder

theorem signs (a b : ℤ) :
    let g : ℤ := Nat.gcd a.natAbs b.natAbs
    let l : ℤ := Nat.lcm a.natAbs b.natAbs
    0 ≤ g ∧ 0 ≤ l ∧ g ∣ a ∧ g ∣ b ∧ (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ g) ∧
    a ∣ l ∧ b ∣ l ∧ (∀ m : ℤ, a ∣ m → b ∣ m → l ∣ m) ∧
    (a = 0 → g = b.natAbs ∧ l = 0) ∧ (b = 0 → g = a.natAbs ∧ l = 0) := by
  dsimp only
  have div (x y : ℤ) : x ∣ y ↔ x.natAbs ∣ y.natAbs := by simp
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div, Int.natAbs_natCast]; exact Nat.gcd_dvd_left ..
  · rw [div, Int.natAbs_natCast]; exact Nat.gcd_dvd_right ..
  · intro d ha hb
    rw [div, Int.natAbs_natCast]
    exact Nat.dvd_gcd ((div ..).mp ha) ((div ..).mp hb)
  · rw [div, Int.natAbs_natCast]; exact Nat.dvd_lcm_left ..
  · rw [div, Int.natAbs_natCast]; exact Nat.dvd_lcm_right ..
  · intro m ha hb
    rw [div, Int.natAbs_natCast]
    exact Nat.lcm_dvd ((div ..).mp ha) ((div ..).mp hb)
  · rintro rfl; simp
  · rintro rfl; simp

def Below {α : Type*} [PartialOrder α] (A B : Set α) :=
  ∀ a ∈ A, ∃ b ∈ B, a ≤ b

theorem dominance {α : Type*} [PartialOrder α] (A B : Set α) :
    Below ({1,5,9} : Set ℕ) {2,11} ∧
    (Below (Set.univ : Set ℕ) Set.univ ∧
      ¬ ∃ b ∈ (Set.univ : Set ℕ), ∀ a ∈ (Set.univ : Set ℕ), a ≤ b) ∧
    (Below A B → Below B A →
      A ∩ {x | ∀ y, x ≤ y → x = y} = B ∩ {x | ∀ y, x ≤ y → x = y}) := by
  refine ⟨?_, ⟨fun a _ => ⟨a, trivial, le_rfl⟩, ?_⟩, ?_⟩
  · intro a ha
    simp at ha
    exact ⟨11, by simp, by omega⟩
  · rintro ⟨b, _, h⟩
    exact (Nat.not_succ_le_self b) (h (b+1) trivial)
  · intro ab ba
    have transfer {S T : Set α} (d : Below S T) {x : α}
        (h : x ∈ S ∩ {x | ∀ y, x ≤ y → x = y}) : x ∈ T ∩ {x | ∀ y, x ≤ y → x = y} := by
      obtain ⟨y,hy,le⟩ := d x h.1
      exact ⟨(h.2 y le).symm ▸ hy,h.2⟩
    exact Set.Subset.antisymm (fun _ h => transfer ab h) (fun _ h => transfer ba h)

end Arche.ArithmeticAndOrder
