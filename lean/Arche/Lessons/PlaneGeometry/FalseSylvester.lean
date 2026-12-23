import Mathlib

namespace Arche.Lessons.PlaneGeometry.FalseSylvester

abbrev Point := ZMod 3 × ZMod 3

def line (p v : Point) := Finset.univ.image fun t : ZMod 3 => p + t • v

lemma enumerate (p v : Point) : line p v = {p, p + v, p + (2 : ZMod 3) • v} := by
  ext q
  simp only [line, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    fin_cases t
    · left; change p + (0 : ZMod 3) • v = p; simp
    · right; left; change p + (1 : ZMod 3) • v = p + v; simp
    · right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, rfl⟩

/-- geo.plane.false-sylvester.witness. The entire affine plane of order three. -/
theorem witness :
    (Finset.univ : Finset Point).card = 9 ∧
    (∀ p v : Point, v ≠ 0 → ¬ Finset.univ ⊆ line p v) ∧
    (∀ p v : Point, v ≠ 0 → (line p v ∩ Finset.univ).card = 3 ∧
      (line p v ∩ Finset.univ).card ≠ 2) := by
  have nine : (Finset.univ : Finset Point).card = 9 := by
    simp [Point, ZMod.card]
  have three (p v : Point) (hv : v ≠ 0) : (line p v).card = 3 := by
    have inj : Function.Injective (fun t : ZMod 3 => p + t • v) := by
      intro s t h
      exact (smul_left_injective (ZMod 3) hv) (add_left_cancel h)
    rw [line, Finset.card_image_of_injective _ inj, Finset.card_univ, ZMod.card]
  refine ⟨nine, ?_, ?_⟩
  · intro p v hv h
    have := Finset.card_le_card h
    rw [nine, three p v hv] at this
    omega
  · intro p v hv
    simp [three p v hv]

end Arche.Lessons.PlaneGeometry.FalseSylvester
