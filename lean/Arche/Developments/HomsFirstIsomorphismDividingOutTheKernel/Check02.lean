import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check02

def Descends (m n : ℕ) (c : ℤ) :=
  ∃ g : ZMod m → ZMod n, ∀ x : ℤ, g x = ↑(c*x)

theorem criterion (m n : ℕ) (c : ℤ) :
    Descends m n c ↔ (n : ℤ) ∣ c*m := by
  constructor
  · rintro ⟨g,h⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← h, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_refl _)]
    simpa using h 0
  · intro hd
    obtain ⟨r, hr⟩ := (ZMod.intCast_surjective (n := m)).hasRightInverse
    refine ⟨fun z => ↑(c*r z), fun x => ?_⟩
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    have e : (r (x : ZMod m) : ZMod m) = (x : ZMod m) := hr _
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
    rw [← mul_sub, hk, ← mul_assoc]
    exact dvd_mul_of_dvd_left hd k

theorem certificate :
    Descends 8 4 1 ∧ ¬ Descends 4 8 1 ∧ Descends 4 8 2 ∧
    Descends 6 8 4 ∧ ¬ Descends 6 8 2 := by
  simp only [criterion]
  decide

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check02
