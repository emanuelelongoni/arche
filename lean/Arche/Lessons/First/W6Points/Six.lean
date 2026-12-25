import Arche.Lessons.First.W6Points.Fractions
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Prime

/-!
# Fractions modulo six

Certificate for `ring.points.eg-six`. The two rings of fractions are recognised by the three
conditions of `ring.points.fractions-universal` (b), proved in `Fractions`.
-/

universe u

namespace Arche.Lessons.First.W6Points.Six

open Localization Fractions

/-- The reduction modulo 3. -/
def f₃ : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide) _

/-- The reduction modulo 2. -/
def f₂ : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide) _

/-- The multiplicative set `{1, 3, 5}` modulo 6. -/
def odd : Submonoid (ZMod 6) where
  carrier := {1, 3, 5}
  one_mem' := by simp
  mul_mem' := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +revert

/-- If `2` becomes invertible, then `3` becomes `0`. -/
theorem three_dies {T : Type u} [CommRing T] (g : ZMod 6 →+* T) (h : IsUnit (g 2)) : g 3 = 0 := by
  refine h.mul_right_eq_zero.1 ?_
  rw [← map_mul, show (2 : ZMod 6) * 3 = 0 by decide, map_zero]

theorem inverse_eq {K : Type u} [Field K] (a : K) : Ring.inverse a = a⁻¹ := Ring.inverse_eq_inv a

/-- Denominators 1, 2 and 4. -/
theorem residues_three : ∃ φ : Localization oneTwoFour ≃+* ZMod 3,
    ∀ a s, φ (mk a s) = f₃ a * (f₃ s)⁻¹ := by
  have hu : ∀ s ∈ oneTwoFour, IsUnit (f₃ s) := by
    rintro s (rfl | rfl | rfl)
    · exact .of_mul_eq_one 1 (by decide)
    · exact .of_mul_eq_one 2 (by decide)
    · exact .of_mul_eq_one 1 (by decide)
  have hk : ∀ a, f₃ a = 0 → 2 * a = 0 := by decide
  have hs : ∀ t, ∃ a, f₃ a = t := by decide
  obtain ⟨φ, hφ⟩ := (fractions_universal oneTwoFour f₃).2.2 ⟨hu, fun a ha => ⟨2, two_mem, hk a ha⟩,
    fun t => (hs t).imp fun a ha => ⟨1, oneTwoFour.one_mem, by simp [ha]⟩⟩
  refine ⟨φ, fun a s => ?_⟩
  rw [← inverse_eq]
  exact forced (F := (φ : _ →+* ZMod 3)) hφ a s

/-- Odd denominators. -/
theorem residues_two : ∃ φ : Localization odd ≃+* ZMod 2,
    ∀ a s, φ (mk a s) = f₂ a * (f₂ s)⁻¹ := by
  have hu : ∀ s ∈ odd, IsUnit (f₂ s) := by
    rintro s (rfl | rfl | rfl) <;> exact .of_mul_eq_one 1 (by decide)
  have hk : ∀ a, f₂ a = 0 → 3 * a = 0 := by decide
  have hs : ∀ t, ∃ a, f₂ a = t := by decide
  obtain ⟨φ, hφ⟩ := (fractions_universal odd f₂).2.2
    ⟨hu, fun a ha => ⟨3, Or.inr (Or.inl rfl), hk a ha⟩,
      fun t => (hs t).imp fun a ha => ⟨1, odd.one_mem, by simp [ha]⟩⟩
  refine ⟨φ, fun a s => ?_⟩
  rw [← inverse_eq]
  exact forced (F := (φ : _ →+* ZMod 2)) hφ a s

theorem mem_ker₂ : ∀ a, a ∈ RingHom.ker f₂ ↔ a = 0 ∨ a = 2 ∨ a = 4 := by
  simp only [RingHom.mem_ker]
  decide

theorem mem_ker₃ : ∀ a, a ∈ RingHom.ker f₃ ↔ a = 0 ∨ a = 3 := by
  simp only [RingHom.mem_ker]
  decide

/-- An ideal without `1` that contains `2` is `{0, 2, 4}`. -/
theorem eq_ker₂ {P : Ideal (ZMod 6)} (h1 : (1 : ZMod 6) ∉ P) (h2 : (2 : ZMod 6) ∈ P) :
    P = RingHom.ker f₂ := by
  have key : ∀ a : ZMod 6, (a = 0 ∨ a = 2 ∨ a = 4) ∧ a = a * 2 * 2 ∨
      ¬(a = 0 ∨ a = 2 ∨ a = 4) ∧ 1 = a + (1 - a) * 2 * 2 := by decide
  ext a
  rw [mem_ker₂]
  rcases key a with ⟨h, e⟩ | ⟨h, e⟩
  · exact iff_of_true (by rw [e]; exact P.mul_mem_left _ h2) h
  · exact iff_of_false (fun ha => h1 (by rw [e]; exact P.add_mem ha (P.mul_mem_left _ h2))) h

/-- An ideal without `1` that contains `3` is `{0, 3}`. -/
theorem eq_ker₃ {P : Ideal (ZMod 6)} (h1 : (1 : ZMod 6) ∉ P) (h3 : (3 : ZMod 6) ∈ P) :
    P = RingHom.ker f₃ := by
  have key : ∀ a : ZMod 6, (a = 0 ∨ a = 3) ∧ a = a * 3 ∨
      ¬(a = 0 ∨ a = 3) ∧ 1 = a * a + (1 - a * a) * 3 := by decide
  ext a
  rw [mem_ker₃]
  rcases key a with ⟨h, e⟩ | ⟨h, e⟩
  · exact iff_of_true (by rw [e]; exact P.mul_mem_left _ h3) h
  · exact iff_of_false
      (fun ha => h1 (by rw [e]; exact P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ h3))) h

/-- The prime ideals of `ℤ/6`. -/
theorem primes (P : Ideal (ZMod 6)) : P.IsPrime ↔ P = RingHom.ker f₂ ∨ P = RingHom.ker f₃ := by
  constructor
  · intro hP
    have h1 : (1 : ZMod 6) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
    have h : (2 : ZMod 6) * 3 ∈ P := by
      rw [show (2 : ZMod 6) * 3 = 0 by decide]; exact P.zero_mem
    exact (hP.mem_or_mem h).imp (eq_ker₂ h1) (eq_ker₃ h1)
  · rintro (rfl | rfl)
    · exact RingHom.ker_isPrime f₂
    · exact RingHom.ker_isPrime f₃

/-- To make `2` invertible in a ring that is not zero, one has to drop the point at which it is `0`:
exactly the multiples of `3` are killed. -/
theorem drops {T : Type u} [CommRing T] [Nontrivial T] (g : ZMod 6 →+* T) (h : IsUnit (g 2)) :
    RingHom.ker g = RingHom.ker f₃ :=
  eq_ker₃ (fun h1 => one_ne_zero ((map_one g).symm.trans h1)) (three_dies g h)

/-- `ring.points.eg-six`. -/
theorem fractions_modulo_six :
    -- denominators 1, 2 and 4
    ((oneTwoFour : Set (ZMod 6)) = {1, 2, 4} ∧
      (∀ (T : Type u) [CommRing T] (g : ZMod 6 →+* T), IsUnit (g 2) → g 3 = 0) ∧
      (f₃ 1 = 1 ∧ f₃ 2 = 2 ∧ f₃ 4 = 1) ∧
      (∀ a, f₃ a = 0 → (a = 0 ∨ a = 3) ∧ 2 * a = 0) ∧
      Function.Surjective f₃ ∧
      ∃ φ : Localization oneTwoFour ≃+* ZMod 3,
        (∀ a s, φ (mk a s) = f₃ a * (f₃ s)⁻¹) ∧ φ (mk 1 ⟨2, two_mem⟩) = 2 ∧
          (2 : ZMod 3) * 2 = 1) ∧
    -- odd denominators
    ((odd : Set (ZMod 6)) = {1, 3, 5} ∧
      ((3 : ZMod 6) * 3 = 3 ∧ (3 : ZMod 6) * 5 = 3 ∧ (5 : ZMod 6) * 5 = 1) ∧
      (∀ a, f₂ a = 0 → 3 * a = 0) ∧
      ∃ φ : Localization odd ≃+* ZMod 2, ∀ a s, φ (mk a s) = f₂ a * (f₂ s)⁻¹) ∧
    -- what one sees
    ((∀ P : Ideal (ZMod 6), P.IsPrime ↔ P = RingHom.ker f₂ ∨ P = RingHom.ker f₃) ∧
      (RingHom.ker f₂ : Set (ZMod 6)) = {0, 2, 4} ∧ (RingHom.ker f₃ : Set (ZMod 6)) = {0, 3} ∧
      Function.Bijective (fun a => (f₂ a, f₃ a)) ∧
      (f₂ 2 = 0 ∧ f₃ 2 = 2) ∧
      (∀ (T : Type u) [CommRing T] [Nontrivial T] (g : ZMod 6 →+* T), IsUnit (g 2) →
        RingHom.ker g = RingHom.ker f₃) ∧
      (∀ a, a ∈ odd ↔ a ∉ RingHom.ker f₂) ∧
      ∀ a, (mk a 1 : Localization odd) = 0 ↔ a ∈ RingHom.ker f₂) := by
  refine ⟨⟨rfl, fun T _ g => three_dies g, by decide, by decide,
      by unfold Function.Surjective; decide, ?_⟩,
    ⟨rfl, by decide, by decide, residues_two⟩,
    primes, Set.ext mem_ker₂, Set.ext mem_ker₃, ?_, by decide, fun T _ _ g => drops g, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := residues_three
    refine ⟨φ, hφ, ?_, by decide⟩
    rw [hφ, mul_inv_eq_iff_eq_mul₀ (by decide)]
    decide
  · unfold Function.Bijective Function.Injective Function.Surjective
    decide
  · intro a
    rw [mem_ker₂]
    change (a = 1 ∨ a = 3 ∨ a = 5) ↔ _
    decide +revert
  · obtain ⟨φ, hφ⟩ := residues_two
    intro a
    rw [← map_eq_zero_iff φ φ.injective, hφ]
    simp [RingHom.mem_ker]

end Arche.Lessons.First.W6Points.Six
