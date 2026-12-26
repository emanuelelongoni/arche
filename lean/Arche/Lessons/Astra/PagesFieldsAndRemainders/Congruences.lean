import Arche.Drills.Items.TwoRemainders
import Mathlib.Algebra.GCDMonoid.Finset

/-! The margin note of the drill pile `ring.crt.preimage/change`. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.PagesFieldsAndRemainders.Congruences

private theorem scale {d a c p z : ℤ} (hc : d ∣ c) (hp : d ∣ p * a)
    (hz : (Int.gcd a c : ℤ) ∣ z) : d ∣ p * z := by
  obtain ⟨k, hk⟩ := hz
  rw [hk, Int.gcd_eq_gcd_ab, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc]
  exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hp _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _)) _

/-- Only the divisibility direction of gcd distributing over lcm is needed.
After removing the common factor of a and b, use Bézout on the coprime parts. -/
private theorem combine {a b c z : ℤ}
    (ha : (Int.gcd a c : ℤ) ∣ z) (hb : (Int.gcd b c : ℤ) ∣ z) :
    (Int.gcd (Int.lcm a b) c : ℤ) ∣ z := by
  by_cases h : a = 0
  · subst a
    simpa using ha
  obtain ⟨g, u, v, _, huv, hu, hv⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left b h)
  have he := Int.gcd_eq_gcd_ab u v
  rw [huv, Nat.cast_one] at he
  have huv' : u * b = v * a := by rw [hu, hv]; ring
  have hl : (Int.lcm a b : ℤ) ∣ u * b :=
    Int.coe_lcm_dvd (by rw [huv']; exact dvd_mul_left _ _) (dvd_mul_left _ _)
  let d : ℤ := Int.gcd (Int.lcm a b) c
  have hd : d ∣ u * b := (Int.gcd_dvd_left ..).trans hl
  have hc : d ∣ c := Int.gcd_dvd_right ..
  have h₁ := scale hc hd hb
  rw [huv'] at hd
  have h₂ := scale hc hd ha
  have hz : z = u * z * Int.gcdA u v + v * z * Int.gcdB u v := by
    linear_combination z * he
  rw [hz]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)

variable {ι : Type*}

private theorem aggregate (s : Finset ι) (m : ι → ℤ) (c z : ℤ)
    (h : ∀ i ∈ s, (Int.gcd (m i) c : ℤ) ∣ z) : (Int.gcd (s.lcm m) c : ℤ) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.lcm_insert]
    exact combine (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Arbitrary integer residues and moduli are allowed, including zero moduli
(which prescribe exact values). The index set can be empty. -/
theorem finite_congruences (s : Finset ι) (m r : ι → ℤ) :
    (∃ x : ℤ, ∀ i ∈ s, x ≡ r i [ZMOD m i]) ↔
      ∀ i ∈ s, ∀ j ∈ s, r i ≡ r j [ZMOD Int.gcd (m i) (m j)] := by
  classical
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    exact ((hx i hi).of_dvd (Int.gcd_dvd_left ..)).symm.trans
      ((hx j hj).of_dvd (Int.gcd_dvd_right ..))
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | @insert i s _ ih =>
    intro h
    obtain ⟨y, hy⟩ := ih fun j hj k hk =>
      h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have hcompat : y ≡ r i [ZMOD Int.gcd (s.lcm m) (m i)] := by
      apply Int.modEq_iff_dvd.mpr
      apply aggregate
      intro j hj
      exact (((hy j hj).of_dvd (Int.gcd_dvd_left ..)).trans
        (h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self ..))).dvd
    obtain ⟨x, hx, hi⟩ :=
      (Arche.Drills.Items.TwoRemainders.which_pairs.2.2.2.2 _ _ _ _).mpr hcompat
    refine ⟨x, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact (hx.of_dvd (Finset.dvd_lcm hj)).trans (hy j hj)

end Arche.Lessons.Astra.PagesFieldsAndRemainders.Congruences
