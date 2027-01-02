import Mathlib

namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Counting

theorem count (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    Nat.card {x : ZMod n // n / Nat.gcd x.val n = d} = Nat.totient d := by
  obtain ⟨r, rfl⟩ := hd
  have hr := Nat.pos_of_mul_pos_left hn
  have hp := Nat.pos_of_mul_pos_right hn
  let : NeZero (d*r) := ⟨hn.ne'⟩
  have criterion (k : ℕ) : d*r / Nat.gcd k (d*r) = d ↔ Nat.gcd k (d*r) = r := by
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hp
      calc
        _ = d*r / Nat.gcd k (d*r) * Nat.gcd k (d*r) := by rw [h]
        _ = d*r := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    · intro h
      rw [h, Nat.mul_div_cancel _ hr]
  have scale (j : ℕ) : Nat.gcd (r*j) (d*r) = r ↔ d.Coprime j := by
    rw [Nat.mul_comm d r, Nat.gcd_mul_left, Nat.gcd_comm j d, Nat.Coprime]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hr (by rwa [mul_one]), fun h => by rw [h, mul_one]⟩
  have lt (j : ℕ) : r*j < d*r ↔ j < d := by
    rw [Nat.mul_comm d r, Nat.mul_lt_mul_left hr]
  let f : {j : ℕ // j < d ∧ d.Coprime j} →
      {x : ZMod (d*r) // d*r / Nat.gcd x.val (d*r) = d} := fun j =>
    ⟨↑(r*j.val), by
      rw [ZMod.val_natCast_of_lt ((lt j.val).mpr j.property.1), criterion, scale]
      exact j.property.2⟩
  rw [Nat.totient_eq_card_lt_and_coprime]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j eq
    have h := congrArg (fun x => ZMod.val x.val) eq
    change (↑(r*i.val) : ZMod (d*r)).val = (↑(r*j.val) : ZMod (d*r)).val at h
    rw [ZMod.val_natCast_of_lt ((lt i.val).mpr i.property.1),
        ZMod.val_natCast_of_lt ((lt j.val).mpr j.property.1)] at h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hr h)
  · rintro ⟨x, hx⟩
    have g := (criterion x.val).mp hx
    have dvd : r ∣ x.val := by simpa only [g] using Nat.gcd_dvd_left x.val (d*r)
    obtain ⟨j, hj⟩ := dvd
    refine ⟨⟨j, (lt j).mp (hj ▸ ZMod.val_lt x), (scale j).mp (by rwa [← hj])⟩, ?_⟩
    apply Subtype.ext
    change (↑(r*j) : ZMod (d*r)) = x
    rw [← hj, ZMod.natCast_zmod_val]

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Counting
