import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard1.Diamond

def residue : GaussianInt →+* ZMod 13 :=
  Zsqrtd.lift (d := -1) ⟨5, by decide⟩

lemma formula (z : GaussianInt) : residue z = ((z.re + 5 * z.im : ℤ) : ZMod 13) := by
  change (z.re : ZMod 13) + z.im * 5 = _
  push_cast
  ring

def base : GaussianInt := ⟨3,2⟩

lemma kernel (z : GaussianInt) : residue z = 0 ↔ base ∣ z := by
  constructor
  · rw [formula, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨t, ht⟩
    refine ⟨⟨3*t-z.im,z.im-2*t⟩, ?_⟩
    apply Zsqrtd.ext
    · change z.re = 3*(3*t-z.im) + (-1)*2*(z.im-2*t)
      omega
    · change z.im = 3*(z.im-2*t) + 2*(3*t-z.im)
      omega
  · rintro ⟨w,rfl⟩
    rw [map_mul, show residue base = 0 by decide, zero_mul]

def rep : Fin 13 → GaussianInt :=
  ![⟨0,0⟩,⟨1,0⟩,⟨2,0⟩,⟨0,-2⟩,⟨-1,1⟩,⟨0,1⟩,⟨1,1⟩,⟨-1,-1⟩,⟨0,-1⟩,
    ⟨1,-1⟩,⟨0,2⟩,⟨-2,0⟩,⟨-1,0⟩]

def inside (z : GaussianInt) := |z.re| + |z.im| ≤ 2

lemma unique (r : ZMod 13) : ∃! z, inside z ∧ residue z = r := by
  have h : ∀ i : ZMod 13, |(rep i).re| + |(rep i).im| ≤ 2 ∧ residue (rep i) = i := by
    decide +kernel
  refine ⟨rep r, h r, ?_⟩
  rintro z ⟨hz,he⟩
  have hw := (h r).1
  have hd := sub_eq_zero.mpr (he.trans (h r).2.symm)
  rw [formula, formula, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  unfold inside at hz
  have h1 := le_abs_self z.re
  have h2 := neg_le_abs z.re
  have h3 := le_abs_self z.im
  have h4 := neg_le_abs z.im
  have h5 := le_abs_self (rep r).re
  have h6 := neg_le_abs (rep r).re
  have h7 := le_abs_self (rep r).im
  have h8 := neg_le_abs (rep r).im
  obtain ⟨k,hk⟩ := hd
  have hl : -1 ≤ k := by omega
  have hu : k ≤ 1 := by omega
  interval_cases k <;> apply Zsqrtd.ext <;> omega

theorem certificate :
    (∀ z, residue z = ((z.re + 5 * z.im : ℤ) : ZMod 13)) ∧
    Function.Surjective residue ∧ (∀ z, residue z = 0 ↔ base ∣ z) ∧
    (∀ r, ∃! z, inside z ∧ residue z = r) := by
  refine ⟨formula, fun r => ?_, kernel, unique⟩
  obtain ⟨z, hz, _⟩ := unique r
  exact ⟨z, hz.2⟩

end Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard1.Diamond
