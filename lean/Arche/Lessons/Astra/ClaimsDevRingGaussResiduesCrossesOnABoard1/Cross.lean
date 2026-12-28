import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard1.Cross

def residue (z : GaussianInt) := (z.re - 2*z.im) % 5

def cross (z w : GaussianInt) := |w.re-z.re| + |w.im-z.im| ≤ 1

def base : GaussianInt := ⟨2,1⟩

lemma five (z : GaussianInt) (r : ℤ) (hr : 0 ≤ r) (hs : r < 5) :
    ∃! w, cross z w ∧ residue w = r := by
  let t := (r - (z.re - 2*z.im)) % 5
  let a := if t = 1 then 1 else if t = 4 then -1 else (0 : ℤ)
  let b := if t = 3 then 1 else if t = 2 then -1 else (0 : ℤ)
  refine ⟨⟨z.re+a,z.im+b⟩, ?_, ?_⟩
  · simp only [cross,residue,a,b,t,add_sub_cancel_left]
    split_ifs <;> norm_num <;> omega
  · intro w hw
    simp only [cross,residue] at hw
    have ha := le_abs_self (w.re-z.re)
    have hb := neg_le_abs (w.re-z.re)
    have hc := le_abs_self (w.im-z.im)
    have hd := neg_le_abs (w.im-z.im)
    have opts : (w.re = z.re ∧ w.im = z.im) ∨
        (w.re = z.re+1 ∧ w.im = z.im) ∨ (w.re = z.re-1 ∧ w.im = z.im) ∨
        (w.re = z.re ∧ w.im = z.im+1) ∨ (w.re = z.re ∧ w.im = z.im-1) := by omega
    have eq : (r - (z.re - 2*z.im)) % 5 = ((w.re-z.re)-2*(w.im-z.im)) % 5 := by omega
    clear hw
    apply Zsqrtd.ext <;> simp only [a,b,t,eq] <;> rcases opts with h|h|h|h|h <;> simp [h.1,h.2] <;> omega

lemma kernel (z : GaussianInt) : residue z = 0 ↔ base ∣ z := by
  constructor
  · intro h
    unfold residue at h
    refine ⟨⟨(2*z.re+z.im)/5,(2*z.im-z.re)/5⟩,?_⟩
    apply Zsqrtd.ext
    · change z.re = 2*((2*z.re+z.im)/5) + (-1)*1*((2*z.im-z.re)/5)
      omega
    · change z.im = 2*((2*z.im-z.re)/5) + 1*((2*z.re+z.im)/5)
      omega
  · rintro ⟨w,rfl⟩
    change (2*w.re + (-1)*1*w.im - 2*(2*w.im + 1*w.re)) % 5 = 0
    omega

theorem certificate :
    (∀ z r, 0 ≤ r → r < 5 → ∃! w, cross z w ∧ residue w = r) ∧
    (∀ z, residue z = 0 ↔ base ∣ z) ∧
    (∀ z, ∃! c, base ∣ c ∧ cross c z) := by
  refine ⟨five,kernel,fun z => ?_⟩
  have symm (c : GaussianInt) : cross c z ↔ cross z c := by
    unfold cross
    rw [abs_sub_comm z.re, abs_sub_comm z.im]
  simp_rw [← kernel, symm]
  conv => arg 1; ext; rw [and_comm]
  exact five z 0 le_rfl (by decide)

end Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard1.Cross
