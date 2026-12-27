import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Ordinary

def i : GaussianInt := ⟨0,1⟩

def AllOrdinary (z : GaussianInt) : Prop :=
  ∀ w : GaussianInt, ∃ n : ℤ, z ∣ w - (n : GaussianInt)

lemma criterion (z : GaussianInt) : AllOrdinary z ↔ IsCoprime z.re z.im := by
  constructor
  · intro h
    obtain ⟨n,q,hq⟩ := h i
    have e := congrArg Zsqrtd.im hq
    simp [i] at e
    exact ⟨q.im,q.re,by linarith⟩
  · rintro ⟨u,v,h⟩ w
    let q : GaussianInt := ⟨w.im*v,w.im*u⟩
    refine ⟨w.re - (z*q).re,q,?_⟩
    apply Zsqrtd.ext
    · simp
    · simp [q]
      linear_combination -w.im * h

theorem certificate :
    (∀ z, AllOrdinary z ↔ Int.gcd z.re z.im = 1) ∧
    AllOrdinary ⟨3,4⟩ ∧ ¬ AllOrdinary ⟨3,3⟩ ∧ ¬ AllOrdinary 7 ∧
    AllOrdinary ⟨1,1⟩ ∧ ¬ AllOrdinary ⟨6,4⟩ ∧ AllOrdinary i ∧
    IsUnit i ∧ (∀ w : GaussianInt, i ∣ w - 0) ∧
    Int.gcd 3 3 = 3 ∧ Int.gcd 7 0 = 7 ∧ Int.gcd 6 4 = 2 := by
  refine ⟨fun z => (criterion z).trans Int.isCoprime_iff_gcd_eq_one,
    ?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨i,-i,by decide,by decide⟩,rfl⟩, ?_, by decide, by decide, by decide⟩
  all_goals try rw [criterion, Int.isCoprime_iff_gcd_eq_one]; decide
  intro w
  refine ⟨⟨w.im,-w.re⟩,?_⟩
  apply Zsqrtd.ext <;> simp [i]

end Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Ordinary
