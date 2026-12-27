import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll1.IdealProof
abbrev S := Zsqrtd (-5)

-- As in IdealsWithoutBasis.sqrt_five, look at the difference of the coordinates.
lemma parity (z : S) (hz : z ∈ (Ideal.span {2, ⟨1,1⟩} : Ideal S)) :
    (Even z.re ∧ Even z.im) ∨ (Odd z.re ∧ Odd z.im) := by
  obtain ⟨x,y,rfl⟩ := Ideal.mem_span_pair.mp hz
  simp only [Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_ofNat,
    Zsqrtd.im_ofNat,Int.even_iff,Int.odd_iff]
  norm_num
  omega

lemma nonprincipal : ¬ (Ideal.span {2, ⟨1,1⟩} : Ideal S).IsPrincipal := by
  intro h
  obtain ⟨c,hc⟩ := h.principal
  change (Ideal.span {2, ⟨1,1⟩} : Ideal S) = Ideal.span {c} at hc
  have a : c ∣ 2 := Ideal.mem_span_singleton.mp (hc ▸ Ideal.subset_span (by simp))
  have b : c ∣ (⟨1,1⟩ : S) := Ideal.mem_span_singleton.mp (hc ▸ Ideal.subset_span (by simp))
  have d (z : S) (hz : c ∣ z) : c.norm ∣ z.norm := by
    obtain ⟨w,rfl⟩ := hz
    exact ⟨w.norm,Zsqrtd.norm_mul _ _⟩
  have n : c.norm ∣ 2 := by
    have m : c.norm ∣ 4 := d _ a
    have k : c.norm ∣ 6 := d _ b
    simpa using dvd_sub k m
  have e : c.norm = c.re^2 + 5*c.im^2 := by rw [Zsqrtd.norm_def]; ring
  have le := Int.le_of_dvd two_pos n
  have i : c.im = 0 := by
    by_contra h'
    have : 1 ≤ c.im^2 := by have := sq_pos_of_ne_zero h'; omega
    nlinarith [sq_nonneg c.re]
  have u : c.norm = 1 := by
    rw [i] at e
    have hi : c.re ≤ 1 := by nlinarith
    have lo : -1 ≤ c.re := by nlinarith
    interval_cases c.re <;> norm_num at e <;> first | exact e | (rw [e] at n; norm_num at n)
  have unit := (Zsqrtd.norm_eq_one_iff' (by decide) c).mp u
  have inI : (1:S) ∈ Ideal.span {2, ⟨1,1⟩} := by
    rw [hc,Ideal.mem_span_singleton]
    exact unit.dvd
  have p := parity 1 inI
  norm_num at p

theorem certificate :
    (∀ z : S, z ∈ (Ideal.span {2, ⟨1,1⟩} : Ideal S) →
      (Even z.re ∧ Even z.im) ∨ (Odd z.re ∧ Odd z.im)) ∧
    ¬ (Ideal.span {2, ⟨1,1⟩} : Ideal S).IsPrincipal :=
  ⟨parity, nonprincipal⟩
end Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll1.IdealProof
