import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.MinusFive

abbrev R := Zsqrtd (-5)

private lemma small (a b : R) (h : a.norm * b.norm = 9) (ha : a.norm ≤ 3) : IsUnit a := by
  have he : a.norm = a.re ^ 2 + 5 * a.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hi : a.im = 0 := by
    by_contra hn
    have : 1 ≤ a.im ^ 2 := by have := sq_pos_of_ne_zero hn; omega
    nlinarith [sq_nonneg a.re]
  rw [hi] at he
  rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
  have lo : -1 ≤ a.re := by nlinarith
  have up : a.re ≤ 1 := by nlinarith
  interval_cases a.re <;> norm_num at he <;> first | exact he | norm_num [he] at h

private lemma irr : Irreducible (3:R) := by
  refine ⟨?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
    decide
  · intro a b h
    have n : a.norm * b.norm = 9 := by rw [← Zsqrtd.norm_mul, ← h]; decide
    by_cases ha : a.norm ≤ 3
    · exact Or.inl (small a b n ha)
    · exact Or.inr (small b a ((mul_comm _ _).trans n) (by by_contra! hb; nlinarith))

private lemma no (z : R) (h : z.re = 1) : ¬ (3:R) ∣ z := by
  rintro ⟨⟨a,b⟩,rfl⟩
  change 3*a + (-5)*0*b = 1 at h
  omega

theorem three :
    (⟨1,1⟩ : R) * ⟨1,-1⟩ = 6 ∧
    (3:R) ∣ (⟨1,1⟩ : R) * ⟨1,-1⟩ ∧
    ¬ (3:R) ∣ ⟨1,1⟩ ∧ ¬ (3:R) ∣ ⟨1,-1⟩ ∧
    Irreducible (3:R) ∧ ¬ Prime (3:R) ∧
    ¬ (Ideal.span {3, ⟨1,1⟩} : Ideal R).IsPrincipal := by
  have left := no ⟨1,1⟩ rfl
  have right := no ⟨1,-1⟩ rfl
  have prod : (3:R) ∣ (⟨1,1⟩ : R) * ⟨1,-1⟩ := ⟨2, by decide⟩
  refine ⟨by decide, prod, left, right, irr, fun hp => (hp.dvd_or_dvd prod).elim left right, ?_⟩
  rintro ⟨⟨g, hg⟩⟩
  change (Ideal.span {3, ⟨1,1⟩} : Ideal R) = Ideal.span {g} at hg
  have dg : g ∣ 3 := Ideal.mem_span_singleton.mp (hg ▸ Ideal.subset_span (by simp))
  have dl : g ∣ (⟨1,1⟩ : R) := Ideal.mem_span_singleton.mp (hg ▸ Ideal.subset_span (by simp))
  obtain ⟨u,hu⟩ := dg
  rcases irr.isUnit_or_isUnit hu with h|h
  · have one : (1:R) ∈ Ideal.span {3, ⟨1,1⟩} := by
      rw [hg, Ideal.mem_span_singleton]
      exact h.dvd
    obtain ⟨x,y,he⟩ := Ideal.mem_span_pair.mp one
    apply right
    calc
      (3:R) ∣ x*3 * ⟨1,-1⟩ + y*((⟨1,1⟩ : R)*⟨1,-1⟩) :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right prod _)
      _ = (⟨1,-1⟩ : R) := by rw [← mul_assoc y, ← add_mul, he, one_mul]
  · apply left
    obtain ⟨v,hv⟩ := (show u ∣ (1:R) from h.dvd)
    exact dvd_trans (show (3:R) ∣ g from ⟨v, by rw [hu,mul_assoc,← hv,mul_one]⟩) dl

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.MinusFive
