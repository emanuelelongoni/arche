import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor1.SevenIdeal

abbrev R := Zsqrtd (-5)
def J : Ideal R := Ideal.span {7, ⟨3,1⟩}
def represented (n : ℤ) : Prop := ∃ x y : ℤ, n = x^2 + 5*y^2

private lemma obstruction {n : ℤ} (h : (n : ZMod 4) = 3) : ¬ represented n := by
  rintro ⟨x,y,rfl⟩
  push_cast at h
  exact (show ∀ u v : ZMod 4, u^2 + 5*v^2 ≠ 3 by decide) x y h

private lemma proper : J ≠ ⊤ := by
  intro he
  have one : (1:R) ∈ Ideal.span {7, ⟨3,1⟩} := by change (1:R) ∈ J; rw [he]; trivial
  obtain ⟨x,y,eq⟩ := Ideal.mem_span_pair.mp one
  have dvd : (7:R) ∣ (⟨3,-1⟩ : R) := by
    have prod : (7:R) ∣ (⟨3,1⟩ : R) * ⟨3,-1⟩ := ⟨2, by decide⟩
    calc
      (7:R) ∣ x*7 * ⟨3,-1⟩ + y*((⟨3,1⟩ : R)*⟨3,-1⟩) :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right prod _)
      _ = (⟨3,-1⟩ : R) := by rw [← mul_assoc y, ← add_mul, eq, one_mul]
  obtain ⟨⟨a,b⟩,h⟩ := dvd
  have e := congrArg Zsqrtd.re h
  change 3 = 7*a + (-5)*0*b at e
  omega

lemma norm_seven (g : R) (hg : J = Ideal.span {g}) : g.norm = 7 := by
  have d₁ : g ∣ 7 := Ideal.mem_span_singleton.mp (by rw [← hg]; exact Ideal.subset_span (by simp))
  have d₂ : g ∣ (⟨3,1⟩ : R) := Ideal.mem_span_singleton.mp
    (by rw [← hg]; exact Ideal.subset_span (by simp))
  have h₁ : g.norm ∣ 49 := by
    obtain ⟨x,hx⟩ := d₁
    exact ⟨x.norm, by rw [← Zsqrtd.norm_mul, ← hx]; decide⟩
  have h₂ : g.norm ∣ 14 := by
    obtain ⟨x,hx⟩ := d₂
    exact ⟨x.norm, by rw [← Zsqrtd.norm_mul, ← hx]; decide⟩
  have d : g.norm ∣ 7 := by
    convert! dvd_sub h₁ (dvd_mul_of_dvd_left h₂ 3) using 1
  have nu : g.norm ≠ 1 := by
    intro h
    have hu := (Zsqrtd.norm_eq_one_iff' (by decide) g).mp h
    exact proper (hg.trans (Ideal.span_singleton_eq_top.mpr hu))
  have lo := Zsqrtd.norm_nonneg (by decide) g
  have hi := Int.le_of_dvd (by decide : (0:ℤ) < 7) d
  interval_cases g.norm <;> norm_num at *

theorem seven :
    J ≠ ⊤ ∧ ¬ J.IsPrincipal ∧ (7 : ℤ) ∣ 3^2 + 5 ∧
    (IsSquare (-5 : ZMod 3) ∧ ¬ represented 3) ∧
    (IsSquare (-5 : ZMod 7) ∧ ¬ represented 7) ∧
    (IsSquare (-5 : ZMod 23) ∧ ¬ represented 23) ∧
    represented 29 ∧ represented 41 ∧ represented 61 := by
  refine ⟨proper, ?_, by decide, ⟨⟨1,by decide⟩, obstruction (by decide)⟩,
    ⟨⟨3,by decide⟩, obstruction (by decide)⟩, ⟨⟨8,by decide⟩, obstruction (by decide)⟩,
    ⟨3,2,by decide⟩, ⟨6,1,by decide⟩, ⟨4,3,by decide⟩⟩
  rintro ⟨⟨g,hg⟩⟩
  have hn := norm_seven g hg
  exact obstruction (n := 7) (by decide) ⟨g.re,g.im, by rw [← hn,Zsqrtd.norm_def]; ring⟩

end Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor1.SevenIdeal
