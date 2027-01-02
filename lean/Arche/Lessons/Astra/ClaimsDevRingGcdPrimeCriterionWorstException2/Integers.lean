import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Integers

def Avoid (I : Ideal ℤ) := ∀ n : ℕ, (6:ℤ)^n ∉ I
def Best (a : ℤ) := Maximal Avoid (Ideal.span {a})

private lemma best (p : ℤ) (hp : Prime p) (h6 : ¬ p ∣ 6) : Best p := by
  constructor
  · intro n h
    exact h6 (hp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp h))
  · intro J hJ hle
    have hne : J ≠ ⊤ := by rintro rfl; exact hJ 0 (by simp)
    exact (PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible).eq_of_le hne hle |>.ge

private lemma enlarge (a : ℤ) (h : 5 ∣ a) (hh : ¬ a ∣ 5) : ¬ Best a := by
  intro ha
  have b := best 5 (by norm_num) (by decide)
  have he := ha.2 b.1 ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr h))
  exact hh (Ideal.mem_span_singleton.mp (he (Ideal.subset_span (by simp))))

theorem largest : ¬ Best 0 ∧ Best 5 ∧ Best 7 ∧ ¬ Best 10 ∧ Best 11 ∧ ¬ Best 4 ∧ ¬ Best 35 := by
  refine ⟨enlarge _ (by decide) (by decide), best _ (by norm_num) (by decide),
    best _ (by norm_num) (by decide), enlarge _ (by decide) (by decide),
    best _ (by norm_num) (by decide), ?_, enlarge _ (by decide) (by decide)⟩
  exact fun h => h.1 2 (Ideal.mem_span_singleton.mpr (by decide))

def Closed (P : ℤ → Prop) := P 1 ∧ ∀ x y, P x → P y → P (x*y)

theorem closed :
    Closed Odd ∧ ¬ Closed (fun x => ¬ 6 ∣ x) ∧
    Closed (fun x => ∃ n : ℕ, x = 6^n) ∧ Closed (fun x => ¬ 7 ∣ x) ∧ ¬ Closed Even := by
  refine ⟨⟨odd_one,fun _ _ h k => h.mul k⟩, ?_, ⟨⟨0,by simp⟩,?_⟩,
    ⟨by decide,?_⟩,fun h => (by decide : ¬ Even (1:ℤ)) h.1⟩
  · exact fun h => h.2 2 3 (by decide) (by decide) (by decide)
  · rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n,(pow_add _ _ _).symm⟩
  · intro x y hx hy hd
    exact ((show Prime (7:ℤ) by norm_num).dvd_or_dvd hd).elim hx hy

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Integers
