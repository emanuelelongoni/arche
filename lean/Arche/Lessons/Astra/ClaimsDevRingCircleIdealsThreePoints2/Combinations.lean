import Arche.Lessons.Next.N1Circle.Lengths

namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.Combinations

open Arche.Lessons.Next.N1Circle
open Arche.Lessons.Next.N1Circle.Ideals

noncomputable section

def Comb (f g z : Trig) : Prop := ∃ x y : Trig, x * f + y * g = z

theorem in_the_ideal :
    zeros (sin 1) ∩ zeros (1 - cos 1) = {1} ∧
    (∀ z, Comb (sin 1) (1 - cos 1) z ↔ val 0 z = 0) ∧
    Comb (sin 1) (1 - cos 1) (cos 1 - sin 1 - 1) ∧
    ¬ Comb (sin 1) (1 - cos 1) (cos 1) ∧
    Comb (sin 1) (1 - cos 1) (sin 2) ∧
    Comb (sin 1) (1 - cos 1) (cos 1 - cos 2) ∧
    ¬ Comb (sin 1) (1 - cos 1) (1 + cos 1) := by
  obtain ⟨hc, hz⟩ := Lengths.zeros_one_sub_cos
  have common : zeros (sin 1) ∩ zeros (1 - cos 1) = {1} := by
    rw [Gcd.zeros_sin, hz]
    ext x
    simp only [Multiset.count_inter, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]
    by_cases h : x = 1
    · subst x
      norm_num
    · simp [h]
  have criterion : ∀ z, Comb (sin 1) (1 - cos 1) z ↔ val 0 z = 0 := by
    intro z
    unfold Comb
    rw [← Ideal.mem_span_pair, Gcd.span_pair Lengths.sin_ne_zero hc, common,
      ← small_circle (norm_one (α := ℂ)), I_small one_ne_zero, RingHom.mem_ker]
    change ev 1 _ z = 0 ↔ val 0 z = 0
    simp [val]
  refine ⟨common, criterion, ?_⟩
  norm_num [criterion]

def Whole (f g : Trig) : Prop := ∀ z, Comb f g z

theorem criterion (f g : Trig) :
    Whole f g ↔ ¬ ∃ (a : ℂ) (ha : a ≠ 0), ev a ha f = 0 ∧ ev a ha g = 0 := by
  constructor
  · rintro h ⟨a,ha,hf,hg⟩
    obtain ⟨x,y,hxy⟩ := h 1
    have e := congrArg (Primes.evT a ha) hxy
    simp [Primes.evT_apply, hf, hg] at e
  · intro hn
    have hf : f ∈ Ideal.span {f,g} := Ideal.subset_span (by simp)
    have hg : g ∈ Ideal.span {f,g} := Ideal.subset_span (by simp)
    have hne : Ideal.span {f,g} ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hf hg
      exact hn ⟨1,one_ne_zero,by simp [hf,hg]⟩
    obtain ⟨D,hD,he⟩ := exists_I hne
    have he0 : D = 0 := by
      by_contra hd
      obtain ⟨a,hm⟩ := Multiset.exists_mem_of_ne_zero hd
      have ha : a ≠ 0 := fun h => hD.zero (h ▸ hm)
      have hle := I_antitone (small_le hD hm)
      rw [he, I_small ha] at hle
      exact hn ⟨a,ha,hle hf,hle hg⟩
    intro z
    apply Ideal.mem_span_pair.mp
    rw [← he, he0, I_zero]
    trivial

private theorem degreeOutside : deg (2 - cos 1 : Trig) = 1 := by
  have e : (2 - cos 1 : Trig) = Degree.line 2 (-1) 0 := by
    simp [Degree.line, sub_eq_add_neg, ← one_add_one_eq_two]
  rw [e]
  exact Degree.deg_line (by simp)

private theorem outside :
    ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ ‖refl a‖ ≠ 1 ∧ a ≠ refl a ∧
      zeros (2 - cos 1) = {a,refl a} := by
  have hd := degreeOutside
  have hn := Primes.ne_zero_of_deg (q := 2 - cos 1) (by omega)
  rcases Primes.two_zeros hd with ⟨a,b,ha,_,hz⟩ | ⟨a,ha,h1,hz⟩
  · obtain ⟨t,rfl⟩ := exists_angle ha
    have he := (mem_zeros hn (Complex.exp_ne_zero (t * Complex.I))).mp (by simp [hz])
    change val t (2 - cos 1 : Trig) = 0 at he
    rw [← one_add_one_eq_two, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_one, map_sub, map_add, map_one] at he
    norm_num at he
    have h : (2 : ℝ) - Real.cos t = 0 := by exact_mod_cast he
    linarith [Real.cos_le_one t]
  · exact ⟨a,ha,h1,by simpa [norm_refl] using h1, fun h => h1 ((refl_eq_iff ha).mp h.symm),hz⟩

theorem whole_ring :
    (∀ f g, Whole f g ↔ ¬ ∃ (a : ℂ) (ha : a ≠ 0), ev a ha f = 0 ∧ ev a ha g = 0) ∧
    (val (Real.pi / 2) (cos 1) = 0 ∧ val (Real.pi / 2) (1 - sin 1 : Trig) = 0) ∧
    cos 1 ^ 2 + sin 1 ^ 2 = 1 ∧
    (∃ a : ℂ, a ≠ 0 ∧ ‖a‖ ≠ 1 ∧ ‖refl a‖ ≠ 1 ∧ a ≠ refl a ∧
      zeros (2 - cos 1) = {a,refl a} ∧
      zeros (2 - cos 1) ∩ zeros ((2 - cos 1) * sin 1) = {a,refl a}) ∧
    (3 - cos 1) - (2 - cos 1) = 1 ∧
    ¬ Whole (cos 1) (1 - sin 1) ∧
    Whole (cos 1) (sin 1) ∧
    ¬ Whole (2 - cos 1) ((2 - cos 1) * sin 1) ∧
    Whole (2 - cos 1) (3 - cos 1) := by
  have hh : val (Real.pi / 2) (cos 1) = 0 ∧ val (Real.pi / 2) (1 - sin 1 : Trig) = 0 := by simp
  obtain ⟨a,ha,ho,hr,hne,hz⟩ := outside
  have hn := Primes.ne_zero_of_deg (q := 2 - cos 1) (by rw [degreeOutside]; simp)
  have he : ev a ha (2 - cos 1 : Trig) = 0 := (mem_zeros hn ha).mp (by simp [hz])
  refine ⟨criterion, hh, Degree.circle, ⟨a,ha,ho,hr,hne,hz,?_⟩, by ring, ?_, ?_, ?_, ?_⟩
  · rw [zeros_mul hn Lengths.sin_ne_zero, hz]
    ext x
    rw [Multiset.count_inter, Multiset.count_add, min_eq_left (Nat.le_add_right _ _)]
  · exact (criterion _ _).not.mpr (not_not.mpr ⟨_,Complex.exp_ne_zero _,hh⟩)
  · intro z
    refine ⟨z * cos 1,z * sin 1,?_⟩
    linear_combination z * Degree.circle
  · rw [criterion, not_not]
    exact ⟨a,ha,he,by rw [Subalgebra.coe_mul, map_mul, he, zero_mul]⟩
  · intro z
    exact ⟨-z,z,by ring⟩

end
end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.Combinations
