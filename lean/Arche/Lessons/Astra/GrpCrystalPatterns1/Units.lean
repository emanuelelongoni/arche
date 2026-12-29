import Arche.Lessons.Astra.GrpCrystalPatterns1.Negative

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Units
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Lattices

variable {n : ℕ} {u : ℂ}

def Power (n : ℕ) (u : ℂ) := ∃ A ∈ C n, A 1 = u

lemma power_one (n : ℕ) : Power n 1 := ⟨1,one_mem _,rfl⟩
lemma power_next (p : Power n u) : Power n ((ζ n:ℂ)*u) := by
  obtain ⟨A,a,rfl⟩ := p
  exact ⟨R n*A,mul_mem (Subgroup.mem_zpowers _) a,rfl⟩

lemma power_four (p : Power 4 u) : Power 4 (Complex.I*u) := fourth ▸ power_next p
lemma power_three (p : Power 3 u) : Power 3 (ω*u) := power_next p
lemma power_six (p : Power 6 u) : Power 6 ((1+ω)*u) := sixth ▸ power_next p

lemma hex_unit (h : u ∈ L .hex) (m : ‖u‖ = 1) :
    u = 1 ∨ u = ω ∨ u = -1-ω ∨ u = -1 ∨ u = -ω ∨ u = 1+ω := by
  obtain ⟨⟨a,b⟩,rfl⟩ := h
  have E : (ω.re)^2 + (ω.im)^2 = 1 := by
    rw [pow_two,pow_two,← Complex.normSq_apply]; exact Circle.normSq_coe _
  rw [real_ω] at E
  have v := congrArg (· ^ 2) m
  rw [Complex.sq_norm,Complex.normSq_apply,lc_re,lc_im] at v
  simp only [P,Q,Complex.one_re,Complex.one_im,real_ω] at v
  have eq : (a:ℝ)^2 - a*b + (b:ℝ)^2 = 1 := by
    linear_combination v - (b:ℝ)^2 * E
  have hz : a^2-a*b+b^2 = (1:ℤ) := by exact_mod_cast eq
  have ha : a^2 ≤ 1 := by nlinarith [sq_nonneg (a-2*b)]
  have hb : b^2 ≤ 1 := by nlinarith [sq_nonneg (b-2*a)]
  have l : -1 ≤ a := by nlinarith
  have r : a ≤ 1 := by nlinarith
  have s : -1 ≤ b := by nlinarith
  have t : b ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> norm_num [lc_apply,P,Q,sub_eq_add_neg] at hz <;> norm_num [lc_apply,P,Q,sub_eq_add_neg]

lemma sq_unit (h : u ∈ L .square) (m : ‖u‖ = 1) :
    u = 1 ∨ u = Complex.I ∨ u = -1 ∨ u = -Complex.I := by
  obtain ⟨⟨a,b⟩,rfl⟩ := h
  have v := congrArg (· ^ 2) m
  rw [Complex.sq_norm,Complex.normSq_apply,lc_re,lc_im] at v
  simp [P,Q] at v
  have hz : a^2+b^2 = (1:ℤ) := by rw [pow_two,pow_two]; exact_mod_cast v
  have l : -1 ≤ a := by nlinarith [sq_nonneg b]
  have r : a ≤ 1 := by nlinarith [sq_nonneg b]
  have s : -1 ≤ b := by nlinarith [sq_nonneg a]
  have t : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> norm_num [lc_apply,P,Q] at hz <;> norm_num [lc_apply,P,Q,sub_eq_add_neg]

lemma square_power (h : u ∈ L .square) (m : ‖u‖ = 1) : Power 4 u := by
  have i : Power 4 Complex.I := by simpa using power_four (power_one 4)
  have a : Power 4 (-1) := by simpa using power_four i
  have b : Power 4 (-Complex.I) := by simpa using power_four a
  rcases sq_unit h m with rfl|rfl|rfl|rfl
  · exact power_one _
  · exact i
  · exact a
  · exact b

lemma three_power (h : u ∈ L .hex) (m : ‖u‖ = 1) : Power 3 u ∨ Power 3 (-u) := by
  have i : Power 3 ω := by simpa using power_three (power_one 3)
  have a : Power 3 (-1-ω) := by rw [← square_ω,pow_two]; exact power_three i
  rcases hex_unit h m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (power_one _)
  · exact Or.inl i
  · exact Or.inl a
  · right; rw [neg_neg]; exact power_one _
  · right; rw [neg_neg]; exact i
  · right; rw [show -(1+ω) = -1-ω by ring]; exact a

lemma six_power (h : u ∈ L .hex) (m : ‖u‖ = 1) : Power 6 u := by
  have v : Power 6 (1+ω) := by simpa using power_six (power_one 6)
  have w : Power 6 ω := by
    convert power_six v using 1
    linear_combination -square_ω
  have a : Power 6 (-1) := by
    convert power_six w using 1
    linear_combination -square_ω
  have d : Power 6 (-1-ω) := by convert power_six a using 1; ring
  have e : Power 6 (-ω) := by
    convert power_six d using 1
    linear_combination square_ω
  rcases hex_unit h m with rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact power_one _

end Arche.Lessons.Astra.GrpCrystalPatterns1.Units
