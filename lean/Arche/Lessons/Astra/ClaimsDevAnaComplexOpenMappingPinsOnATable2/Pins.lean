import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Pins

open Complex

noncomputable section

def disc : Set ℂ := {z | ‖z‖ ≤ 1}
def edge : Set ℂ := {z | ‖z‖ = 1}

lemma edge_root {w : ℂ} (hw : ‖w‖ = 1) {n : ℕ} (hn : 0 < n) :
    ∃ z ∈ edge, z ^ n = w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  refine ⟨z, (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp ?_, hz⟩
  rw [← norm_pow, hz, hw, one_pow]

theorem greatest_and_least :
    IsGreatest ((fun z : ℂ => ‖z^2 + 3‖) '' disc) 4 ∧
    IsLeast ((fun z : ℂ => ‖z^2 + 3‖) '' disc) 2 ∧
    IsLeast ((fun z : ℂ => ‖z^2 + 1/4‖) '' disc) 0 ∧
    (∀ z ∈ disc, z^2 + 3 ≠ 0) ∧
    (fun z : ℂ => z^2) '' edge = edge ∧
    I/2 ∈ disc ∧ (I/2)^2 + 1/4 = 0 := by
  have bounds (z : ℂ) (hz : ‖z‖ ≤ 1) : 2 ≤ ‖z^2 + 3‖ ∧ ‖z^2 + 3‖ ≤ 4 := by
    have h : ‖z^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have l := norm_sub_le (z^2 + 3) (z^2)
    rw [add_sub_cancel_left, Complex.norm_ofNat] at l
    have u := norm_add_le (z^2) 3
    rw [Complex.norm_ofNat] at u
    constructor <;> linarith
  have hi : I/2 ∈ disc := by norm_num [disc, norm_div]
  have zero : (I/2)^2 + 1/4 = 0 := by rw [div_pow, I_sq]; norm_num
  refine ⟨⟨⟨1, by simp [disc], ?_⟩, ?_⟩, ⟨⟨I, by simp [disc], ?_⟩, ?_⟩,
    ⟨⟨I/2, hi, by simp only [zero, norm_zero]⟩, ?_⟩, ?_, ?_, hi, zero⟩
  · norm_num
  · rintro _ ⟨z, hz, rfl⟩
    exact (bounds z hz).2
  · norm_num [I_sq]
  · rintro _ ⟨z, hz, rfl⟩
    exact (bounds z hz).1
  · rintro _ ⟨z, _, rfl⟩
    exact norm_nonneg _
  · intro z hz e
    have h := (bounds z hz).1
    rw [e, norm_zero] at h
    norm_num at h
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ‖z‖ = 1 at hz
      change ‖z^2‖ = 1
      rw [norm_pow, hz, one_pow]
    · exact fun hw => edge_root hw (by decide)

/-- Start the square at an arbitrary unit vector and rotate by quarter turns. -/
def product (a z : ℂ) : ℝ :=
  dist z a * dist z (-a) * (dist z (I*a) * dist z (-(I*a)))

lemma factor (a z : ℂ) :
    (z-a)*(z- -a)*((z-I*a)*(z- -(I*a))) = z^4-a^4 := by
  simp only [sub_neg_eq_add]
  rw [mul_comm (z-a), mul_comm (z-I*a), ← sq_sub_sq, ← sq_sub_sq, mul_pow, I_sq]
  ring

lemma product_eq (a z : ℂ) : product a z = ‖z^4-a^4‖ := by
  rw [← factor]
  simp only [product, dist_eq_norm, norm_mul]

theorem four_pins (a : ℂ) (ha : ‖a‖ = 1) :
    IsGreatest ((fun z => dist z a ^ 4) '' edge) 16 ∧
    IsGreatest (product a '' edge) 2 ∧
    (∀ z, z^4 = a^4 ↔ z = a ∨ z = -a ∨ z = I*a ∨ z = -(I*a)) ∧
    (∀ z, product a z = ‖z^4-a^4‖) ∧
    (∀ z ∈ disc, dist z a ≤ 2) ∧ dist (-a) a = 2 ∧
    (∃ z ∈ edge, z^4 = -a^4) ∧ (∀ z : ℂ, z^4 = -a^4 → product a z = 2) := by
  have bound (z : ℂ) (hz : ‖z‖ ≤ 1) : dist z a ≤ 2 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le z a]
  have antipode (w : ℂ) (hw : ‖w‖ = 1) : ‖-w - w‖ = 2 := by
    rw [show -w - w = -(2*w) by ring, norm_neg, norm_mul, hw, Complex.norm_two, mul_one]
  have opp : dist (-a) a = 2 := by rw [dist_eq_norm, antipode a ha]
  have ha4 : ‖a^4‖ = 1 := by rw [norm_pow, ha, one_pow]
  obtain ⟨u, hu, eu⟩ := edge_root (w := -(a^4)) (by rw [norm_neg, ha4]) (n := 4) (by decide)
  have peak (z : ℂ) (ez : z^4 = -a^4) : product a z = 2 := by
    rw [product_eq, ez, antipode _ ha4]
  refine ⟨⟨⟨-a, by simp [edge, ha], by norm_num [opp]⟩, ?_⟩,
    ⟨⟨u, hu, peak u eu⟩, ?_⟩, ?_, product_eq a, bound, opp, ⟨u, hu, eu⟩, peak⟩
  · rintro _ ⟨z, hz, rfl⟩
    change ‖z‖ = 1 at hz
    calc
      dist z a ^ 4 ≤ (2:ℝ)^4 := pow_le_pow_left₀ dist_nonneg (bound z hz.le) _
      _ = 16 := by norm_num
  · rintro _ ⟨z, hz, rfl⟩
    change ‖z‖ = 1 at hz
    rw [product_eq]
    apply (norm_sub_le _ _).trans
    rw [ha4, norm_pow, hz]
    norm_num
  · intro z
    rw [← sub_eq_zero, ← factor]
    simp only [mul_eq_zero, sub_eq_zero, or_assoc]

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Pins
