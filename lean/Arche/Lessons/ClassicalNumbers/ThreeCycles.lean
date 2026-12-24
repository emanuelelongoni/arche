import Arche.Lessons.ClassicalNumbers.ChebyshevPoints

namespace Arche.Lessons.ClassicalNumbers.ThreeCycles

open Real

/-- The map of the problem. -/
def f (x : ℝ) : ℝ := 2 * x ^ 2 - 1

/-- A set of three different numbers `x`, `f x`, `f (f x)` with `f (f (f x)) = x`. -/
def IsCycle (s : Set ℝ) : Prop :=
  ∃ x, f (f (f x)) = x ∧ x ≠ f x ∧ x ≠ f (f x) ∧ f x ≠ f (f x) ∧ s = {x, f x, f (f x)}

/-- Doubling the angle. -/
lemma f_cos (u : ℝ) : f (cos u) = cos (2 * u) := (cos_two_mul u).symm

/-- The map is the Chebyshev polynomial `T₂`. -/
lemma f_eq : f = ChebyshevPoints.map 2 := by
  funext x
  simp [f, ChebyshevPoints.map, Polynomial.Chebyshev.T_two]

/-- The cosines of the sevenths and of the ninths of a full turn. -/
noncomputable def c7 (k : ℕ) : ℝ := cos (2 * π * k / 7)
noncomputable def c9 (k : ℕ) : ℝ := cos (2 * π * k / 9)

noncomputable def eight : Finset ℝ :=
  (Finset.range 4).image c7 ∪ (Finset.Icc 1 4).image c9

lemma angle7 {k : ℕ} (hk : k < 4) : 2 * π * k / 7 ∈ Set.Icc 0 π := by
  have : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hk
  have := pi_pos
  exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩

lemma angle9 {k : ℕ} (hk : k ≤ 4) : 2 * π * k / 9 ∈ Set.Icc 0 π := by
  have : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have := pi_pos
  exact ⟨by positivity, by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩

/-- The cosine is injective on `[0,π]`, so different angles give different numbers. -/
lemma inj7 {j k : ℕ} (hj : j < 4) (hk : k < 4) (e : c7 j = c7 k) : j = k := by
  have h := injOn_cos (angle7 hj) (angle7 hk) e
  have := pi_ne_zero
  field_simp at h
  exact_mod_cast h

lemma inj9 {j k : ℕ} (hj : j ≤ 4) (hk : k ≤ 4) (e : c9 j = c9 k) : j = k := by
  have h := injOn_cos (angle9 hj) (angle9 hk) e
  have := pi_ne_zero
  field_simp at h
  exact_mod_cast h

lemma ne79 {j k : ℕ} (hj : j < 4) (hk : 1 ≤ k) (hk' : k ≤ 4) : c7 j ≠ c9 k := by
  intro e
  have h := injOn_cos (angle7 hj) (angle9 hk') e
  have := pi_ne_zero
  field_simp at h
  have : j * 9 = 7 * k := by exact_mod_cast (by linarith : (j : ℝ) * 9 = 7 * k)
  omega

lemma card_eight : eight.card = 8 := by
  rw [eight, Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
    Finset.card_image_of_injOn]
  · simp
  · intro j hj k hk e
    exact inj9 (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hk).2 e
  · intro j hj k hk e
    exact inj7 (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) e
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact ne79 (Finset.mem_range.mp hj) h1 h2 e.symm

/-- `8φ = φ + 2πk` for `φ = 2πk/7`. -/
lemma return7 (k : ℕ) : f (f (f (c7 k))) = c7 k := by
  rw [c7, f_cos, f_cos, f_cos, ← cos_add_nat_mul_two_pi (2 * π * k / 7) k]
  congr 1
  ring

/-- `8φ = -φ + 2πk` for `φ = 2πk/9`. -/
lemma return9 (k : ℕ) : f (f (f (c9 k))) = c9 k := by
  rw [c9, f_cos, f_cos, f_cos, ← cos_neg (2 * π * k / 9),
    ← cos_add_nat_mul_two_pi (-(2 * π * k / 9)) k]
  congr 1
  ring

/-- x.nt.second-proofs.three-cycles.solution, step 1. -/
theorem returning : {x : ℝ | f (f (f x)) = x} = eight := by
  have count := ChebyshevPoints.count (a := 2) le_rfl (m := 3) (by norm_num)
  have fin := ChebyshevPoints.finite (a := 2) le_rfl (m := 3) (by norm_num)
  rw [← f_eq] at count fin
  change {x : ℝ | f (f (f x)) = x}.ncard = 2 ^ 3 at count
  change {x : ℝ | f (f (f x)) = x}.Finite at fin
  symm
  apply Set.eq_of_subset_of_ncard_le _ _ fin
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      exact return7 k
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      exact return9 k
  · rw [count, Set.ncard_coe_finset, card_eight]
    norm_num

lemma to72 : f (c7 1) = c7 2 := by
  rw [c7, c7, f_cos]; congr 1; push_cast; ring
/-- The cosine of `8π/7` is that of `6π/7`. -/
lemma to73 : f (c7 2) = c7 3 := by
  rw [c7, c7, f_cos, ← cos_two_pi_sub]; congr 1; push_cast; ring
/-- The cosine of `16π/7` is that of `2π/7`. -/
lemma to71 : f (c7 3) = c7 1 := by rw [← to73, ← to72, return7]

lemma to92 : f (c9 1) = c9 2 := by
  rw [c9, c9, f_cos]; congr 1; push_cast; ring
lemma to94 : f (c9 2) = c9 4 := by
  rw [c9, c9, f_cos]; congr 1; push_cast; ring
/-- The cosine of `16π/9` is that of `2π/9`. -/
lemma to91 : f (c9 4) = c9 1 := by
  rw [c9, c9, f_cos, ← cos_two_pi_sub]; congr 1; push_cast; ring

/-- The two remaining numbers are fixed by `f`. -/
lemma fixed70 : f (c7 0) = c7 0 := by simp [c7, f]; norm_num
lemma fixed93 : f (c9 3) = c9 3 := by
  rw [c9, f_cos, ← cos_two_pi_sub]; congr 1; push_cast; ring

/-- A cycle may be read from any of its points. -/
lemma turn (a b c : ℝ) : ({a, b, c} : Set ℝ) = {b, c, a} := by
  rw [Set.insert_comm, Set.pair_comm a c]

/-- x.nt.second-proofs.three-cycles.solution, step 2, in the names `c7`, `c9`. -/
theorem cycles (s : Set ℝ) :
    IsCycle s ↔ s = {c7 1, c7 2, c7 3} ∨ s = {c9 1, c9 2, c9 4} := by
  constructor
  · rintro ⟨x, ret, ne, -, -, rfl⟩
    have mem : x ∈ eight := by
      have : x ∈ {x : ℝ | f (f (f x)) = x} := ret
      rwa [returning] at this
    rcases Finset.mem_union.mp mem with h | h
    · left
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      have hk := Finset.mem_range.mp hk
      interval_cases k
      · exact (ne fixed70.symm).elim
      · rw [to72, to73]
      · rw [to73, to71, ← turn]
      · rw [to71, to72, turn]
    · right
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      interval_cases k
      · rw [to92, to94]
      · rw [to94, to91, ← turn]
      · exact (ne fixed93.symm).elim
      · rw [to91, to92, turn]
  · rintro (rfl | rfl)
    · refine ⟨c7 1, return7 1, ?_, ?_, ?_, ?_⟩ <;> rw [to72] <;> try rw [to73]
      all_goals intro e; exact absurd (inj7 (by norm_num) (by norm_num) e) (by norm_num)
    · refine ⟨c9 1, return9 1, ?_, ?_, ?_, ?_⟩ <;> rw [to92] <;> try rw [to94]
      all_goals intro e; exact absurd (inj9 (by norm_num) (by norm_num) e) (by norm_num)

/-- x.nt.second-proofs.three-cycles.solution. There are exactly two cycles of
length three of `x ↦ 2x² - 1`. -/
theorem threeCycles :
    {s : Set ℝ | IsCycle s} =
      {{cos (2 * π / 7), cos (4 * π / 7), cos (6 * π / 7)},
        {cos (2 * π / 9), cos (4 * π / 9), cos (8 * π / 9)}} ∧
    ({cos (2 * π / 7), cos (4 * π / 7), cos (6 * π / 7)} : Set ℝ) ≠
      {cos (2 * π / 9), cos (4 * π / 9), cos (8 * π / 9)} := by
  have a1 : cos (2 * π / 7) = c7 1 := by rw [c7]; congr 1; push_cast; ring
  have a2 : cos (4 * π / 7) = c7 2 := by rw [c7]; congr 1; push_cast; ring
  have a3 : cos (6 * π / 7) = c7 3 := by rw [c7]; congr 1; push_cast; ring
  have b1 : cos (2 * π / 9) = c9 1 := by rw [c9]; congr 1; push_cast; ring
  have b2 : cos (4 * π / 9) = c9 2 := by rw [c9]; congr 1; push_cast; ring
  have b4 : cos (8 * π / 9) = c9 4 := by rw [c9]; congr 1; push_cast; ring
  rw [a1, a2, a3, b1, b2, b4]
  refine ⟨Set.ext fun s => cycles s, fun e => ?_⟩
  have : c7 1 ∈ ({c9 1, c9 2, c9 4} : Set ℝ) := e ▸ Set.mem_insert _ _
  rcases this with h | h | h
  all_goals exact ne79 (by norm_num) (by norm_num) (by norm_num) h

end Arche.Lessons.ClassicalNumbers.ThreeCycles
