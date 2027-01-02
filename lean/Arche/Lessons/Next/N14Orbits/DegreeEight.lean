import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.OrbitAsMap

/-! The equation `c(c(c(t))) = t` for `c(t) = 2t² - 1` (`x.top.orbits.equation-of-degree-eight`). -/

namespace Arche.Lessons.Next.N14Orbits.DegreeEight

open Function Real Arche.Lessons.Next.N14Orbits.OrbitAsMap

/-- The step `c(t) = 2t² - 1`. -/
def c (t : ℝ) : ℝ := 2 * t ^ 2 - 1

/-- The map `h(x) = cos 2πx` on the circle `ℝ/ℤ`. -/
noncomputable def h : UnitAddCircle → ℝ :=
  Periodic.lift (f := fun x : ℝ => cos (2 * π * x)) (c := 1) fun x => by
    change cos (2 * π * (x + 1)) = cos (2 * π * x)
    rw [mul_add, mul_one, cos_add_two_pi]

theorem h_coe (x : ℝ) : h (x : UnitAddCircle) = cos (2 * π * x) := rfl

theorem h_continuous : Continuous h :=
  continuous_quot_lift _ (by fun_prop)

theorem c_cos (θ : ℝ) : c (cos θ) = cos (2 * θ) := (cos_two_mul θ).symm

/-- Step 1. Doubling on the circle becomes `c` on the interval. -/
theorem step1 : Semiconj h (fun x => (2 : ℕ) • x) c := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    change h ((2 • x : ℝ) : UnitAddCircle) = c (h (x : UnitAddCircle))
    rw [h_coe, h_coe, c_cos]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

theorem h_mem (x : UnitAddCircle) : h x ∈ Set.Icc (-1 : ℝ) 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H x => exact cos_mem_Icc _

theorem c_maps : Set.MapsTo c (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
  rintro t ⟨h1, h2⟩
  constructor <;> unfold c <;> nlinarith

/-- Step 2. If `8x ≡ x` or `8x ≡ -x` modulo `1`, then `cos 2πx` is a solution. -/
theorem step2 (x : UnitAddCircle) (hx : (8 : ℕ) • x = x ∨ (8 : ℕ) • x = -x) :
    c (c (c (h x))) = h x := by
  have h1 : c (c (c (h x))) = h ((8 : ℕ) • x) := by
    rw [← step1 x, ← step1, ← step1]
    congr 1
    simp only [← mul_nsmul]
  have hneg : ∀ y : UnitAddCircle, h (-y) = h y := fun y => by
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      change h ((-y : ℝ) : UnitAddCircle) = h (y : UnitAddCircle)
      rw [h_coe, h_coe, mul_neg, cos_neg]
  rcases hx with hx | hx
  · rw [h1, hx]
  · rw [h1, hx, hneg]

theorem sol7 (k : ℕ) : c (c (c (cos (2 * π * k / 7)))) = cos (2 * π * k / 7) := by
  have := step2 ((k / 7 : ℝ) : UnitAddCircle) (Or.inl ?_)
  · rwa [h_coe, ← mul_div_assoc] at this
  · rw [← AddCircle.coe_nsmul, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp only [nsmul_eq_mul, zsmul_eq_mul]; push_cast; ring⟩

theorem sol9 (k : ℕ) : c (c (c (cos (2 * π * k / 9)))) = cos (2 * π * k / 9) := by
  have := step2 ((k / 9 : ℝ) : UnitAddCircle) (Or.inr ?_)
  · rwa [h_coe, ← mul_div_assoc] at this
  · rw [← AddCircle.coe_nsmul, ← sub_eq_zero, sub_neg_eq_add, ← AddCircle.coe_add,
      AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp only [nsmul_eq_mul, zsmul_eq_mul]; push_cast; ring⟩

/-- The eight fractions `x` with `0 ≤ x < 1/2`. -/
def fractions : Finset ℚ := {0, 1/7, 2/7, 3/7, 1/9, 2/9, 3/9, 4/9}

/-- The eight numbers of the answer. -/
noncomputable def answer : Finset ℝ := fractions.image fun q : ℚ => cos (2 * π * q)

/-- Step 3, first part: the angles lie in `[0, π]`, where the cosine is injective, so the eight
numbers are different. -/
theorem answer_card : answer.card = 8 := by
  have hc : fractions.card = 8 := by decide +kernel
  have hb : ∀ q ∈ fractions, 0 ≤ q ∧ q ≤ 1 / 2 := by decide +kernel
  rw [answer, Finset.card_image_of_injOn, hc]
  have hm : ∀ q ∈ fractions, 2 * π * (q : ℝ) ∈ Set.Icc 0 π := fun q hq => by
    have h0 : (0 : ℝ) ≤ q := by exact_mod_cast (hb q hq).1
    have h1 : (q : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).2 (hb q hq).2
      push_cast at this; exact this
    have := pi_pos
    constructor
    · positivity
    · nlinarith
  intro q hq r hr he
  have h1 := injOn_cos (hm q hq) (hm r hr) he
  exact_mod_cast mul_left_cancel₀ (by positivity) h1

theorem mem_answer (t : ℝ) : t ∈ answer ↔
    (∃ k : ℕ, k ≤ 3 ∧ t = cos (2 * π * k / 7)) ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ t = cos (2 * π * k / 9) := by
  constructor
  · intro ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
    simp only [fractions, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, by norm_num, by norm_num⟩
    · exact Or.inl ⟨1, by norm_num, by push_cast; congr 1; ring⟩
    · exact Or.inl ⟨2, by norm_num, by push_cast; congr 1; ring⟩
    · exact Or.inl ⟨3, by norm_num, by push_cast; congr 1; ring⟩
    · exact Or.inr ⟨1, by norm_num, by norm_num, by push_cast; congr 1; ring⟩
    · exact Or.inr ⟨2, by norm_num, by norm_num, by push_cast; congr 1; ring⟩
    · exact Or.inr ⟨3, by norm_num, by norm_num, by push_cast; congr 1; ring⟩
    · exact Or.inr ⟨4, by norm_num, by norm_num, by push_cast; congr 1; ring⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, h1, hk, rfl⟩)
    · refine Finset.mem_image.2 ⟨(k : ℚ) / 7, ?_, by push_cast; congr 1; ring⟩
      interval_cases k <;> decide +kernel
    · refine Finset.mem_image.2 ⟨(k : ℚ) / 9, ?_, by push_cast; congr 1; ring⟩
      interval_cases k <;> decide +kernel

open Polynomial in
/-- `c³(t) - t` as a polynomial. -/
noncomputable def P : ℝ[X] := 2 * (2 * (2 * X ^ 2 - 1) ^ 2 - 1) ^ 2 - 1 - X

theorem P_eval (t : ℝ) : P.eval t = c (c (c t)) - t := by
  simp [P, c]

theorem P_degree : P.natDegree = 8 := by
  unfold P
  compute_degree!

/-- Step 3. The eight numbers are all the solutions. -/
theorem step3 (t : ℝ) : c (c (c t)) = t ↔ t ∈ answer := by
  have hP : P ≠ 0 := fun h0 => by have := P_degree; rw [h0] at this; simp at this
  have hroot : ∀ s, s ∈ P.roots.toFinset ↔ c (c (c s)) = s := fun s => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, P_eval, sub_eq_zero]
  have hsub : answer ⊆ P.roots.toFinset := fun s hs => by
    rw [hroot]
    rcases (mem_answer s).1 hs with ⟨k, _, rfl⟩ | ⟨k, _, _, rfl⟩
    · exact sol7 k
    · exact sol9 k
  have hle : P.roots.toFinset.card ≤ answer.card := by
    rw [answer_card, ← P_degree]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
  rw [← hroot, Finset.eq_of_subset_of_card_le hsub hle]

/-- Step 4, the fixed points. -/
theorem fixed (t : ℝ) : c t = t ↔ t = 1 ∨ t = -1 / 2 := by
  constructor
  · intro ht
    have : (t - 1) * (t - -1 / 2) = 0 := by unfold c at ht; linear_combination ht / 2
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h1)
  · rintro (rfl | rfl) <;> norm_num [c]

theorem cos_third : cos (2 * π * 3 / 9) = -1 / 2 := by
  rw [show 2 * π * 3 / 9 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num

/-- Step 4: six of the eight solutions are not fixed. -/
theorem six : {t : ℝ | c (c (c t)) = t ∧ c t ≠ t}.ncard = 6 := by
  have h1 : (1 : ℝ) ∈ answer := (step3 1).1 (by norm_num [c])
  have h2 : (-1 / 2 : ℝ) ∈ answer := (step3 _).1 (by norm_num [c])
  have h3 : {t : ℝ | c (c (c t)) = t ∧ c t ≠ t} = ((answer \ {1, -1 / 2} : Finset ℝ) : Set ℝ) := by
    ext t; simp [step3, fixed]
  rw [h3, Set.ncard_coe_finset, Finset.card_sdiff_of_subset, answer_card, Finset.card_pair]
  · norm_num
  · intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact h1
    · rw [Finset.mem_singleton.1 ht]; exact h2

/-- Step 4: a solution that is not fixed has the least period `3`. -/
theorem least_three {t : ℝ} (ht : c (c (c t)) = t) (hf : c t ≠ t) : LeastPeriod c t 3 := by
  refine ⟨⟨by norm_num, ht⟩, fun m ⟨h1, hm⟩ => ?_⟩
  by_contra hlt
  have : m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl
  · exact hf hm
  · have h2 : c (c t) = t := hm
    rw [h2] at ht
    exact hf ht

/-- Step 4, the two cycles. -/
theorem cycle7 : c (cos (2 * π / 7)) = cos (4 * π / 7) ∧ c (cos (4 * π / 7)) = cos (6 * π / 7) ∧
    c (cos (6 * π / 7)) = cos (2 * π / 7) := by
  have h8 : cos (8 * π / 7) = cos (6 * π / 7) := by
    rw [← cos_two_pi_sub]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [c_cos]; congr 1; ring
  · rw [c_cos, ← h8]; congr 1; ring
  · rw [← h8, c_cos, ← cos_sub_two_pi]; congr 1; ring

theorem cycle9 : c (cos (2 * π / 9)) = cos (4 * π / 9) ∧ c (cos (4 * π / 9)) = cos (8 * π / 9) ∧
    c (cos (8 * π / 9)) = cos (2 * π / 9) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [c_cos]; congr 1; ring
  · rw [c_cos]; congr 1; ring
  · rw [c_cos, ← cos_two_pi_sub]; congr 1; ring

/-- `x.top.orbits.equation-of-degree-eight.solution`. (a) `h(x) = cos 2πx` is a continuous map of
systems from the doubling of the circle to `c` on `[-1, 1]`. (b) The real solutions of
`c(c(c(t))) = t` are the eight different numbers `cos (2πk/7)`, `0 ≤ k ≤ 3`, and `cos (2πk/9)`,
`1 ≤ k ≤ 4`. (c) The fixed points of `c` are `1` and `cos (2π/3) = -1/2`, the other six
solutions have the least period `3`, and they form the two stated cycles. -/
theorem degree_eight :
    ((∀ x : ℝ, h (x : UnitAddCircle) = cos (2 * π * x)) ∧ Continuous h ∧
      (∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) ∧ Set.MapsTo c (Set.Icc (-1) 1) (Set.Icc (-1) 1) ∧
      Semiconj h (fun x => (2 : ℕ) • x) c) ∧
    (P.natDegree = 8 ∧ (∀ t, P.eval t = c (c (c t)) - t) ∧
      {t : ℝ | c (c (c t)) = t}.ncard = 8 ∧
      ∀ t : ℝ, c (c (c t)) = t ↔ (∃ k : ℕ, k ≤ 3 ∧ t = cos (2 * π * k / 7)) ∨
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ t = cos (2 * π * k / 9)) ∧
    ((∀ t, c t = t ↔ t = 1 ∨ t = cos (2 * π / 3)) ∧ cos (2 * π / 3) = -1 / 2 ∧
      {t : ℝ | c (c (c t)) = t ∧ c t ≠ t}.ncard = 6 ∧
      (∀ t, c (c (c t)) = t → c t ≠ t → LeastPeriod c t 3 ∧
        (t ∈ ({cos (2 * π / 7), cos (4 * π / 7), cos (6 * π / 7)} : Set ℝ) ∨
          t ∈ ({cos (2 * π / 9), cos (4 * π / 9), cos (8 * π / 9)} : Set ℝ))) ∧
      (c (cos (2 * π / 7)) = cos (4 * π / 7) ∧ c (cos (4 * π / 7)) = cos (6 * π / 7) ∧
        c (cos (6 * π / 7)) = cos (2 * π / 7)) ∧
      (c (cos (2 * π / 9)) = cos (4 * π / 9) ∧ c (cos (4 * π / 9)) = cos (8 * π / 9) ∧
        c (cos (8 * π / 9)) = cos (2 * π / 9))) := by
  have h3 : cos (2 * π / 3) = -1 / 2 := by rw [← cos_third]; congr 1; ring
  refine ⟨⟨h_coe, h_continuous, h_mem, c_maps, step1⟩, ⟨P_degree, P_eval, ?_, fun t => ?_⟩,
    fun t => ?_, h3, six, fun t ht hf => ⟨least_three ht hf, ?_⟩, cycle7, cycle9⟩
  · have : {t : ℝ | c (c (c t)) = t} = (answer : Set ℝ) := Set.ext step3
    rw [this, Set.ncard_coe_finset, answer_card]
  · rw [step3, mem_answer]
  · rw [h3, fixed]
  · have hne := fun h' => hf ((fixed t).2 h')
    rcases (mem_answer t).1 ((step3 t).1 ht) with ⟨k, hk, rfl⟩ | ⟨k, h1, hk, rfl⟩
    · left
      interval_cases k
      · exact absurd (Or.inl (by norm_num)) hne
      · left; congr 1; push_cast; ring
      · right; left; congr 1; push_cast; ring
      · right; right; change _ = _; congr 1; push_cast; ring
    · right
      interval_cases k
      · left; congr 1; push_cast; ring
      · right; left; congr 1; push_cast; ring
      · exact absurd (Or.inr (by exact_mod_cast cos_third)) hne
      · right; right; change _ = _; congr 1; push_cast; ring

end Arche.Lessons.Next.N14Orbits.DegreeEight
