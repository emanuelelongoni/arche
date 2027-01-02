import Arche.Lessons.Next.N10Roads.Knot

/-! Certificate for `x.geo.roads.four-sides.solution`. -/

namespace Arche.Lessons.Next.N10Roads.FourSides
open Set Real MeasureTheory SharedC Summits InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section

/-! ### Part (a) -/

/-- The corners `(0,0,0)`, `(1,0,0)`, `(1,1,0)`, `(0,1,1)`. -/
def four : ZMod 4 → E3 :=
  ![!₂[(0:ℝ),0,0], !₂[(1:ℝ),0,0], !₂[(1:ℝ),1,0], !₂[(0:ℝ),1,1]]

lemma side0 : four 1 - four 0 = !₂[(1:ℝ),0,0] := by
  ext i; fin_cases i <;> simp [four]
lemma side1 : four 2 - four 1 = !₂[(0:ℝ),1,0] := by
  ext i; fin_cases i <;> simp [four]
lemma side2 : four 3 - four 2 = !₂[(-1:ℝ),0,1] := by
  ext i; fin_cases i <;> simp [four]
lemma side3 : four 0 - four 3 = !₂[(0:ℝ),-1,-1] := by
  ext i; fin_cases i <;> simp [four]

lemma ip (a b c a' b' c' : ℝ) : ⟪(!₂[a,b,c] : E3), !₂[a',b',c']⟫ = a*a' + b*b' + c*c' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Step 1. The directions of the sides, three right angles and one angle of `120°`. -/
lemma part_a : K four = 13*π/6 := by
  have t0 : turn four 0 = π/2 := by
    rw [turn, ← inner_eq_zero_iff_angle_eq_pi_div_two]
    change ⟪four 0 - four 3, four 1 - four 0⟫ = 0
    rw [side3, side0, ip]; norm_num
  have t1 : turn four 1 = π/2 := by
    rw [turn, ← inner_eq_zero_iff_angle_eq_pi_div_two]
    change ⟪four 1 - four 0, four 2 - four 1⟫ = 0
    rw [side0, side1, ip]; norm_num
  have t2 : turn four 2 = π/2 := by
    rw [turn, ← inner_eq_zero_iff_angle_eq_pi_div_two]
    change ⟪four 2 - four 1, four 3 - four 2⟫ = 0
    rw [side1, side2, ip]; norm_num
  have t3 : turn four 3 = 2*π/3 := by
    change angle (four 3 - four 2) (four 0 - four 3) = _
    have n1 : ‖four 3 - four 2‖ = √2 := by
      rw [side2, norm_eq_sqrt_real_inner, ip]; norm_num
    have n2 : ‖four 0 - four 3‖ = √2 := by
      rw [side3, norm_eq_sqrt_real_inner, ip]; norm_num
    rw [angle, n1, n2, side2, side3, ip, mul_self_sqrt (by norm_num),
      show (-1*0 + 0*(-1) + 1*(-1))/2 = -(1/2:ℝ) by norm_num, arccos_neg, ← cos_pi_div_three,
      arccos_cos (by positivity) (by linarith [pi_pos])]
    ring
  have : K four = turn four 0 + turn four 1 + turn four 2 + turn four 3 := Fin.sum_univ_four _
  rw [this, t0, t1, t2, t3]; ring

/-! ### Part (b) -/

variable {n : ℕ} [NeZero n]

/-- Step 2. Neighbours cannot both be summits. -/
lemma mu_le (p : ZMod n → E3) (e : E3) : mu p e ≤ n/2 := by
  classical
  let T : Finset (ZMod n) := Finset.univ.filter (Summit p e)
  let T' := T.image (· + 1)
  have dis : Disjoint T T' := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
    have a := (Finset.mem_filter.mp hi).2.1
    have b := (Finset.mem_filter.mp hj).2.2
    rw [add_sub_cancel_right] at a
    exact lt_asymm a b
  have c := Finset.card_le_univ (T ∪ T')
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (add_left_injective 1),
    ZMod.card] at c
  have : mu p e = T.card := by rw [mu, Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

/-- The sum is `2π` times the mean of the number of summits. -/
lemma part_b (p : ZMod n → E3) (ne : ∀ i, p (i+1) ≠ p i) : K p ≤ 2*π*(n/2 : ℕ) := by
  obtain ⟨-, -, int, mean, -, -⟩ := summits p ne
  have := integral_mono int (integrable_const ((n/2 : ℕ) : ℝ)) fun e => by
    exact_mod_cast mu_le p (e : E3)
  rw [average_eq, smul_eq_mul] at mean
  rw [integral_const, smul_eq_mul] at this
  have m := mul_le_mul_of_nonneg_left this (inv_pos.mpr area_pos).le
  rw [mean, ← mul_assoc, inv_mul_cancel₀ area_pos.ne', one_mul, div_le_iff₀ (by positivity)] at m
  linarith

/-! ### Part (c) -/

omit [NeZero n] in
/-- Step 3. In a polygon without crossings no side goes straight back on the one before. -/
lemma turn_lt {p : ZMod n → E3} (P : Simple p) (i : ZMod n) : turn p i < π := by
  refine lt_of_le_of_ne (angle_le_pi _ _) fun h => ?_
  obtain ⟨ne, r, hr, e⟩ := angle_eq_pi_iff.mp h
  have n3 := P.three
  have two : (2 : ZMod n) ≠ 0 := fun k => by
    have : ((2:ℕ) : ZMod n) = (0:ℕ) := by exact_mod_cast k
    have := Knot.cast_inj (by omega) (by omega) this; omega
  have one : (1 : ZMod n) ≠ 0 := fun k => two (by linear_combination 2*k)
  let s := min 1 (-r)
  have s0 : 0 < s := lt_min one_pos (by linarith)
  let z := p i + s • (p (i-1) - p i)
  have z1 : z ∈ side p (i-1) := by
    rw [side, sub_add_cancel, segment_symm, segment_eq_image']
    exact ⟨s, ⟨s0.le, min_le_left _ _⟩, rfl⟩
  have z2 : z ∈ side p i := by
    rw [side, segment_eq_image']
    refine ⟨s/(-r), ⟨div_nonneg s0.le (by linarith), (div_le_one (by linarith)).mpr (min_le_right _ _)⟩, ?_⟩
    dsimp only [z]
    rw [e, smul_smul, show s/(-r)*r = -s by have := hr.ne; field_simp]
    module
  rcases P.meet (i-1) i (fun k => one (sub_eq_self.mp k)) z z1 z2 with ⟨-, k⟩ | ⟨k, -⟩
  · rw [sub_add_cancel] at k
    have : s • (p (i-1) - p i) = 0 := add_eq_left.mp k
    rcases smul_eq_zero.mp this with k | k
    · exact s0.ne' k
    · exact ne (by rw [← neg_sub, k, neg_zero])
  · exact two (by linear_combination -k)

/-- With at most four corners the sum is less than `4π`. -/
lemma part_c {p : ZMod n → E3} (P : Simple p) (h4 : n ≤ 4) : K p < 4*π ∧ Unknotted (poly p) := by
  have : K p < 4*π := by
    have a : K p < ∑ _ : ZMod n, π :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => turn_lt P i
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at a
    have : (n:ℝ) ≤ 4 := by exact_mod_cast h4
    nlinarith [pi_pos]
  exact ⟨this, (Knot.knot P).1 this⟩

/-- x.geo.roads.four-sides.solution. Parts (a), (b) and (c). -/
theorem four_sides :
    ((∀ i, four (i+1) ≠ four i) ∧ K four = 13*π/6) ∧
    (∀ (n : ℕ) [NeZero n] (p : ZMod n → E3), (∀ i, p (i+1) ≠ p i) → K p ≤ 2*π*(n/2 : ℕ)) ∧
    ∀ (n : ℕ) [NeZero n] (p : ZMod n → E3), Simple p → n ≤ 4 → Unknotted (poly p) := by
  refine ⟨⟨?_, part_a⟩, fun n _ p ne => part_b p ne, fun n _ p P h => (part_c P h).2⟩
  have nz : ∀ a b c : ℝ, a*a+b*b+c*c ≠ 0 → (!₂[a,b,c] : E3) ≠ 0 := fun a b c h k => h (by
    rw [← ip, k, inner_zero_left])
  intro i
  rw [← sub_ne_zero]
  fin_cases i
  · exact side0 ▸ nz _ _ _ (by norm_num)
  · exact side1 ▸ nz _ _ _ (by norm_num)
  · exact side2 ▸ nz _ _ _ (by norm_num)
  · exact side3 ▸ nz _ _ _ (by norm_num)

end
end Arche.Lessons.Next.N10Roads.FourSides
