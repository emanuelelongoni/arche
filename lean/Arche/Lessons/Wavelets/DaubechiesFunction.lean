import Arche.Lessons.Contractions.Banach

/-! A continuous solution of a scaling equation: `ana.wavelets.daubechies-function`. -/

noncomputable section
open Set Topology
namespace Arche.Lessons.Wavelets.DaubechiesFunction

def c0 : ℝ := (1 + √3)/4
def c1 : ℝ := (3 + √3)/4
def c2 : ℝ := (3 - √3)/4
def c3 : ℝ := (1 - √3)/4

/-- The unit interval. -/
abbrev I := Icc (0:ℝ) 1

def half (y : I) : I := ⟨y/2, by constructor <;> linarith [y.2.1, y.2.2]⟩
def upper (y : I) : I := ⟨(1+y)/2, by constructor <;> linarith [y.2.1, y.2.2]⟩

/-- The two equations for `u`. -/
def Solves (u : C(I, ℝ)) : Prop :=
  ∀ y : I, u (half y) = c0 * u y ∧ u (upper y) = c3 * u y + c0 * (y + 2*c0)

/-- `φ` is given by `u` on the three intervals `[0,1]`, `[1,2]`, `[2,3]` and is `0` outside `[0,3]`. -/
def Glued (u : C(I, ℝ)) (φ : ℝ → ℝ) : Prop :=
  (∀ y : I, φ y = u y ∧ φ (1 + y) = 2*c0 + y - 2 * u y ∧ φ (2 + y) = 2*c3 - y + u y) ∧
  ∀ x, x ∉ Icc (0:ℝ) 3 → φ x = 0

lemma root_bounds : 1 < √3 ∧ √3 < 2 := by
  constructor
  · rw [Real.lt_sqrt] <;> norm_num
  · rw [Real.sqrt_lt'] <;> norm_num

lemma c0_pos : 0 < c0 := by unfold c0; linarith [root_bounds.1]
lemma c0_lt : c0 < 1 := by unfold c0; linarith [root_bounds.2]
lemma abs_c3 : |c3| ≤ c0 := by
  unfold c3 c0; rw [abs_le]; constructor <;> linarith [root_bounds.1]

section Contraction

/-- The set `X` of the first step. -/
def X : Set C(I, ℝ) := {v | v 0 = 0 ∧ v 1 = 2*c0}

lemma closedX : IsClosed X := by
  have h (t : I) : Continuous fun v : C(I, ℝ) => v t := by fun_prop
  exact (isClosed_eq (h 0) continuous_const).inter (isClosed_eq (h 1) continuous_const)

instance : Nonempty X :=
  ⟨⟨⟨fun t => 2*c0*t, by fun_prop⟩, by simp [X]⟩⟩

instance : CompleteSpace X := closedX.completeSpace_coe

/-- The clamped parameter. -/
def p (t : ℝ) : I := projIcc 0 1 zero_le_one t

lemma p_cont : Continuous p := continuous_projIcc (h := zero_le_one)

lemma p_of {t : ℝ} (h : t ∈ I) : p t = ⟨t, h⟩ := projIcc_of_mem _ h

lemma p_low {t : ℝ} (h : t ≤ 0) : p t = 0 := projIcc_of_le_left _ h
lemma p_high {t : ℝ} (h : 1 ≤ t) : p t = 1 := projIcc_of_right_le _ h

/-- The function `Fv`: at `1/2` both rules give `2c₀²`. -/
def F (v : X) : X := by
  refine ⟨⟨fun x => if (x:ℝ) ≤ 1/2 then c0 * v.1 (p (2*x))
    else c3 * v.1 (p (2*x-1)) + c0 * ((2*x-1) + 2*c0), ?_⟩, ?_, ?_⟩
  · have hp := p_cont
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [hx, p_high (by norm_num), p_low (by norm_num), v.2.1, v.2.2]; ring
  · simp [p_low, v.2.1]
  · simp only [ContinuousMap.coe_mk, Icc.coe_one]
    rw [ite_eq_right (by norm_num), p_high (by norm_num), v.2.2]
    unfold c3 c0; ring

lemma F_half (v : X) (y : I) : (F v).1 (half y) = c0 * v.1 y := by
  have h : ((half y : I) : ℝ) = y/2 := rfl
  change (if ((half y : I):ℝ) ≤ 1/2 then _ else _) = _
  rw [ite_eq_left (by rw [h]; linarith [y.2.2]), h, mul_div_cancel₀ _ two_ne_zero, p_of y.2]

lemma F_upper (v : X) (y : I) :
    (F v).1 (upper y) = c3 * v.1 y + c0 * (y + 2*c0) := by
  have h : ((upper y : I) : ℝ) = (1+y)/2 := rfl
  change (if ((upper y : I):ℝ) ≤ 1/2 then _ else _) = _
  have e : 2*((1+(y:ℝ))/2) - 1 = y := by ring
  split_ifs with q
  · have y0 : y = 0 := Subtype.ext (le_antisymm (by rw [h] at q; simpa using (by linarith : (y:ℝ) ≤ 0)) y.2.1)
    subst y0
    rw [h, p_high (by norm_num), v.2.1, v.2.2]; simp
  · rw [h, e, p_of y.2]

/-- Each point is of the form `y/2` or `(1+y)/2`. -/
lemma split (x : I) : (∃ y, x = half y) ∨ ∃ y, x = upper y := by
  rcases le_total (x:ℝ) (1/2) with h | h
  · exact .inl ⟨⟨2*x, by constructor <;> linarith [x.2.1]⟩, Subtype.ext (by simp [half])⟩
  · exact .inr ⟨⟨2*x-1, by constructor <;> linarith [x.2.2]⟩, Subtype.ext (by simp [upper])⟩

lemma contraction (v w : X) : dist (F v) (F w) ≤ c0 * dist v w := by
  have d (y : I) : |v.1 y - w.1 y| ≤ dist v w := by
    rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist y
  rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg c0_pos.le dist_nonneg)]
  intro x
  rw [Real.dist_eq]
  rcases split x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [F_half, F_half, ← mul_sub, abs_mul, abs_of_pos c0_pos]
    exact mul_le_mul_of_nonneg_left (d y) c0_pos.le
  · rw [F_upper, F_upper, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_mul abs_c3 (d y) (abs_nonneg _) c0_pos.le

/-- Each continuous solution lies in `X`. -/
lemma ends {u : C(I, ℝ)} (h : Solves u) : u ∈ X := by
  have a := (h 0).1
  have b := (h 1).2
  have e0 : half 0 = 0 := Subtype.ext (by simp [half])
  have e1 : upper 1 = 1 := Subtype.ext (by norm_num [upper])
  rw [e0] at a; rw [e1] at b
  simp only [Icc.coe_one] at b
  refine ⟨?_, ?_⟩
  · have : (1-c0) * u 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith [c0_lt])
  · have h1 : (1/2+c0) * (u 1 - 2*c0) = 0 := by
      have : 1/2 + c0 = 1 - c3 := by unfold c0 c3; ring
      have k : (1-c3)*(2*c0) = c0*(1+2*c0) := by unfold c0 c3; ring
      rw [this]; linarith
    linarith [(mul_eq_zero.mp h1).resolve_left (by linarith [c0_pos])]

/-- Step 1: there is exactly one continuous solution. -/
theorem unique_solution : ∃! u : C(I, ℝ), Solves u := by
  obtain ⟨u, fix, uni, _⟩ := Contractions.Banach.orbit F c0 c0_pos.le c0_lt contraction
  refine ⟨u.1, fun y => ⟨?_, ?_⟩, fun w hw => ?_⟩
  · conv_lhs => rw [← fix]
    exact F_half u y
  · conv_lhs => rw [← fix]
    exact F_upper u y
  · have m := ends hw
    refine congrArg Subtype.val (uni ⟨w, m⟩ (Subtype.ext (ContinuousMap.ext fun x => ?_)))
    rcases split x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [F_half]; exact (hw y).1.symm
    · rw [F_upper]; exact (hw y).2.symm

end Contraction

/-- Step 2, the function on the line: the three formulas fit together at `1` and `2`,
and with the value `0` at `0` and `3`. -/
def glue (u : C(I, ℝ)) (x : ℝ) : ℝ :=
  u (p x) + (p (x-1) - 2 * u (p (x-1))) + (- (p (x-2) : ℝ) + u (p (x-2)))

lemma glue_cont (u : C(I, ℝ)) : Continuous (glue u) := by
  have := p_cont
  unfold glue; fun_prop

lemma glue_glued {u : C(I, ℝ)} (h : Solves u) : Glued u (glue u) := by
  obtain ⟨u0, u1⟩ := ends h
  refine ⟨fun y => ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · unfold glue
    rw [p_of y.2, p_low (t := y-1) (by linarith [y.2.2]), p_low (t := y-2) (by linarith [y.2.2]), u0]
    simp
  · unfold glue
    rw [p_high (t := 1+y) (by linarith [y.2.1]), p_low (t := 1+y-2) (by linarith [y.2.2]),
      add_sub_cancel_left, p_of y.2, u0, u1]
    simp; ring
  · unfold glue
    rw [p_high (t := 2+y) (by linarith [y.2.1]), p_high (t := 2+y-1) (by linarith [y.2.1]),
      add_sub_cancel_left, p_of y.2, u1]
    simp only [Icc.coe_one, c0, c3]; ring
  · rcases not_and_or.mp hx with q | q <;> rw [not_le] at q <;> unfold glue
    · rw [p_low (t := x) (by linarith), p_low (t := x-1) (by linarith),
        p_low (t := x-2) (by linarith), u0]; simp
    · rw [p_high (t := x) (by linarith), p_high (t := x-1) (by linarith),
        p_high (t := x-2) (by linarith), u1]
      simp only [Icc.coe_one]; ring

lemma glued_unique {u : C(I, ℝ)} {φ χ : ℝ → ℝ} (a : Glued u φ) (b : Glued u χ) : φ = χ := by
  funext x
  by_cases h : x ∈ Icc (0:ℝ) 3
  · rcases le_total x 1 with q | q
    · exact (a.1 ⟨x, h.1, q⟩).1.trans (b.1 ⟨x, h.1, q⟩).1.symm
    rcases le_total x 2 with r | r
    · have := (a.1 ⟨x-1, by linarith, by linarith⟩).2.1.trans
        (b.1 ⟨x-1, by linarith, by linarith⟩).2.1.symm
      simpa using this
    · have := (a.1 ⟨x-2, by linarith, by linarith [h.2]⟩).2.2.trans
        (b.1 ⟨x-2, by linarith, by linarith [h.2]⟩).2.2.symm
      simpa using this
  · rw [a.2 x h, b.2 x h]

section Sums
variable {u : C(I, ℝ)} {φ : ℝ → ℝ}

/-- `φ` vanishes also at the ends of `[0,3]`. -/
lemma outside (h : Solves u) (g : Glued u φ) {x : ℝ} (hx : x ≤ 0 ∨ 3 ≤ x) : φ x = 0 := by
  obtain ⟨u0, u1⟩ := ends h
  rcases hx with hx | hx
  · rcases hx.eq_or_lt with rfl | q
    · simpa [u0] using (g.1 0).1
    · exact g.2 x fun m => absurd m.1 (not_le.mpr q)
  · rcases hx.eq_or_lt with rfl | q
    · have := (g.1 1).2.2
      rw [u1, Icc.coe_one] at this
      rw [show (3:ℝ) = 2+1 by norm_num, this]; unfold c0 c3; ring
    · exact g.2 x fun m => absurd m.2 (not_le.mpr q)

/-- For `x = m + y` only the translates by `m`, `m-1` and `m-2` count. -/
lemma three (h : Solves u) (g : Glued u φ) (a : ℤ → ℝ) (x : ℝ) :
    HasSum (fun k : ℤ => a k * φ (x-k)) (a ⌊x⌋ * u (p (Int.fract x))
      + a (⌊x⌋-1) * (2*c0 + Int.fract x - 2 * u (p (Int.fract x)))
      + a (⌊x⌋-2) * (2*c3 - Int.fract x + u (p (Int.fract x)))) := by
  set m := ⌊x⌋
  set y := Int.fract x
  have hy : y ∈ I := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hx : x = m + y := (Int.floor_add_fract x).symm
  have s := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (f := fun k : ℤ => a k * φ (x-k)) (s := {m, m-1, m-2}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [outside h g, mul_zero]
    rcases lt_or_gt_of_ne hk.1 with q | q
    · right
      have : k ≤ m - 3 := by omega
      have : (k:ℝ) ≤ m - 3 := by exact_mod_cast this
      linarith [hy.1]
    · left
      have : m + 1 ≤ k := q
      have : (m:ℝ) + 1 ≤ k := by exact_mod_cast this
      linarith [hy.2])
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton] at s
  convert s using 1
  have g1 := g.1 ⟨y, hy⟩
  simp only at g1
  rw [p_of hy, show x - (m:ℤ) = y by rw [hx]; ring,
    show x - ((m-1 : ℤ):ℝ) = 1+y by push_cast; linarith,
    show x - ((m-2 : ℤ):ℝ) = 2+y by push_cast; linarith, g1.1, g1.2.1, g1.2.2]
  ring

lemma sum_one (h : Solves u) (g : Glued u φ) (x : ℝ) : HasSum (fun k : ℤ => φ (x-k)) 1 := by
  have t := three h g (fun _ => 1) x
  simp only [one_mul] at t
  convert t using 1
  unfold c0 c3; ring

lemma sum_linear (h : Solves u) (g : Glued u φ) (x : ℝ) :
    HasSum (fun k : ℤ => k * φ (x-k)) (x - (3-√3)/2) := by
  have t := three h g (fun k => k) x
  convert t using 1
  have e := Int.floor_add_fract x
  push_cast
  unfold c0 c3
  linear_combination -e

/-- Step 3: the scaling equation, on the six intervals `[l/2, (l+1)/2]`. -/
lemma scaling (h : Solves u) (g : Glued u φ) (x : ℝ) :
    φ x = c0 * φ (2*x) + c1 * φ (2*x-1) + c2 * φ (2*x-2) + c3 * φ (2*x-3) := by
  have low {t : ℝ} (ht : t ≤ 0) : φ t = 0 := outside h g (.inl ht)
  have high {t : ℝ} (ht : 3 ≤ t) : φ t = 0 := outside h g (.inr ht)
  by_cases hx : x ∈ Icc (0:ℝ) 3
  swap
  · rcases not_and_or.mp hx with q | q <;> rw [not_le] at q
    · rw [low q.le, low (t := 2*x) (by linarith), low (t := 2*x-1) (by linarith),
        low (t := 2*x-2) (by linarith), low (t := 2*x-3) (by linarith)]; ring
    · rw [high q.le, high (t := 2*x) (by linarith), high (t := 2*x-1) (by linarith),
        high (t := 2*x-2) (by linarith), high (t := 2*x-3) (by linarith)]; ring
  -- the values of the left side
  have L (y : I) : φ (y/2) = c0 * u y ∧ φ ((1+y)/2) = c3 * u y + c0 * (y+2*c0) ∧
      φ ((2+y)/2) = 2*c0 + y/2 - 2*(c0 * u y) ∧
      φ ((3+y)/2) = 2*c0 + (1+y)/2 - 2*(c3 * u y + c0 * (y+2*c0)) ∧
      φ ((4+y)/2) = 2*c3 - y/2 + c0 * u y ∧
      φ ((5+y)/2) = 2*c3 - (1+y)/2 + (c3 * u y + c0 * (y+2*c0)) := by
    have a := g.1 (half y)
    have b := g.1 (upper y)
    rw [(h y).1] at a
    rw [(h y).2] at b
    simp only [half, upper] at a b
    refine ⟨a.1, b.1, ?_, ?_, ?_, ?_⟩
    · rw [← a.2.1]; congr 1; ring
    · rw [← b.2.1]; congr 1; ring
    · rw [← a.2.2]; congr 1; ring
    · rw [← b.2.2]; congr 1; ring
  obtain ⟨l, y, hl, hxy⟩ : ∃ (l : ℕ) (y : I), l < 6 ∧ 2*x = l + y := by
    rcases hx.2.eq_or_lt with rfl | q
    · exact ⟨5, 1, by norm_num, by norm_num⟩
    · refine ⟨⌊2*x⌋₊, ⟨2*x - ⌊2*x⌋₊, ?_, ?_⟩, ?_, by simp⟩
      · linarith [Nat.floor_le (by linarith [hx.1] : 0 ≤ 2*x)]
      · linarith [Nat.lt_floor_add_one (2*x)]
      · rw [Nat.floor_lt (by linarith [hx.1])]; push_cast; linarith
  have e : x = (l+y)/2 := by linarith
  obtain ⟨g0, g1, g2⟩ := g.1 y
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := L y
  have y0 := y.2.1
  have y1 := y.2.2
  rw [hxy, e]
  interval_cases l <;> push_cast
  · rw [zero_add, l0, g0, low (t := (y:ℝ)-1) (by linarith), low (t := (y:ℝ)-2) (by linarith),
      low (t := (y:ℝ)-3) (by linarith)]; ring
  · rw [l1, g1, show (1+(y:ℝ)-1) = y by ring, g0, low (t := 1+(y:ℝ)-2) (by linarith),
      low (t := 1+(y:ℝ)-3) (by linarith)]
    unfold c0 c1 c3; ring
  · rw [l2, g2, show (2+(y:ℝ)-1) = 1+y by ring, g1, show (2+(y:ℝ)-2) = y by ring, g0,
      low (t := 2+(y:ℝ)-3) (by linarith)]
    unfold c0 c1 c2 c3; ring
  · rw [l3, high (t := 3+(y:ℝ)) (by linarith), show (3+(y:ℝ)-1) = 2+y by ring, g2,
      show (3+(y:ℝ)-2) = 1+y by ring, g1, show (3+(y:ℝ)-3) = y by ring, g0]
    unfold c0 c1 c2 c3; ring
  · rw [l4, high (t := 4+(y:ℝ)) (by linarith), high (t := 4+(y:ℝ)-1) (by linarith),
      show (4+(y:ℝ)-2) = 2+y by ring, g2, show (4+(y:ℝ)-3) = 1+y by ring, g1]
    unfold c0 c2 c3; ring
  · rw [l5, high (t := 5+(y:ℝ)) (by linarith), high (t := 5+(y:ℝ)-1) (by linarith),
      high (t := 5+(y:ℝ)-2) (by linarith), show (5+(y:ℝ)-3) = 2+y by ring, g2]
    unfold c0 c3; ring

end Sums

/-- `ana.wavelets.daubechies-function.proof`, parts (a) and (b). -/
theorem certificate :
    (∃! u : C(I, ℝ), Solves u) ∧
    ∀ u : C(I, ℝ), Solves u → u 0 = 0 ∧ u 1 = 2*c0 ∧
      (∃! φ : ℝ → ℝ, Glued u φ) ∧
      ∀ φ : ℝ → ℝ, Glued u φ → Continuous φ ∧
        (∀ x, φ x = c0 * φ (2*x) + c1 * φ (2*x-1) + c2 * φ (2*x-2) + c3 * φ (2*x-3)) ∧
        (∀ x, HasSum (fun k : ℤ => φ (x-k)) 1) ∧
        ∀ x, HasSum (fun k : ℤ => k * φ (x-k)) (x - (3-√3)/2) :=
  ⟨unique_solution, fun _ h => ⟨(ends h).1, (ends h).2,
    ⟨_, glue_glued h, fun _ g => glued_unique g (glue_glued h)⟩, fun _ g =>
    ⟨glued_unique g (glue_glued h) ▸ glue_cont _, scaling h g, sum_one h g, sum_linear h g⟩⟩⟩

end Arche.Lessons.Wavelets.DaubechiesFunction
