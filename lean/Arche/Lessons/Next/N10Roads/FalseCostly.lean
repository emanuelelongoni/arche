import Arche.Lessons.Next.N10Roads.SharedC
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Certificate for `geo.roads.false-costly.witness`. The five squares have sides of length `2`, and
the middle one is `[-1,1]²`. -/

namespace Arche.Lessons.Next.N10Roads.FalseCostly
open Set Real SharedC
open scoped RealInnerProductSpace
noncomputable section

/-! ### The polygon -/

/-- The twelve corners in the plane. -/
def cx : ZMod 12 → ℤ := (![3, 3, 1, 1, -1, -1, -3, -3, -1, -1, 1, 1] : Fin 12 → ℤ)
def cy : ZMod 12 → ℤ := (![-1, 1, 1, 3, 3, 1, 1, -1, -1, -3, -3, -1] : Fin 12 → ℤ)

/-- The border of the plus sign. -/
def plus (i : ZMod 12) : E3 := !₂[(cx i : ℝ), (cy i : ℝ), 0]

/-- A segment in the plane `z = 0` that is parallel to an axis is a box. -/
lemma seg {a b a' b' : ℝ} (h : a = a' ∨ b = b') (x : E3) :
    x ∈ segment ℝ (!₂[a,b,0] : E3) !₂[a',b',0] ↔
      x 0 ∈ uIcc a a' ∧ x 1 ∈ uIcc b b' ∧ x 2 = 0 := by
  have co : ∀ s t : ℝ, s • (!₂[a,b,0] : E3) + t • !₂[a',b',0] = !₂[s*a+t*a', s*b+t*b', 0] := by
    intro s t; ext i; fin_cases i <;> simp
  rw [← segment_eq_uIcc, ← segment_eq_uIcc]
  constructor
  · rintro ⟨s, t, hs, ht, st, rfl⟩
    rw [co]
    exact ⟨⟨s, t, hs, ht, st, rfl⟩, ⟨s, t, hs, ht, st, rfl⟩, rfl⟩
  · rintro ⟨⟨s, t, hs, ht, st, e0⟩, ⟨s', t', hs', ht', st', e1⟩, e2⟩
    have ex : ∀ s t : ℝ, s*a+t*a' = x 0 → s*b+t*b' = x 1 → s • (!₂[a,b,0] : E3) + t • !₂[a',b',0] = x := by
      intro s t h0 h1
      rw [co, h0, h1]; ext i; fin_cases i <;> simp [e2]
    simp only [smul_eq_mul] at e0 e1
    rcases h with rfl | rfl
    · refine ⟨s', t', hs', ht', st', ex _ _ ?_ e1⟩
      rw [← e0, ← add_mul, ← add_mul, st, st']
    · refine ⟨s, t, hs, ht, st, ex _ _ e0 ?_⟩
      rw [← e1, ← add_mul, ← add_mul, st, st']

/-- The side `i` as a box with corners in the integers. -/
lemma mem_side (i : ZMod 12) (x : E3) : x ∈ side plus i ↔
    (((min (cx i) (cx (i+1)) : ℤ) : ℝ) ≤ x 0 ∧ x 0 ≤ (max (cx i) (cx (i+1)) : ℤ)) ∧
    (((min (cy i) (cy (i+1)) : ℤ) : ℝ) ≤ x 1 ∧ x 1 ≤ (max (cy i) (cy (i+1)) : ℤ)) ∧ x 2 = 0 := by
  have h : ∀ i : ZMod 12, cx i = cx (i+1) ∨ cy i = cy (i+1) := by decide
  rw [side, plus, plus, seg (by exact_mod_cast h i)]
  simp only [uIcc, mem_Icc, Int.cast_min, Int.cast_max]

/-- Two different sides meet only in a common corner of neighbours. -/
lemma simple : Simple plus where
  three := by norm_num
  ne i h := by
    have k : ∀ i : ZMod 12, ¬ (cx (i+1) = cx i ∧ cy (i+1) = cy i) := by decide
    refine k i ⟨?_, ?_⟩
    · have := congrArg (fun x : E3 => x 0) h; simpa [plus] using this
    · have := congrArg (fun x : E3 => x 1) h; simpa [plus] using this
  meet i j ij x hi hj := by
    -- the boxes are apart, or they have only the common corner in common
    have k : ∀ i j : ZMod 12, i ≠ j →
        (min (max (cx i) (cx (i+1))) (max (cx j) (cx (j+1))) <
          max (min (cx i) (cx (i+1))) (min (cx j) (cx (j+1)))) ∨
        (min (max (cy i) (cy (i+1))) (max (cy j) (cy (j+1))) <
          max (min (cy i) (cy (i+1))) (min (cy j) (cy (j+1)))) ∨
        ∃ c : ZMod 12, ((j = i+1 ∧ c = i+1) ∨ (i = j+1 ∧ c = j+1)) ∧
          (min (max (cx i) (cx (i+1))) (max (cx j) (cx (j+1))) = cx c ∧
          max (min (cx i) (cx (i+1))) (min (cx j) (cx (j+1))) = cx c) ∧
          (min (max (cy i) (cy (i+1))) (max (cy j) (cy (j+1))) = cy c ∧
          max (min (cy i) (cy (i+1))) (min (cy j) (cy (j+1))) = cy c) := by decide
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := (mem_side i x).mp hi
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := (mem_side j x).mp hj
    have c1 := (Int.cast_max (R := ℝ) ..).trans_le (max_le a1 b1)
    have c2 := (le_min a2 b2).trans_eq (Int.cast_min (R := ℝ) ..).symm
    have c3 := (Int.cast_max (R := ℝ) ..).trans_le (max_le a3 b3)
    have c4 := (le_min a4 b4).trans_eq (Int.cast_min (R := ℝ) ..).symm
    rcases k i j ij with h | h | ⟨c, hc, ⟨e1, e2⟩, ⟨e3, e4⟩⟩
    · exact absurd (Int.cast_le.mp (c1.trans c2)) (not_le.mpr h)
    · exact absurd (Int.cast_le.mp (c3.trans c4)) (not_le.mpr h)
    · rw [e2] at c1; rw [e1] at c2; rw [e4] at c3; rw [e3] at c4
      have : x = plus c := by
        ext i; fin_cases i
        · simpa [plus] using le_antisymm c2 c1
        · simpa [plus] using le_antisymm c4 c3
        · simpa [plus] using a5
      rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact Or.inl ⟨h, this⟩
      · exact Or.inr ⟨h, this⟩

/-- Each outer angle is a right angle. -/
lemma right (i : ZMod 12) : turn plus i = π/2 := by
  have h : ∀ i : ZMod 12, (cx i - cx (i-1))*(cx (i+1) - cx i) + (cy i - cy (i-1))*(cy (i+1) - cy i) = 0 := by
    decide
  rw [turn, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have : ⟪plus i - plus (i-1), plus (i+1) - plus i⟫ = (((cx i - cx (i-1))*(cx (i+1) - cx i) +
      (cy i - cy (i-1))*(cy (i+1) - cy i) : ℤ) : ℝ) := by
    simp [plus, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [this, h]; simp

/-! ### The rays -/

/-- `x` lies in the plus sign `|x|≤3,|y|≤1` or `|x|≤1,|y|≤3` if `gP x ≤ 1`. The distance `r(u)` of the
text is `1/gP u`. -/
def gP (x : E3) : ℝ := min (max (|x 0|/3) |x 1|) (max |x 0| (|x 1|/3))
/-- The same for the middle square: `q(u)` is `1/gQ u`. -/
def gQ (x : E3) : ℝ := max |x 0| |x 1|

lemma gP_one (x : E3) : gP x = 1 ↔ (|x 0| = 3 ∧ |x 1| ≤ 1) ∨ (|x 1| = 3 ∧ |x 0| ≤ 1) ∨
    (|x 1| = 1 ∧ 1 ≤ |x 0| ∧ |x 0| ≤ 3) ∨ (|x 0| = 1 ∧ 1 ≤ |x 1| ∧ |x 1| ≤ 3) := by
  unfold gP
  generalize |x 0| = a
  generalize |x 1| = b
  grind

/-- The set `gP ≤ 1` is the union of the five squares. -/
lemma five (x : E3) : gP x ≤ 1 ↔ ∃ c ∈ ({(0,0), (2,0), (-2,0), (0,2), (0,-2)} : Set (ℝ × ℝ)),
    |x 0 - c.1| ≤ 1 ∧ |x 1 - c.2| ≤ 1 := by
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, gP, abs_le]
  generalize x 0 = a
  generalize x 1 = b
  grind

/-- The box of the side `i` is `[a,a'] × [b,b']`. -/
def box (i : ZMod 12) (a a' b b' : ℤ) : Prop :=
  (min (cx i) (cx (i+1)) = a ∧ max (cx i) (cx (i+1)) = a') ∧
    min (cy i) (cy (i+1)) = b ∧ max (cy i) (cy (i+1)) = b'

instance (i : ZMod 12) (a a' b b' : ℤ) : Decidable (box i a a' b b') := by unfold box; infer_instance

/-- The polygon is the set where `gP = 1` in the plane `z = 0`. -/
lemma poly_eq : poly plus = {x | x 2 = 0 ∧ gP x = 1} := by
  ext x
  rw [poly, mem_iUnion]
  simp only [mem_side, mem_ofPred_eq, gP_one]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    refine ⟨h5, ?_⟩
    have k : ∀ i : ZMod 12, box i 3 3 (-1) 1 ∨
        box i 1 3 1 1 ∨
        box i 1 1 1 3 ∨
        box i (-1) 1 3 3 ∨
        box i (-1) (-1) 1 3 ∨
        box i (-3) (-1) 1 1 ∨
        box i (-3) (-3) (-1) 1 ∨
        box i (-3) (-1) (-1) (-1) ∨
        box i (-1) (-1) (-3) (-1) ∨
        box i (-1) 1 (-3) (-3) ∨
        box i 1 1 (-3) (-1) ∨
        box i 1 3 (-1) (-1) := by decide
    rcases k i with h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h <;>
      rw [e1] at h1 <;> rw [e2] at h2 <;> rw [e3] at h3 <;> rw [e4] at h4 <;>
      push_cast at h1 h2 h3 h4 <;> grind
  · rintro ⟨h5, h⟩
    have mk : ∀ i : ZMod 12, ∀ a a' b b' : ℤ, a = min (cx i) (cx (i+1)) → a' = max (cx i) (cx (i+1)) →
        b = min (cy i) (cy (i+1)) → b' = max (cy i) (cy (i+1)) →
        (a:ℝ) ≤ x 0 → x 0 ≤ a' → (b:ℝ) ≤ x 1 → x 1 ≤ b' →
        ∃ i, (((min (cx i) (cx (i+1)) : ℤ) : ℝ) ≤ x 0 ∧ x 0 ≤ (max (cx i) (cx (i+1)) : ℤ)) ∧
          (((min (cy i) (cy (i+1)) : ℤ) : ℝ) ≤ x 1 ∧ x 1 ≤ (max (cy i) (cy (i+1)) : ℤ)) ∧ x 2 = 0 := by
      rintro i a a' b b' rfl rfl rfl rfl p q r s; exact ⟨i, ⟨p, q⟩, ⟨r, s⟩, h5⟩
    rcases h with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k, k'⟩ | ⟨h, k, k'⟩
    · have k := abs_le.mp k
      rcases (abs_eq (by norm_num)).mp h with h | h
      · refine mk 0 3 3 (-1) 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 6 (-3) (-3) (-1) 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
    · have k := abs_le.mp k
      rcases (abs_eq (by norm_num)).mp h with h | h
      · refine mk 3 (-1) 1 3 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 9 (-1) 1 (-3) (-3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
    · have k' := abs_le.mp k'
      rcases (abs_eq (by norm_num)).mp h with h | h <;> rcases le_abs.mp k with k | k
      · refine mk 1 1 3 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 5 (-3) (-1) 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 11 1 3 (-1) (-1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 7 (-3) (-1) (-1) (-1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
    · have k' := abs_le.mp k'
      rcases (abs_eq (by norm_num)).mp h with h | h <;> rcases le_abs.mp k with k | k
      · refine mk 2 1 1 1 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 10 1 1 (-3) (-1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 4 (-1) (-1) 1 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)
      · refine mk 8 (-1) (-1) (-3) (-1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | decide | (push_cast; linarith)

/-- The border of the middle square. -/
lemma square : SquareBorder {x | x 2 = 0 ∧ gQ x = 1} := by
  have ip : ∀ a b c a' b' c' : ℝ, ⟪(!₂[a,b,c] : E3), !₂[a',b',c']⟫ = a*a' + b*b' + c*c' := by
    intro a b c a' b' c'; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  refine ⟨!₂[-1,-1,0], !₂[2,0,0], !₂[0,2,0], ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun x : E3 => x 0) h; simp at this
  · rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ip, ip]; norm_num
  · rw [ip]; norm_num
  · have e1 : (!₂[-1,-1,0] + !₂[2,0,0] : E3) = !₂[1,-1,0] := by ext i; fin_cases i <;> norm_num
    have e2 : (!₂[1,-1,0] + !₂[0,2,0] : E3) = !₂[1,1,0] := by ext i; fin_cases i <;> norm_num
    have e3 : (!₂[-1,-1,0] + !₂[0,2,0] : E3) = !₂[-1,1,0] := by ext i; fin_cases i <;> norm_num
    rw [e1, e2, e3]
    ext x
    simp only [mem_union, mem_ofPred_eq]
    rw [seg (Or.inr rfl), seg (Or.inl rfl), seg (Or.inr rfl), seg (Or.inl rfl)]
    simp only [mem_uIcc, gQ]
    grind

lemma gP_nonneg (x : E3) : 0 ≤ gP x := by unfold gP; positivity
lemma gP_smul {k : ℝ} (hk : 0 < k) (x y : E3) (h0 : y 0 = k * x 0) (h1 : y 1 = k * x 1) :
    gP y = k * gP x := by
  unfold gP
  rw [h0, h1, abs_mul, abs_mul, abs_of_pos hk, mul_min_of_nonneg _ _ hk.le, mul_max_of_nonneg _ _ hk.le,
    mul_max_of_nonneg _ _ hk.le]
  simp only [mul_div_assoc]
lemma gQ_smul {k : ℝ} (hk : 0 < k) (x y : E3) (h0 : y 0 = k * x 0) (h1 : y 1 = k * x 1) :
    gQ y = k * gQ x := by
  unfold gQ
  rw [h0, h1, abs_mul, abs_mul, abs_of_pos hk, mul_max_of_nonneg _ _ hk.le]

/-- `x` is off the axis. -/
def Off (x : E3) : Prop := x 0 ≠ 0 ∨ x 1 ≠ 0

lemma gQ_pos {x : E3} (h : Off x) : 0 < gQ x := by
  rcases h with h | h
  · exact lt_max_of_lt_left (abs_pos.mpr h)
  · exact lt_max_of_lt_right (abs_pos.mpr h)

/-- The middle square lies in the plus sign, and the plus sign in the square three times as large. -/
lemma compare (x : E3) : gQ x / 3 ≤ gP x ∧ gP x ≤ gQ x := by
  have a := abs_nonneg (x 0)
  have b := abs_nonneg (x 1)
  unfold gP gQ
  generalize |x 0| = a at *
  generalize |x 1| = b at *
  constructor
  · rw [← max_div_div_right (by norm_num)]
    refine le_min (max_le_max le_rfl (by linarith)) (max_le_max (by linarith) le_rfl)
  · exact (min_le_left _ _).trans (max_le_max (by linarith) le_rfl)

lemma gP_pos {x : E3} (h : Off x) : 0 < gP x := by have := gQ_pos h; linarith [(compare x).1]

/-- Every ray in the plane that begins in `0` meets the polygon in exactly one point. -/
lemma ray {u : E3} (h2 : u 2 = 0) (hu : u ≠ 0) : ∃! s : ℝ, 0 < s ∧ s • u ∈ poly plus := by
  have off : Off u := by
    by_contra k
    simp only [Off, not_or, not_not] at k
    apply hu; ext i; fin_cases i
    · exact k.1
    · exact k.2
    · exact h2
  have pos := gP_pos off
  have g : ∀ s : ℝ, 0 < s → gP (s • u) = s * gP u := fun s hs => gP_smul hs u _ rfl rfl
  rw [poly_eq]
  refine ⟨1/gP u, ⟨by positivity, by simp [h2], ?_⟩, ?_⟩
  · rw [g _ (by positivity)]; field_simp
  · rintro s ⟨hs, -, k⟩
    rw [g s hs] at k; field_simp; exact k

/-! ### The map -/

/-- The quotient `q(u)/r(u)`, where `u` is the direction of the point `x` from the axis. -/
def ρ (x : E3) : ℝ := gP x / gQ x

/-- The map `H_s(x,z) = ((q(u)/r(u))^s x, z)`; on the axis it is the identity. -/
def F (s : ℝ) (x : E3) : E3 := !₂[ρ x ^ s * x 0, ρ x ^ s * x 1, x 2]

lemma ρ_range {x : E3} (h : Off x) : 1/3 ≤ ρ x ∧ ρ x ≤ 1 := by
  have := gQ_pos h
  obtain ⟨a, b⟩ := compare x
  exact ⟨by rw [ρ, le_div_iff₀ this]; linarith, (div_le_one this).mpr b⟩

lemma ρ_pos {x : E3} (h : Off x) : 0 < ρ x := by linarith [(ρ_range h).1]

lemma F_off {s : ℝ} {x : E3} (h : Off x) : Off (F s x) := by
  have := rpow_pos_of_pos (ρ_pos h) s
  exact h.imp (fun h => mul_ne_zero this.ne' h) (fun h => mul_ne_zero this.ne' h)

lemma F_axis {s : ℝ} {x : E3} (h : ¬ Off x) : F s x = x := by
  simp only [Off, not_or, not_not] at h
  ext i; fin_cases i <;> simp [F, h]

/-- The quotient is the same along a ray, so `H_{-s}` is the inverse of `H_s`. -/
lemma F_inv (s : ℝ) (x : E3) : F (-s) (F s x) = x := by
  by_cases h : Off x
  · have k := rpow_pos_of_pos (ρ_pos h) s
    have e : ρ (F s x) = ρ x := by
      rw [ρ, gP_smul k x _ rfl rfl, gQ_smul k x _ rfl rfl, mul_div_mul_left _ _ k.ne']; rfl
    have c : ρ x ^ (-s) * ρ x ^ s = 1 := by rw [← rpow_add (ρ_pos h)]; simp
    ext i; fin_cases i
    · change ρ (F s x) ^ (-s) * (ρ x ^ s * x 0) = x 0
      rw [e, ← mul_assoc, c, one_mul]
    · change ρ (F s x) ^ (-s) * (ρ x ^ s * x 1) = x 1
      rw [e, ← mul_assoc, c, one_mul]
    · rfl
  · rw [F_axis h, F_axis h]

/-- The map is continuous in both variables, also at the axis, where the factor stays bounded. -/
lemma F_cont : Continuous fun y : E3 × Icc (-1:ℝ) 1 => F y.2 y.1 := by
  have cP : Continuous gP := by unfold gP; fun_prop
  have cQ : Continuous gQ := by unfold gQ; fun_prop
  have bd : ∀ (y : E3 × Icc (-1:ℝ) 1) (i : Fin 3), Off y.1 → |ρ y.1 ^ (y.2:ℝ) * y.1 i| ≤ 3 * |y.1 i| := by
    intro y i h
    have p := ρ_pos h
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos p _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc ρ y.1 ^ (y.2:ℝ) ≤ ρ y.1 ^ (-1:ℝ) := rpow_le_rpow_of_exponent_ge p (ρ_range h).2 y.2.2.1
      _ ≤ 3 := by
        rw [rpow_neg_one, inv_le_comm₀ p (by norm_num)]; linarith [(ρ_range h).1]
  have main : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      Continuous fun y : E3 × Icc (-1:ℝ) 1 => ρ y.1 ^ (y.2:ℝ) * y.1 i := by
    intro i hi
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : Off y.1
    · have c : ContinuousAt (fun y : E3 × Icc (-1:ℝ) 1 => ρ y.1) y :=
        (cP.comp continuous_fst).continuousAt.div (cQ.comp continuous_fst).continuousAt (gQ_pos h).ne'
      exact (c.rpow (by fun_prop) (Or.inl (ρ_pos h).ne')).mul (by fun_prop)
    · have z : ∀ y : E3 × Icc (-1:ℝ) 1, ¬ Off y.1 → y.1 i = 0 := by
        intro y h
        simp only [Off, not_or, not_not] at h
        rcases hi with rfl | rfl
        exacts [h.1, h.2]
      have b : ∀ y : E3 × Icc (-1:ℝ) 1, ‖ρ y.1 ^ (y.2:ℝ) * y.1 i‖ ≤ 3 * |y.1 i| := by
        intro y
        by_cases h : Off y.1
        · exact bd y i h
        · rw [z y h]; simp
      have l : Filter.Tendsto (fun y : E3 × Icc (-1:ℝ) 1 => 3 * |y.1 i|) (nhds y) (nhds 0) := by
        have : Continuous fun y : E3 × Icc (-1:ℝ) 1 => 3 * |y.1 i| := by fun_prop
        have := this.tendsto y
        rwa [z y h, abs_zero, mul_zero] at this
      rw [ContinuousAt, z y h, mul_zero]
      exact squeeze_zero_norm b l
  have m0 := main 0 (Or.inl rfl)
  have m1 := main 1 (Or.inr rfl)
  unfold F
  fun_prop

lemma F_cont' {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) : Continuous (F s) := by
  have g : Continuous fun x : E3 => (x, (⟨s, hs⟩ : Icc (-1:ℝ) 1)) := continuous_id.prodMk continuous_const
  have := F_cont.comp g
  simpa only [Function.comp_def] using this

lemma F_time : Continuous fun y : E3 × unitInterval => F y.2 y.1 := by
  have g : Continuous fun y : E3 × unitInterval =>
      (y.1, (⟨y.2, by linarith [y.2.2.1], y.2.2.2⟩ : Icc (-1:ℝ) 1)) := by fun_prop
  have := F_cont.comp g
  simpa only [Function.comp_def] using this

/-- `H_1` carries the polygon to the border of the middle square. -/
lemma F_one : F 1 '' poly plus = {x | x 2 = 0 ∧ gQ x = 1} := by
  rw [poly_eq]
  have on : ∀ x : E3, 0 < gP x ∨ 0 < gQ x → Off x := by
    intro x h; by_contra k
    simp only [Off, not_or, not_not] at k
    rcases h with h | h <;> simp [gP, gQ, k] at h
  ext x
  constructor
  · rintro ⟨y, ⟨h2, h1⟩, rfl⟩
    have o := on y (Or.inl (by rw [h1]; norm_num))
    refine ⟨h2, ?_⟩
    rw [gQ_smul (rpow_pos_of_pos (ρ_pos o) 1) y _ rfl rfl, rpow_one, ρ, h1]
    have := (gQ_pos o).ne'
    field_simp
  · rintro ⟨h2, h1⟩
    have o := on x (Or.inr (by rw [h1]; norm_num))
    refine ⟨F (-1) x, ⟨h2, ?_⟩, by simpa using F_inv (-1) x⟩
    rw [gP_smul (rpow_pos_of_pos (ρ_pos o) (-1)) x _ rfl rfl, rpow_neg_one, ρ, h1]
    have := (gP_pos o).ne'
    field_simp

/-- The polygon is not knotted. -/
lemma unknotted : Unknotted (poly plus) := by
  refine ⟨fun y => F y.2 y.1, F_time, fun t => ?_, fun x => ?_, ?_⟩
  · let φ : E3 ≃ₜ E3 :=
      { toFun := F t
        invFun := F (-t)
        left_inv := F_inv t
        right_inv := fun x => by simpa using F_inv (-t) x
        continuous_toFun := F_cont' ⟨by linarith [t.2.1], t.2.2⟩
        continuous_invFun := F_cont' ⟨by linarith [t.2.2], by linarith [t.2.1]⟩ }
    exact ⟨φ, fun _ => rfl⟩
  · ext i; fin_cases i <;> simp [F]
  · simp only [Set.Icc.coe_one]
    rw [F_one]
    exact square

/-- geo.roads.false-costly.witness. The border of the plus sign, and the refuted claim. -/
theorem false_costly :
    (Simple plus ∧ (∀ i, turn plus i = π/2) ∧ K plus = 6*π ∧
      poly plus = {x | x 2 = 0 ∧ gP x = 1} ∧
      (∀ u : E3, u 2 = 0 → u ≠ 0 → ∃! s : ℝ, 0 < s ∧ s • u ∈ poly plus) ∧ Unknotted (poly plus)) ∧
    ¬ ∀ (n : ℕ) [NeZero n] (p : ZMod n → E3), Simple p → 4*π ≤ K p → ¬ Unknotted (poly p) := by
  have k : K plus = 6*π := by
    rw [K]; simp only [right, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  exact ⟨⟨simple, right, k, poly_eq, fun u => ray, unknotted⟩, fun h =>
    h 12 plus simple (by rw [k]; linarith [pi_pos]) unknotted⟩

end
end Arche.Lessons.Next.N10Roads.FalseCostly
