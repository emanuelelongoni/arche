import Arche.Lessons.ContinuedFractions.EverySequence

/-! Steps 3 and 4 of Hall's theorem: the maps `T` of the first digits, and the table of the lengths
of gaps and pieces. -/

namespace Arche.Lessons.Next.N5GoodFractions.HallTable

noncomputable section

/-- The smallest element `(√2-1)/2`. -/
def y : ℝ := (√2 - 1)/2
/-- The largest element `2(√2-1)`. -/
def s : ℝ := 2*(√2 - 1)

lemma root_box : (14142135623/10000000000:ℝ) ≤ √2 ∧ √2 ≤ 14142135624/10000000000 := by
  constructor
  · apply Real.le_sqrt_of_sq_le; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma y_eq : y * (4 + s) = 1 := by
  have := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold y s; linear_combination this
lemma s_eq : s * (1 + y) = 1 := by
  have := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold y s; linear_combination this
lemma y_pos : 0 < y := by have := root_box; unfold y; linarith
lemma y_lt_s : y < s := by have := root_box; unfold y s; linarith
lemma s_lt : s < 1 := by have := root_box; unfold s; linarith

/-- The rests with the next digit `j` lie between `c j` and `d j`. -/
def c (j : ℕ) : ℝ := 1/(j + s)
def d (j : ℕ) : ℝ := 1/(j + y)

lemma c4 : c 4 = y := by
  have := y_eq
  have := y_pos.trans y_lt_s
  unfold c; push_cast; rw [div_eq_iff (by positivity)]; linarith
lemma d1 : d 1 = s := by
  have := s_eq
  have := y_pos
  unfold d; push_cast; rw [div_eq_iff (by positivity)]; linarith

/-! Step 3: the number with the first digits `0, a_1, …, a_k` and the rest `t`. -/

/-- The number `T(t)` for the list `l` of the digits `a_1, …, a_k`. -/
def img (l : List ℕ) (t : ℝ) : ℝ := l.foldr (fun j x => 1/(j + x)) t

/-- The digits are from `1` to `4`. -/
def Valid (l : List ℕ) : Prop := ∀ j ∈ l, 1 ≤ j ∧ j ≤ 4

lemma img_nil (t : ℝ) : img [] t = t := rfl
lemma img_cons (j : ℕ) (l : List ℕ) (t : ℝ) : img (j :: l) t = 1/(j + img l t) := rfl
lemma img_append (l : List ℕ) (j : ℕ) (t : ℝ) : img (l ++ [j]) t = img l (1/(j + t)) := by
  simp [img]

lemma Valid.append {l : List ℕ} (h : Valid l) {j : ℕ} (h1 : 1 ≤ j) (h4 : j ≤ 4) :
    Valid (l ++ [j]) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact h i hi
  · rw [List.mem_singleton.mp hi]; exact ⟨h1, h4⟩

/-- `T(t) = (p_k + p_{k-1} t)/(q_k + q_{k-1} t)`, with the determinant `±1`, `q_k ≥ q_{k-1}` and
`q_k ≥ k`. -/
theorem moebius {l : List ℕ} (h : Valid l) : ∃ p p' q q' δ : ℝ,
    1 ≤ q ∧ 0 ≤ q' ∧ q' ≤ q ∧ (l.length : ℝ) ≤ q ∧ (l.length : ℝ) + 1 ≤ q + q' ∧
    (δ = 1 ∨ δ = -1) ∧ p' * q - p * q' = δ ∧
    ∀ t : ℝ, 0 ≤ t → img l t = (p + p' * t)/(q + q' * t) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, 1, 1, 0, 1, by norm_num, le_rfl, by norm_num, by simp, by simp, Or.inl rfl,
      by norm_num, fun t _ => by simp [img]⟩
  | append_singleton l j ih =>
    obtain ⟨p, p', q, q', δ, h1, h0, hq, len, len', hδ, det, e⟩ :=
      ih fun i hi => h i (List.mem_append_left _ hi)
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast (h j (by simp)).1
    have g : q ≤ j * q := by nlinarith
    refine ⟨j*p + p', p, j*q + q', q, -δ, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]; push_cast; linarith
    · rw [List.length_append, List.length_singleton]; push_cast; linarith
    · rcases hδ with rfl | rfl <;> simp
    · linear_combination -det
    · intro t ht
      have jt : 0 < j + t := by linarith
      have dn : 0 < q + q' * (1/(j+t)) := by positivity
      have dn' : 0 < j*q + q' + q*t := by nlinarith
      rw [img_append, e _ (by positivity), div_eq_div_iff dn.ne' dn'.ne']
      field_simp
      ring

/-- The difference of two values. -/
lemma difference {l : List ℕ} (h : Valid l) : ∃ q β δ : ℝ,
    1 ≤ q ∧ (l.length : ℝ) ≤ q ∧ 0 ≤ β ∧ β ≤ 1 ∧ (δ = 1 ∨ δ = -1) ∧
    ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' →
      img l t' - img l t = δ * ((t' - t)/(q^2 * (1 + β*t) * (1 + β*t'))) := by
  obtain ⟨p, p', q, q', δ, h1, h0, hq, len, -, hδ, det, e⟩ := moebius h
  have qp : 0 < q := by linarith
  refine ⟨q, q'/q, δ, h1, len, by positivity, (div_le_one qp).mpr hq, hδ, fun t t' ht ht' => ?_⟩
  have a1 : 0 < q + q' * t := by positivity
  have a2 : 0 < q + q' * t' := by positivity
  have b1 : 1 + q'/q*t = (q + q'*t)/q := by field_simp
  have b2 : 1 + q'/q*t' = (q + q'*t')/q := by field_simp
  rw [e t ht, e t' ht', b1, b2]
  field_simp
  linear_combination (t' - t) * det

/-- The length of the image of the interval from `u` to `u'`. -/
def L (l : List ℕ) (u u' : ℝ) : ℝ := |img l u' - img l u|

/-- The formula of the fourth step. -/
theorem length_formula {l : List ℕ} (h : Valid l) : ∃ q β : ℝ,
    1 ≤ q ∧ (l.length : ℝ) ≤ q ∧ 0 ≤ β ∧ β ≤ 1 ∧
    ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → L l t t' = (t' - t)/(q^2 * (1 + β*t) * (1 + β*t')) := by
  obtain ⟨q, β, δ, h1, len, b0, b1, hδ, e⟩ := difference h
  refine ⟨q, β, h1, len, b0, b1, fun t t' ht htt => ?_⟩
  have t0 : 0 ≤ t' := ht.trans htt
  have p : 0 ≤ (t' - t)/(q^2 * (1 + β*t) * (1 + β*t')) :=
    div_nonneg (by linarith) (by positivity)
  rw [L, e t t' ht t0, abs_mul, abs_of_nonneg p]
  rcases hδ with rfl | rfl <;> simp

/-! Step 4. The quotient of two such lengths is monotone in `β`, if the two intervals have no common
inner point. So a bound for `β = 0` and `β = 1` holds for all `β` between them. -/

lemma extremes {κ β u u' t t' : ℝ} (hκ : 0 ≤ κ) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ u')
    (ht : 0 ≤ t) (ht' : t ≤ t') (sep : t' ≤ u ∨ u' ≤ t)
    (at0 : u' - u ≤ κ * (t' - t))
    (at1 : (u' - u) * ((1 + t) * (1 + t')) ≤ κ * (t' - t) * ((1 + u) * (1 + u'))) :
    (u' - u) * ((1 + β*t) * (1 + β*t')) ≤ κ * (t' - t) * ((1 + β*u) * (1 + β*u')) := by
  have k : 0 ≤ κ * (t' - t) := mul_nonneg hκ (by linarith)
  have u0 : 0 ≤ u' := hu.trans hu'
  have t0 : 0 ≤ t' := ht.trans ht'
  rcases sep with h | h
  · have m : (1 + β*t) * (1 + β*t') ≤ (1 + β*u) * (1 + β*u') := by gcongr <;> linarith
    exact mul_le_mul at0 m (by positivity) k
  · -- each factor `(1+βt)/(1+βu)` is at most `(1+t)/(1+u)`
    have f {u t : ℝ} (h : u ≤ t) : (1 + β*t) * (1 + u) ≤ (1 + t) * (1 + β*u) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr h)]
    have m : ((1 + β*t) * (1 + u)) * ((1 + β*t') * (1 + u')) ≤
        ((1 + t) * (1 + β*u)) * ((1 + t') * (1 + β*u')) :=
      mul_le_mul (f (by linarith)) (f (by linarith)) (by positivity) (by positivity)
    have w : 0 < (1 + u) * (1 + u') := by positivity
    refine le_of_mul_le_mul_right ?_ w
    calc (u' - u) * ((1 + β*t) * (1 + β*t')) * ((1 + u) * (1 + u'))
        = (u' - u) * (((1 + β*t) * (1 + u)) * ((1 + β*t') * (1 + u'))) := by ring
      _ ≤ (u' - u) * (((1 + t) * (1 + β*u)) * ((1 + t') * (1 + β*u'))) :=
          mul_le_mul_of_nonneg_left m (by linarith)
      _ = (u' - u) * ((1 + t) * (1 + t')) * ((1 + β*u) * (1 + β*u')) := by ring
      _ ≤ κ * (t' - t) * ((1 + u) * (1 + u')) * ((1 + β*u) * (1 + β*u')) :=
          mul_le_mul_of_nonneg_right at1 (by positivity)
      _ = _ := by ring

theorem compare {l : List ℕ} (h : Valid l) {κ u u' t t' : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (hu' : u ≤ u') (ht : 0 ≤ t) (ht' : t ≤ t') (sep : t' ≤ u ∨ u' ≤ t)
    (at0 : u' - u ≤ κ * (t' - t))
    (at1 : (u' - u) * ((1 + t) * (1 + t')) ≤ κ * (t' - t) * ((1 + u) * (1 + u'))) :
    L l u u' ≤ κ * L l t t' := by
  obtain ⟨q, β, h1, -, b0, b1, e⟩ := length_formula h
  have k := extremes hκ b0 b1 hu hu' ht ht' sep at0 at1
  have u0 : 0 ≤ u' := hu.trans hu'
  have t0 : 0 ≤ t' := ht.trans ht'
  rw [e u u' hu hu', e t t' ht ht', ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = q^2 * ((u' - u) * ((1 + β*t) * (1 + β*t'))) := by ring
    _ ≤ q^2 * (κ * (t' - t) * ((1 + β*u) * (1 + β*u'))) := by gcongr
    _ = _ := by ring

/-- The same, from decimal bounds for the end points. -/
lemma box {l : List ℕ} (h : Valid l) {κ u u' t t' a b a' b' e f e' f' : ℝ}
    (hu : a ≤ u ∧ u ≤ b) (hu' : a' ≤ u' ∧ u' ≤ b') (ht : e ≤ t ∧ t ≤ f) (ht' : e' ≤ t' ∧ t' ≤ f')
    (sep : t' ≤ u ∨ u' ≤ t) (pos : 0 ≤ κ ∧ 0 ≤ a ∧ b ≤ a' ∧ 0 ≤ e ∧ f ≤ e')
    (at0 : b' - a ≤ κ * (e' - f))
    (at1 : (b' - a) * ((1 + f) * (1 + f')) ≤ κ * (e' - f) * ((1 + a) * (1 + a'))) :
    L l u u' ≤ κ * L l t t' := by
  obtain ⟨k0, a0, ba, e0, fe⟩ := pos
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨u3, u4⟩ := hu'
  obtain ⟨t1, t2⟩ := ht
  obtain ⟨t3, t4⟩ := ht'
  have w : κ * (e' - f) ≤ κ * (t' - t) := by gcongr
  have w0 : 0 ≤ κ * (e' - f) := mul_nonneg k0 (by linarith)
  refine compare h k0 (by linarith) (by linarith) (by linarith) (by linarith) sep (by linarith) ?_
  calc (u' - u) * ((1 + t) * (1 + t')) ≤ (b' - a) * ((1 + f) * (1 + f')) := by
        apply mul_le_mul (by linarith) _ (mul_nonneg (by linarith) (by linarith)) (by linarith)
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    _ ≤ κ * (e' - f) * ((1 + a) * (1 + a')) := at1
    _ ≤ κ * (t' - t) * ((1 + u) * (1 + u')) := by
        apply mul_le_mul w _ (mul_nonneg (by linarith) (by linarith)) (w0.trans w)
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

lemma enc {A lo hi : ℝ} (h : 0 < A) (h1 : lo * A ≤ 1) (h2 : 1 ≤ hi * A) :
    lo ≤ 1/A ∧ 1/A ≤ hi := ⟨(le_div_iff₀ h).mpr h1, (div_le_iff₀ h).mpr h2⟩

lemma c1_box : (54691815/100000000:ℝ) ≤ c 1 ∧ c 1 ≤ 54691818/100000000 := by
  have := root_box; unfold c s; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma c2_box : (35355338/100000000:ℝ) ≤ c 2 ∧ c 2 ≤ 35355341/100000000 := by
  have := root_box; unfold c s; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma c3_box : (26120386/100000000:ℝ) ≤ c 3 ∧ c 3 ≤ 26120389/100000000 := by
  have := root_box; unfold c s; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma c4_box : (20710677/100000000:ℝ) ≤ c 4 ∧ c 4 ≤ 20710680/100000000 := by
  have := root_box; unfold c s; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma d1_box : (82842711/100000000:ℝ) ≤ d 1 ∧ d 1 ≤ 82842714/100000000 := by
  have := root_box; unfold d y; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma d2_box : (45308182/100000000:ℝ) ≤ d 2 ∧ d 2 ≤ 45308185/100000000 := by
  have := root_box; unfold d y; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma d3_box : (31180750/100000000:ℝ) ≤ d 3 ∧ d 3 ≤ 31180753/100000000 := by
  have := root_box; unfold d y; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma d4_box : (23769302/100000000:ℝ) ≤ d 4 ∧ d 4 ≤ 23769305/100000000 := by
  have := root_box; unfold d y; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma e1_box : (64644659/100000000:ℝ) ≤ 1/((1:ℕ)+c 1) ∧ 1/((1:ℕ)+c 1) ≤ 64644662/100000000 := by
  have := c1_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma e2_box : (39263137/100000000:ℝ) ≤ 1/((2:ℕ)+c 1) ∧ 1/((2:ℕ)+c 1) ≤ 39263140/100000000 := by
  have := c1_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma e3_box : (28193488/100000000:ℝ) ≤ 1/((3:ℕ)+c 1) ∧ 1/((3:ℕ)+c 1) ≤ 28193491/100000000 := by
  have := c1_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma e4_box : (21992917/100000000:ℝ) ≤ 1/((4:ℕ)+c 1) ∧ 1/((4:ℕ)+c 1) ≤ 21992920/100000000 := by
  have := c1_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma f1_box : (68819247/100000000:ℝ) ≤ 1/((1:ℕ)+d 2) ∧ 1/((1:ℕ)+d 2) ≤ 68819250/100000000 := by
  have := d2_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma f2_box : (40765047/100000000:ℝ) ≤ 1/((2:ℕ)+d 2) ∧ 1/((2:ℕ)+d 2) ≤ 40765050/100000000 := by
  have := d2_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma f3_box : (28959636/100000000:ℝ) ≤ 1/((3:ℕ)+d 2) ∧ 1/((3:ℕ)+d 2) ≤ 28959639/100000000 := by
  have := d2_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)
lemma f4_box : (22456357/100000000:ℝ) ≤ 1/((4:ℕ)+d 2) ∧ 1/((4:ℕ)+d 2) ≤ 22456360/100000000 := by
  have := d2_box; push_cast
  exact enc (by linarith) (by linarith) (by linarith)

/-- The row of the table for the gap between `1` and `2`. -/
theorem row1 {l : List ℕ} (hl : Valid l) :
    L l (d 2) (c 1) ≤ (420/1000) * L l (c 1) (d 1) ∧
    L l (d 2) (c 1) ≤ (382/1000) * L l (c 4) (d 2) ∧
    L l (1/((1:ℕ)+c 1)) (1/((1:ℕ)+d 2)) ≤ (445/1000) * L l (d 2) (c 1) ∧
    L l (d 3) (c 2) ≤ (564/1000) * L l (d 2) (c 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact box hl d2_box c1_box c1_box d1_box (Or.inr le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl d2_box c1_box c4_box d2_box (Or.inl le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl e1_box f1_box d2_box c1_box (Or.inl (c1_box.2.trans (le_trans (by norm_num) e1_box.1)))
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl d3_box c2_box d2_box c1_box (Or.inr (c2_box.2.trans (le_trans (by norm_num) d2_box.1)))
      (by norm_num) (by norm_num) (by norm_num)

/-- The row of the table for the gap between `2` and `3`. -/
theorem row2 {l : List ℕ} (hl : Valid l) :
    L l (d 3) (c 2) ≤ (465/1000) * L l (c 2) (d 2) ∧
    L l (d 3) (c 2) ≤ (399/1000) * L l (c 4) (d 3) ∧
    L l (1/((2:ℕ)+c 1)) (1/((2:ℕ)+d 2)) ≤ (360/1000) * L l (d 3) (c 2) ∧
    L l (d 4) (c 3) ≤ (641/1000) * L l (d 3) (c 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact box hl d3_box c2_box c2_box d2_box (Or.inr le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl d3_box c2_box c4_box d3_box (Or.inl le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl e2_box f2_box d3_box c2_box (Or.inl (c2_box.2.trans (le_trans (by norm_num) e2_box.1)))
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl d4_box c3_box d3_box c2_box (Or.inr (c3_box.2.trans (le_trans (by norm_num) d3_box.1)))
      (by norm_num) (by norm_num) (by norm_num)

/-- The row of the table for the gap between `3` and `4`. -/
theorem row3 {l : List ℕ} (hl : Valid l) :
    L l (d 4) (c 3) ≤ (493/1000) * L l (c 3) (d 3) ∧
    L l (d 4) (c 3) ≤ (769/1000) * L l (c 4) (d 4) ∧
    L l (1/((3:ℕ)+c 1)) (1/((3:ℕ)+d 2)) ≤ (326/1000) * L l (d 4) (c 3) ∧
    L l (1/((4:ℕ)+c 1)) (1/((4:ℕ)+d 2)) ≤ (206/1000) * L l (d 4) (c 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact box hl d4_box c3_box c3_box d3_box (Or.inr le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl d4_box c3_box c4_box d4_box (Or.inl le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl e3_box f3_box d4_box c3_box (Or.inl (c3_box.2.trans (le_trans (by norm_num) e3_box.1)))
      (by norm_num) (by norm_num) (by norm_num)
  · exact box hl e4_box f4_box d4_box c3_box (Or.inr (f4_box.2.trans (le_trans (by norm_num) d4_box.1)))
      (by norm_num) (by norm_num) (by norm_num)

end
end Arche.Lessons.Next.N5GoodFractions.HallTable
