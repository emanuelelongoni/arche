import Arche.Lessons.Next.N10Circles.FourthCircle

/-! x.geo.circles.fractions.solution: the circle over a fraction. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Fractions

open Complex
open CircleInversion.Shared CircleInversion.Touching

/-- The centre of the circle over `p / q`. -/
def centre (p q : ℤ) : ℂ := ⟨p / q, 1 / (2 * (q : ℝ) ^ 2)⟩
/-- Its radius. -/
def radius (q : ℤ) : ℝ := 1 / (2 * (q : ℝ) ^ 2)
/-- The circle over `p / q`: it touches the real line at `p / q` from above. -/
def C (p q : ℤ) : Set Plane := circle (centre p q) (radius q)
/-- Its open disc. -/
def disc (p q : ℤ) : Set ℂ := Metric.ball (centre p q) (radius q)
/-- The line of height `h`, with `∞`; `height 0` is the real line. -/
def height (h : ℝ) : Set Plane := line I h

lemma radius_pos {q : ℤ} (h : q ≠ 0) : 0 < radius q := by
  have : (q : ℝ) ≠ 0 := by exact_mod_cast h
  unfold radius; positivity

/-! ### Step 1 -/

lemma nsq (z w : ℂ) : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im]; ring

/-- The difference of the squares of the distance of the centres and the sum of the radii. -/
lemma difference {p q r s : ℤ} (hq : q ≠ 0) (hs : s ≠ 0) :
    ‖centre p q - centre r s‖ ^ 2 - (radius q + radius s) ^ 2 =
      ((p * s - q * r : ℤ) ^ 2 - 1 : ℝ) / ((q : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
  have a : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have b : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [nsq]; simp only [centre, radius]; push_cast; field_simp; ring

lemma sq_eq_one_iff_or (x : ℤ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  rw [sq]; exact mul_self_eq_one_iff

/-- The distance is the sum of the radii exactly for `p s - q r = 1` or `-1`. -/
lemma distance_iff {p q r s : ℤ} (hq : q ≠ 0) (hs : s ≠ 0) :
    ‖centre p q - centre r s‖ = radius q + radius s ↔ p * s - q * r = 1 ∨ p * s - q * r = -1 := by
  have a : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have b : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have h := difference (p := p) (r := r) hq hs
  rw [← sq_eq_one_iff_or, ← pow_left_inj₀ (norm_nonneg _)
    (add_pos (radius_pos hq) (radius_pos hs)).le two_ne_zero, ← sub_eq_zero, h, div_eq_zero_iff,
    or_iff_left (by positivity), sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- If the determinant is `1` or `-1`, the circles touch. -/
lemma touch_of_unit {p q r s : ℤ} (hq : q ≠ 0) (hs : s ≠ 0)
    (h : p * s - q * r = 1 ∨ p * s - q * r = -1) : Touch (C p q) (C r s) :=
  ((outside_iff _ _ (radius_pos hq) (radius_pos hs)).mpr ((distance_iff hq hs).mpr h)).1

/-- Two fractions in lowest terms with the same value are equal. -/
lemma same_fraction {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s) (cq : IsCoprime p q)
    (cs : IsCoprime r s) (h : p * s = q * r) : p = r ∧ q = s := by
  have a : q ∣ s := cq.symm.dvd_of_dvd_mul_left ⟨r, h⟩
  have b : s ∣ q := cs.symm.dvd_of_dvd_mul_right ⟨p, by linarith⟩
  have e : q = s := Int.dvd_antisymm hq.le hs.le a b
  subst e
  exact ⟨mul_right_cancel₀ hq.ne' (by linarith), rfl⟩

/-- Part (a). -/
lemma part_a {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s) (cq : IsCoprime p q) (cs : IsCoprime r s)
    (hne : C p q ≠ C r s) : Disjoint (disc p q) (disc r s) ∧
      (Touch (C p q) (C r s) ↔ p * s - q * r = 1 ∨ p * s - q * r = -1) := by
  -- the integer is not zero
  have d0 : p * s - q * r ≠ 0 := fun h => by
    obtain ⟨rfl, rfl⟩ := same_fraction hq hs cq cs (by linarith)
    exact hne rfl
  have d1 : (1 : ℤ) ≤ (p * s - q * r) ^ 2 := by
    have : 0 < (p * s - q * r) ^ 2 := by positivity
    omega
  have d2 : (1 : ℝ) ≤ ((p * s - q * r : ℤ) : ℝ) ^ 2 := by exact_mod_cast d1
  have rq := radius_pos hq.ne'
  have rs := radius_pos hs.ne'
  have le : radius q + radius s ≤ ‖centre p q - centre r s‖ := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, ← sub_nonneg,
      difference hq.ne' hs.ne']
    exact div_nonneg (by linarith) (by positivity)
  have dis : Disjoint (disc p q) (disc r s) :=
    Metric.ball_disjoint_ball (by rw [dist_eq_norm]; exact le)
  refine ⟨dis, ?_⟩
  rw [← distance_iff hq.ne' hs.ne', ← outside_iff _ _ rq rs]
  exact ⟨fun h => ⟨h, dis⟩, fun h => h.1⟩

/-! ### Step 2 -/

/-- The vectors of the circles and of the lines of height `h`. -/
def lineVec (h : ℝ) : E := (0, I, 2 * h)

lemma lineVec_oriented (h : ℝ) : Oriented (lineVec h) := by rw [oriented_iff]; simp [lineVec]
lemma K_lineVec (h : ℝ) : K (lineVec h) = height h := by
  rw [K_line rfl, height]; simp [lineVec]

lemma mem_height (h : ℝ) (x : ℂ) : (x : Plane) ∈ height h ↔ x.im = h := by simp [height]

lemma height_genCircle (h : ℝ) : GenCircle (height h) := .inr ⟨I, h, I_ne_zero, rfl⟩

lemma circle_ne_height (a : ℂ) (s h : ℝ) : circle a s ≠ height h := by
  intro e
  have : (OnePoint.infty : Plane) ∈ height h := infty_mem_line _ _
  rw [← e] at this
  exact infty_notMem_circle _ _ this

/-- A circle touches a line of height `h` if the centre is above or below it at the distance of the
radius. -/
lemma touch_height {a : ℂ} {s h : ℝ} (hs : 0 < s) (e : a.im - h = s ∨ a.im - h = -s) :
    Touch (circle a s) (height h) := by
  have ne := circle_ne_height a s h
  rw [← K_vec a hs, ← K_lineVec h] at ne ⊢
  refine (FourthCircle.touch_iff_form (vec_oriented a hs.ne') (lineVec_oriented h) ne).mpr ?_
  have f : form (vec a s) (lineVec h) = (a.im - h) / s := by
    rw [form_eq]; simp [vec, lineVec]; field_simp
  rw [f]
  rcases e with e | e <;> rw [e]
  · left; exact div_self hs.ne'
  · right; rw [neg_div, div_self hs.ne']

/-- Two different horizontal lines touch, in `∞`. -/
lemma heights_touch : Touch (height 0) (height 1) := by
  have ne : height 0 ≠ height 1 := by
    intro e
    have : ((0 : ℂ) : Plane) ∈ height 1 := by rw [← e, mem_height]; rfl
    rw [mem_height] at this; norm_num at this
  rw [← K_lineVec, ← K_lineVec] at ne ⊢
  refine (FourthCircle.touch_iff_form (lineVec_oriented 0) (lineVec_oriented 1) ne).mpr (.inl ?_)
  rw [form_eq]; simp [lineVec]

/-- The circle over a fraction touches the real line, at this fraction. -/
lemma on_line {p q : ℤ} (hq : q ≠ 0) :
    Touch (C p q) (height 0) ∧ (((p / q : ℝ) : ℂ) : Plane) ∈ C p q := by
  refine ⟨touch_height (radius_pos hq) (.inl (sub_zero _)), ?_⟩
  rw [C, mem_circle_coe, ← pow_left_inj₀ (norm_nonneg _) (radius_pos hq).le two_ne_zero, nsq]
  simp [centre, radius]

lemma C_neg (p q : ℤ) : C (-p) (-q) = C p q := by
  simp [C, centre, radius]

/-- `x` is strictly between `a` and `b`. -/
def Between (x a b : ℝ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

/-- The fraction `(p + r) / (q + s)` is between the two others. -/
lemma mediant_between {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (h : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    Between ((p + r : ℤ) / (q + s : ℤ)) (p / q) (r / s) := by
  have a : (0 : ℝ) < q := by exact_mod_cast hq
  have b : (0 : ℝ) < s := by exact_mod_cast hs
  have h' : (p * s - q * r : ℝ) = 1 ∨ (p * s - q * r : ℝ) = -1 := by exact_mod_cast h
  push_cast
  rcases h' with h' | h'
  · right; constructor
    · rw [div_lt_div_iff₀ b (by positivity)]; nlinarith
    · rw [div_lt_div_iff₀ (by positivity) a]; nlinarith
  · left; constructor
    · rw [div_lt_div_iff₀ a (by positivity)]; nlinarith
    · rw [div_lt_div_iff₀ (by positivity) b]; nlinarith

/-- The other place: the circle over `(p - r) / (q - s)`, or the line of height 1 if `q = s`. -/
def other (p q r s : ℤ) : Set Plane := if q = s then height 1 else C (p - r) (q - s)

lemma other_touches {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (h : p * s - q * r = 1 ∨ p * s - q * r = -1) : GenCircle (other p q r s) ∧
      Touch (other p q r s) (height 0) ∧ Touch (other p q r s) (C p q) ∧
      Touch (other p q r s) (C r s) := by
  by_cases e : q = s
  · subst e
    have q1 : q = 1 := by
      have : q ∣ 1 := by
        rcases h with h | h
        · exact ⟨p - r, by linarith⟩
        · exact ⟨r - p, by linarith⟩
      exact Int.eq_one_of_dvd_one hq.le this
    subst q1
    have t (p : ℤ) : Touch (height 1) (C p 1) :=
      touch_symm (touch_height (radius_pos one_ne_zero) (.inr (by norm_num [centre, radius])))
    rw [other, ite_eq_left rfl]
    exact ⟨height_genCircle 1, touch_symm heights_touch, t p, t r⟩
  · have ne : q - s ≠ 0 := sub_ne_zero.mpr e
    rw [other, ite_eq_right e]
    refine ⟨.inl ⟨_, _, radius_pos ne, rfl⟩, (on_line ne).1, touch_of_unit ne hq.ne' ?_,
      touch_of_unit ne hs.ne' ?_⟩
    · rcases h with h | h
      · left; linarith
      · right; linarith
    · rcases h with h | h
      · left; linarith
      · right; linarith

/-- Part (b), the uniqueness: only two circles or lines touch the real line and both circles, and
the other one is not a circle over a fraction between `p / q` and `r / s`. -/
lemma unique {p q r s m n : ℤ} (hq : 0 < q) (hs : 0 < s) (hn : 0 < n)
    (h : p * s - q * r = 1 ∨ p * s - q * r = -1) (cm : IsCoprime (p + r) (q + s))
    (cn : IsCoprime m n) (t1 : Touch (C m n) (C p q)) (t2 : Touch (C m n) (C r s))
    (hb : Between (m / n) (p / q) (r / s)) : m = p + r ∧ n = q + s := by
  have a : (0 : ℝ) < q := by exact_mod_cast hq
  have b : (0 : ℝ) < s := by exact_mod_cast hs
  have c : (0 : ℝ) < n := by exact_mod_cast hn
  have qs : 0 < q + s := by omega
  have tpr := touch_of_unit hq.ne' hs.ne' h
  obtain ⟨z, ⟨z1, z2⟩, -⟩ := tpr.2
  obtain ⟨tp, mp⟩ := on_line (p := p) hq.ne'
  obtain ⟨tr, mr⟩ := on_line (p := r) hs.ne'
  have real (x : ℝ) : (((x : ℂ)) : Plane) ∈ height 0 := by rw [mem_height, ofReal_im]
  -- the three points of contact are different
  have pr : (p / q : ℝ) ≠ r / s := by
    rcases hb with g | g
    · exact (g.1.trans g.2).ne
    · exact (g.1.trans g.2).ne'
  have ne12 : (((p / q : ℝ) : ℂ) : Plane) ≠ (((r / s : ℝ) : ℂ) : Plane) := by
    rw [Ne, OnePoint.coe_eq_coe]; exact_mod_cast pr
  have data : FourthCircle.Data (height 0) (C p q) (C r s) (((p / q : ℝ) : ℂ) : Plane)
      (((r / s : ℝ) : ℂ) : Plane) z := by
    refine ⟨height_genCircle 0, .inl ⟨_, _, radius_pos hq.ne', rfl⟩,
      .inl ⟨_, _, radius_pos hs.ne', rfl⟩, touch_symm tp, touch_symm tr, tpr, ⟨real _, mp⟩,
      ⟨real _, mr⟩, ⟨z1, z2⟩, ne12, ?_, ?_⟩
    · rintro rfl
      exact ne12 (tr.2.unique ⟨z2, real _⟩ ⟨mr, real _⟩)
    · rintro rfl
      exact ne12 (tp.2.unique ⟨mp, real _⟩ ⟨z1, real _⟩)
  obtain ⟨⟨v₁, v₂, v₃, hv, e1, e2, e3⟩, -⟩ := (FourthCircle.fourth_circle data).1
  obtain ⟨⟨d, hd⟩, all⟩ := (FourthCircle.fourth_circle data).2 v₁ v₂ v₃ hv e1 e2 e3
  have set := (all d hd).2.1.1
  have mem {Y : Set Plane} (gY : GenCircle Y) (y1 : Touch Y (height 0)) (y2 : Touch Y (C p q))
      (y3 : Touch Y (C r s)) : Y = K (FourthCircle.uPlus v₁ v₂ v₃ d) ∨
        Y = K (FourthCircle.uMinus v₁ v₂ v₃ d) := by
    have : Y ∈ {C' | GenCircle C' ∧ C' ≠ height 0 ∧ C' ≠ C p q ∧ C' ≠ C r s ∧ Touch C' (height 0) ∧
        Touch C' (C p q) ∧ Touch C' (C r s)} := ⟨gY, y1.1, y2.1, y3.1, y1, y2, y3⟩
    rw [set] at this
    exact this
  have M := mem (.inl ⟨_, _, radius_pos qs.ne', rfl⟩) (on_line (p := p + r) qs.ne').1
    (touch_of_unit qs.ne' hq.ne' (h.symm.imp (fun h => by linarith) fun h => by linarith))
    (touch_of_unit qs.ne' hs.ne' (h.imp (fun h => by linarith) fun h => by linarith))
  obtain ⟨o0, o1, o2, o3⟩ := other_touches hq hs h
  have O := mem o0 o1 o2 o3
  have X := mem (.inl ⟨_, _, radius_pos hn.ne', rfl⟩) (on_line (p := m) hn.ne').1 t1 t2
  -- a circle over `m / n` determines the value
  have value {u v : ℤ} (hv : v ≠ 0) (e : C m n = C u v) :
      (m / n : ℝ) = u / v ∧ radius n = radius v := by
    obtain ⟨g1, g2⟩ := circle_inj (radius_pos hn.ne') (radius_pos hv) e
    exact ⟨congrArg re g1, g2⟩
  -- the other place is not between the two fractions
  have notO : C m n ≠ other p q r s := by
    intro e
    by_cases hqs : q = s
    · rw [other, ite_eq_left hqs] at e
      exact circle_ne_height _ _ _ e
    · rw [other, ite_eq_right hqs] at e
      have ne : q - s ≠ 0 := sub_ne_zero.mpr hqs
      have ne' : ((q - s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ne
      have v := (value ne e).1
      rw [div_eq_div_iff c.ne' ne'] at v
      push_cast at v
      rcases hb with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · rw [div_lt_div_iff₀ a c] at g1; rw [div_lt_div_iff₀ c b] at g2; linarith
      · rw [div_lt_div_iff₀ b c] at g1; rw [div_lt_div_iff₀ c a] at g2; linarith
  -- the two places are different
  have diff : C (p + r) (q + s) ≠ other p q r s := by
    intro e
    by_cases hqs : q = s
    · rw [other, ite_eq_left hqs] at e
      exact circle_ne_height _ _ _ e
    · rw [other, ite_eq_right hqs] at e
      have ne : q - s ≠ 0 := sub_ne_zero.mpr hqs
      have g := (circle_inj (radius_pos qs.ne') (radius_pos ne) e).2
      have ne' : ((q - s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ne
      have qs' : ((q + s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast qs.ne'
      rw [radius, radius, div_eq_div_iff (by positivity) (by positivity)] at g
      push_cast at g
      nlinarith [mul_pos a b]
  have eM : C m n = C (p + r) (q + s) := by
    rcases X with x | x <;> rcases M with y | y <;> rcases O with w | w <;>
      first
        | exact x.trans y.symm
        | exact absurd (x.trans w.symm) notO
        | exact absurd (y.trans w.symm) diff
  have v := (value qs.ne' eM).1
  have qs' : ((q + s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast qs.ne'
  rw [div_eq_div_iff c.ne' qs'] at v
  exact same_fraction hn qs cn cm (by
    have : m * (q + s) = (p + r) * n := by exact_mod_cast v
    linarith)

/-- x.geo.circles.fractions.solution. First: the circle over `p / q` touches the real line at
`p / q` and its centre is above it. Then (a), and then (b) with the formula of the remark. -/
theorem fractions :
    (∀ p q : ℤ, 0 < q → Touch (C p q) (height 0) ∧ (((p / q : ℝ) : ℂ) : Plane) ∈ C p q ∧
      0 < (centre p q).im) ∧
    (∀ p q r s : ℤ, 0 < q → 0 < s → IsCoprime p q → IsCoprime r s → C p q ≠ C r s →
      Disjoint (disc p q) (disc r s) ∧
        (Touch (C p q) (C r s) ↔ p * s - q * r = 1 ∨ p * s - q * r = -1)) ∧
    ∀ p q r s : ℤ, 0 < q → 0 < s → IsCoprime p q → IsCoprime r s → Touch (C p q) (C r s) →
      (∀ m n : ℤ, (0 < n ∧ IsCoprime m n ∧ Touch (C m n) (C p q) ∧ Touch (C m n) (C r s) ∧
        Touch (C m n) (height 0) ∧ Between (m / n) (p / q) (r / s)) ↔ m = p + r ∧ n = q + s) ∧
      1 / radius (q + s) = 1 / radius q + 1 / radius s +
        2 * √(1 / radius q * (1 / radius s)) := by
  refine ⟨fun p q hq => ⟨(on_line hq.ne').1, (on_line hq.ne').2, radius_pos hq.ne'⟩,
    fun p q r s hq hs cq cs hne => part_a hq hs cq cs hne, fun p q r s hq hs cq cs ht => ?_⟩
  have h := (part_a hq hs cq cs ht.1).2.mp ht
  have qs : 0 < q + s := by omega
  -- the fraction is in lowest terms
  have cm : IsCoprime (p + r) (q + s) := by
    rcases h with h | h
    · exact ⟨s, -r, by linarith⟩
    · exact ⟨-s, r, by linarith⟩
  refine ⟨fun m n => ⟨fun g => unique hq hs g.1 h cm g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.2, ?_⟩, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨qs, cm,
      touch_of_unit qs.ne' hq.ne' (h.symm.imp (fun h => by linarith) fun h => by linarith),
      touch_of_unit qs.ne' hs.ne' (h.imp (fun h => by linarith) fun h => by linarith),
      (on_line qs.ne').1, mediant_between hq hs h⟩
  · have a : (0 : ℝ) < q := by exact_mod_cast hq
    have b : (0 : ℝ) < s := by exact_mod_cast hs
    simp only [radius, one_div_one_div]
    rw [show 2 * (q : ℝ) ^ 2 * (2 * (s : ℝ) ^ 2) = (2 * q * s) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    push_cast; ring

end Arche.Lessons.Next.N10Circles.Fractions
end
