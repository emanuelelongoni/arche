import Arche.Lessons.Repairs.FalseNear
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SquareRoots

/-!
Certificates for the drills of `library/drills/dev.grp.sections.cocycle.square-roots.yaml`.
The complex numbers of absolute value `1` are the group `Circle` of Mathlib.
-/

open Real

/-! ### Which products are wrong? -/

/-- The number with the angle `d`, measured in degrees. -/
noncomputable def pt (d : ℝ) : Circle := Circle.exp (d * π / 180)

/-- The number `i`, of absolute value `1`. -/
noncomputable def i : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- `s(x)` is the root with half the angle, where the angle is greater than `-180` and at most
`180`. -/
def HalvesAngle (s : Circle → Circle) : Prop :=
  ∀ d : ℝ, -180 < d → d ≤ 180 → s (pt d) = pt (d / 2)

theorem pt_add (a b : ℝ) : pt (a + b) = pt a * pt b := by
  rw [pt, pt, pt, ← Circle.exp_add]; congr 1; ring

theorem pt_90 : pt 90 = i := by
  apply Circle.ext
  rw [pt, Circle.coe_exp, show (90 * π / 180 : ℝ) = π / 2 by ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem pt_180 : pt 180 = -1 := by
  rw [pt, show (180 * π / 180 : ℝ) = π by ring, Lessons.Repairs.FalseNear.exp_pi]

theorem i_mul_i : i * i = -1 := by
  rw [← pt_90, ← pt_add, ← pt_180]; norm_num

theorem pt_neg_90 : pt (-90) = -i := by
  have h : pt (-90) * i = 1 := by
    rw [← pt_90, ← pt_add]; simp [pt]
  have h' : -i * i = 1 := by rw [neg_mul, i_mul_i, neg_neg]
  exact mul_right_cancel (h.trans h'.symm)

theorem range_iff (d : ℝ) : (-180 < d ∧ d ≤ 180) ↔ (-π < d * π / 180 ∧ d * π / 180 ≤ π) := by
  have := pi_pos
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> by_contra h <;> nlinarith

/-- There is exactly one choice that halves the angle: the one of `grp.repairs.false-near`. -/
theorem halvesAngle_iff (s : Circle → Circle) :
    HalvesAngle s ↔ s = Lessons.Repairs.FalseNear.s := by
  have key : ∀ d : ℝ, -180 < d → d ≤ 180 → Lessons.Repairs.FalseNear.s (pt d) = pt (d / 2) := by
    intro d h1 h2
    obtain ⟨h3, h4⟩ := (range_iff d).1 ⟨h1, h2⟩
    rw [pt, Lessons.Repairs.FalseNear.s_exp h3 h4, pt]; congr 1; ring
  refine ⟨fun h => funext fun z => ?_, fun h => h ▸ key⟩
  have hz : pt (Complex.arg z * 180 / π) = z := by
    rw [pt, show Complex.arg z * 180 / π * π / 180 = Complex.arg z by field_simp, Circle.exp_arg]
  have hr := (range_iff (Complex.arg z * 180 / π)).2 (by
    rw [show Complex.arg z * 180 / π * π / 180 = Complex.arg z by field_simp]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩)
  rw [← hz, h _ hr.1 hr.2, key _ hr.1 hr.2]

/-- Drill `dev.grp.sections.cocycle.square-roots/which-products-fail`. Let `s(x)` be the root with half
the angle. The root of the product is not the product of the roots for `i · (-1)`, `(-1)(-1)` and
`(-i)(-i)` (options 1, 2, 3), and it is for `i · i`, `i · (-i)` and `(-1)(-i)` (options 0, 4, 5).
The angles of `i`, `-1`, `-i` are `90`, `180`, `-90`, and their roots have the angles `45`, `90`, `-45`.
For any two numbers, the root is right exactly if the sum of the angles is greater than `-180` and at
most `180`. For `(-i)(-i)` the product is `-1`, its root is `i`, and the product of the roots has the
angle `-90` and is `-i`. The function `s` exists, only one function halves the angles in this way, and
its values are square roots. -/
theorem which_products_fail :
    (∀ s : Circle → Circle, HalvesAngle s →
      (s (i * i) = s i * s i ∧
        s (i * (-1)) ≠ s i * s (-1) ∧
        s ((-1) * (-1)) ≠ s (-1) * s (-1) ∧
        s ((-i) * (-i)) ≠ s (-i) * s (-i) ∧
        s (i * (-i)) = s i * s (-i) ∧
        s ((-1) * (-i)) = s (-1) * s (-i)) ∧
      (s i = pt 45 ∧ s (-1) = pt 90 ∧ s (-i) = pt (-45)) ∧
      (∀ a b : ℝ, -180 < a ∧ a ≤ 180 → -180 < b ∧ b ≤ 180 →
        (s (pt a * pt b) = s (pt a) * s (pt b) ↔ -180 < a + b ∧ a + b ≤ 180)) ∧
      ((-i) * (-i) = -1 ∧ s ((-i) * (-i)) = i ∧ s (-i) * s (-i) = pt (-90) ∧
        s (-i) * s (-i) = -i) ∧
      (∀ z, s z ^ 2 = z)) ∧
    (pt 90 = i ∧ pt 180 = -1 ∧ pt (-90) = -i ∧ (i : ℂ) = Complex.I) ∧
    (∃! s : Circle → Circle, HalvesAngle s) := by
  refine ⟨fun s hs => ?_, ⟨pt_90, pt_180, pt_neg_90, rfl⟩,
    ⟨_, (halvesAngle_iff _).2 rfl, fun s hs => (halvesAngle_iff s).1 hs⟩⟩
  have rule : ∀ a b : ℝ, -180 < a ∧ a ≤ 180 → -180 < b ∧ b ≤ 180 →
      (s (pt a * pt b) = s (pt a) * s (pt b) ↔ -180 < a + b ∧ a + b ≤ 180) := by
    intro a b ha hb
    rw [(halvesAngle_iff s).1 hs, eq_comm, range_iff,
      show (a + b) * π / 180 = a * π / 180 + b * π / 180 by ring]
    exact Lessons.Repairs.FalseNear.right_iff ((range_iff a).1 ha) ((range_iff b).1 hb)
  have h1 : s i = pt 45 := by
    rw [← pt_90, hs _ (by norm_num) (by norm_num)]; norm_num
  have h2 : s (-1) = pt 90 := by
    rw [← pt_180, hs _ (by norm_num) (by norm_num)]; norm_num
  have h3 : s (-i) = pt (-45) := by
    rw [← pt_neg_90, hs _ (by norm_num) (by norm_num)]; norm_num
  have h4 : (-i) * (-i) = -1 := by rw [neg_mul_neg, i_mul_i]
  have h5 : s (-i) * s (-i) = pt (-90) := by rw [h3, ← pt_add]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h1, h2, h3⟩, rule,
    ⟨h4, by rw [h4, h2, pt_90], h5, h5.trans pt_neg_90⟩, fun z => ?_⟩
  · rw [← pt_90, rule _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [← pt_90, ← pt_180, Ne, rule _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [← pt_180, Ne, rule _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [← pt_neg_90, Ne, rule _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [← pt_neg_90, ← pt_90, rule _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [← pt_neg_90, ← pt_180, rule _ _ (by norm_num) (by norm_num)]; norm_num
  · rw [(halvesAngle_iff s).1 hs]; exact Lessons.Repairs.FalseNear.s_sq z

theorem i_ne_one : i ≠ 1 := fun h => by
  have := i_mul_i; rw [h, mul_one] at this; exact Circle.neg_ne_self 1 this.symm

theorem i_ne_neg_one : i ≠ -1 := fun h => by
  have := i_mul_i; rw [h, neg_mul_neg, one_mul] at this; exact Circle.neg_ne_self 1 this.symm

/-- Two square roots of the same number are equal or opposite. -/
theorem eq_or_neg {a b : Circle} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := by
  have h' : (a : ℂ) ^ 2 = (b : ℂ) ^ 2 := by rw [← Circle.coe_pow, h, Circle.coe_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h | h
  · exact .inl (Circle.ext h)
  · exact .inr (Circle.ext (by simpa using h))

/-- If one side changes its sign, an equation between two roots of the same number changes from right
to wrong or from wrong to right. -/
theorem flip {a b : Circle} (h : a ^ 2 = b ^ 2) : (-a = b ↔ ¬ a = b) := by
  rcases eq_or_neg h with rfl | rfl
  · simpa using Circle.neg_ne_self a
  · simpa using Circle.neg_ne_self b

open Classical in
/-- Drill `dev.grp.sections.cocycle.square-roots/one-root-changed`. Let `s` be any choice of square
roots with `s(1) = 1`, and let `s'` be the same choice with the root of `i` replaced by its opposite.
Then `s'` is again such a choice. Options 0, 2 and 3 change: each is right for `s'` exactly if it is
wrong for `s`. Options 1 and 4 do not change. For any `x` and `y`, the product `s(x) s(y)` changes its
sign once for each of `x`, `y` that is `i`, and `s(xy)` changes it if `xy = i`. Such a choice `s`
exists. -/
theorem one_root_changed :
    (∀ s : Circle → Circle, (∀ x, s x ^ 2 = x) → s 1 = 1 →
      let s' := Function.update s i (-s i)
      ((∀ x, s' x ^ 2 = x) ∧ s' 1 = 1) ∧
      ((s' i * s' (-1) = s' (-i) ↔ ¬ s i * s (-1) = s (-i)) ∧
        (s' i * s' i = s' (-1) ↔ s i * s i = s (-1)) ∧
        (s' i * s' (-i) = s' 1 ↔ ¬ s i * s (-i) = s 1) ∧
        (s' (-1) * s' (-i) = s' i ↔ ¬ s (-1) * s (-i) = s i) ∧
        (s' (-1) * s' (-1) = s' 1 ↔ s (-1) * s (-1) = s 1)) ∧
      (∀ x y, s' x * s' y =
        (if x = i then -1 else 1) * (if y = i then -1 else 1) * (s x * s y)) ∧
      (∀ x y, s' (x * y) = (if x * y = i then -1 else 1) * s (x * y))) ∧
    (i * (-1) = -i ∧ i * i = -1 ∧ i * (-i) = 1 ∧ (-1) * (-i) = i ∧ (-1 : Circle) * (-1) = 1) ∧
    (∃ s : Circle → Circle, (∀ x, s x ^ 2 = x) ∧ s 1 = 1) := by
  have p3 : i * (-i) = 1 := by rw [mul_neg, i_mul_i, neg_neg]
  refine ⟨?_, ⟨by simp, i_mul_i, p3, by simp, by simp⟩,
    ⟨_, Lessons.Repairs.FalseNear.s_sq, Lessons.Repairs.FalseNear.s_one⟩⟩
  intro s hs h1 s'
  have ei : s' i = -s i := Function.update_self ..
  have en : ∀ x, x ≠ i → s' x = s x := fun x hx => Function.update_of_ne hx ..
  have e1 : s' 1 = s 1 := en _ i_ne_one.symm
  have em : s' (-1) = s (-1) := en _ i_ne_neg_one.symm
  have ej : s' (-i) = s (-i) := en _ (Circle.neg_ne_self i)
  have sg : ∀ x, s' x = (if x = i then -1 else 1) * s x := by
    intro x
    split_ifs with h
    · rw [h, ei, neg_one_mul]
    · rw [en x h, one_mul]
  refine ⟨⟨fun x => ?_, e1.trans h1⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, fun x y => ?_, fun x y => sg _⟩
  · by_cases h : x = i
    · rw [h, ei, neg_sq, hs]
    · rw [en x h, hs]
  · rw [ei, em, ej, neg_mul]
    exact flip (by rw [mul_pow, hs, hs, hs]; simp)
  · rw [ei, em, neg_mul_neg]
  · rw [ei, ej, e1, neg_mul]
    exact flip (by rw [mul_pow, hs, hs, hs, p3])
  · rw [ei, em, ej, eq_comm, flip (by rw [mul_pow, hs, hs, hs]; simp), eq_comm]
  · rw [em, e1]
  · rw [sg x, sg y, mul_mul_mul_comm]

/-! ### By how much? -/

/-- The error of a choice `s` for the pair `x, y`: the sum of the two choices minus the choice for the
sum. -/
def err {Q G : Type*} [Add Q] [Add G] [Sub G] (s : Q → G) (x y : Q) : G := s x + s y - s (x + y)

/-- Position `0` for *even* (which is `0` modulo `2`), and position `k` for *odd* (`1` modulo `2`). -/
def dial (k : ZMod 10) : ZMod 2 → ZMod 10 := ![0, k]

/-- Drill `dev.grp.sections.cocycle.square-roots/odd-position`. For `k = 1, 3, 5, 7, 9` the error of
odd plus odd is `2, 6, 0, 4, 8`. It is `k + k - 0` for every `k`. For every odd `k` the error is even,
and it is `0` only for `k = 5`; and only this choice respects all sums. -/
theorem odd_position :
    (err (dial 1) 1 1 = 2 ∧ err (dial 3) 1 1 = 6 ∧ err (dial 5) 1 1 = 0 ∧
      err (dial 7) 1 1 = 4 ∧ err (dial 9) 1 1 = 8) ∧
    ((1 : ZMod 2) + 1 = 0 ∧ ∀ k, err (dial k) 1 1 = k + k - 0) ∧
    (∀ k : ZMod 10, ZMod.castHom (by decide : 2 ∣ 10) (ZMod 2) k = 1 →
      (∀ x, ZMod.castHom (by decide : 2 ∣ 10) (ZMod 2) (dial k x) = x) ∧
      ZMod.castHom (by decide : 2 ∣ 10) (ZMod 2) (err (dial k) 1 1) = 0 ∧
      (err (dial k) 1 1 = 0 ↔ k = 5) ∧
      ((∀ x y, err (dial k) x y = 0) ↔ k = 5)) := by
  decide

/-- For the last digit `x` the number `x` itself, but `95` for the last digit `5`. -/
def digit (x : ZMod 10) : ZMod 100 := if x = 5 then 95 else (x.val : ZMod 100)

/-- Drill `dev.grp.sections.cocycle.square-roots/last-digits`. The errors of the pairs `9, 9` and
`5, 5` and `7, 8` are `10`, `90` and `20` modulo `100`. The chosen numbers have the right last digits.
The rest are the sums in the explanation. -/
theorem last_digits :
    (err digit 9 9 = 10 ∧ err digit 5 5 = 90 ∧ err digit 7 8 = 20) ∧
    (∀ x, ZMod.castHom (by decide : 10 ∣ 100) (ZMod 10) (digit x) = x) ∧
    (((7 : ZMod 10) + 8 = 5 ∧ digit 7 + digit 8 = 15 ∧ digit 5 = 95 ∧ (15 - 95 : ℤ) = -80 ∧
        (-80 : ZMod 100) = 20) ∧
      ((5 : ZMod 10) + 5 = 0 ∧ (95 + 95 : ℤ) = 190 ∧ digit 0 = 0 ∧ (190 : ZMod 100) = 90) ∧
      ((9 : ZMod 10) + 9 = 8 ∧ digit 9 + digit 9 = 18 ∧ digit 8 = 8 ∧ (18 - 8 : ℤ) = 10)) := by
  decide

/-! ### Which line needs it? -/

/-- Drill `dev.grp.sections.cocycle.square-roots/conjugation-by-lifts`. Let `A` be a normal subgroup of
any group `G`, and let `g` and `h` lie in the same coset of `A`. The lines 0, 1 and 2 follow: `h = bg`
with `b` in `A`; for every such `b` the second line holds; and `gag⁻¹` lies in `A`. If `A` is abelian, line 3
is right as well, and line 4 always follows from the lines before it. But line 3 does not follow without
this: in `S₃` with `A = G`, `g = e` and a suitable `h = bg` it is false, and so is the conclusion.
In fact the conclusion holds for all `g`, `h`, `a` exactly if `A` is abelian. -/
theorem conjugation_by_lifts :
    (∀ (G : Type*) [Group G] (A : Subgroup G) [A.Normal],
      (∀ g h : G, (g : G ⧸ A) = h → ∃ b ∈ A, h = b * g) ∧
      (∀ g h b a : G, h = b * g → h * a * h⁻¹ = b * (g * a * g⁻¹) * b⁻¹) ∧
      (∀ g a : G, a ∈ A → g * a * g⁻¹ ∈ A) ∧
      ((∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
        ∀ g b a : G, b ∈ A → a ∈ A → b * (g * a * g⁻¹) * b⁻¹ = g * a * g⁻¹) ∧
      (∀ g h b a : G, h * a * h⁻¹ = b * (g * a * g⁻¹) * b⁻¹ →
        b * (g * a * g⁻¹) * b⁻¹ = g * a * g⁻¹ → h * a * h⁻¹ = g * a * g⁻¹) ∧
      ((∀ g h : G, (g : G ⧸ A) = h → ∀ a ∈ A, h * a * h⁻¹ = g * a * g⁻¹) ↔
        ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)) ∧
    (∃ h b a : Equiv.Perm (Fin 3),
      ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) = h ∧
      b ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∧ a ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∧
      h = b * 1 ∧ b * (1 * a * 1⁻¹) * b⁻¹ ≠ 1 * a * 1⁻¹ ∧ h * a * h⁻¹ ≠ 1 * a * 1⁻¹) := by
  refine ⟨fun G _ A hA => ?_, ?_⟩
  · have l0 : ∀ g h : G, (g : G ⧸ A) = h → ∃ b ∈ A, h = b * g := fun g h hgh =>
      ⟨h * g⁻¹, hA.mem_comm (QuotientGroup.eq.1 hgh), by group⟩
    have l1 : ∀ g h b a : G, h = b * g → h * a * h⁻¹ = b * (g * a * g⁻¹) * b⁻¹ := by
      rintro g _ b a rfl; group
    have l2 : ∀ g a : G, a ∈ A → g * a * g⁻¹ ∈ A := fun g a ha => hA.conj_mem a ha g
    have l3 : (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
        ∀ g b a : G, b ∈ A → a ∈ A → b * (g * a * g⁻¹) * b⁻¹ = g * a * g⁻¹ :=
      fun hc g b a hb ha => by rw [hc b hb _ (l2 g a ha), mul_inv_cancel_right]
    refine ⟨l0, l1, l2, l3, fun g h b a h1 h2 => h1.trans h2, fun H x hx y hy => ?_,
      fun hc g h hgh a ha => ?_⟩
    · have := H 1 x (QuotientGroup.eq.2 (by simpa using hx)) y hy
      rw [one_mul, inv_one, mul_one] at this
      exact mul_inv_eq_iff_eq_mul.1 this
    · obtain ⟨b, hb, e⟩ := l0 g h hgh
      rw [l1 g h b a e, l3 hc g b a hb ha]
  · refine ⟨Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 1 2, QuotientGroup.eq.2 trivial, trivial,
      trivial, ?_, ?_, ?_⟩ <;> decide

/-! ### A table with an action -/

/-- The chosen maps of the remainders modulo `7`: `z ↦ z` for `1`, `z ↦ 2z + 1` for `2`, and `z ↦ 4z`
for `4`. (For other factors nothing is chosen; there the value `z` has no meaning.) -/
def chosen (x z : ZMod 7) : ZMod 7 := if x = 2 then 2 * z + 1 else if x = 4 then 4 * z else z

/-- `k` is the shift `f(x, y)`: the map `s(x) s(y)`, with `s(y)` applied first, is `s(xy)` followed by
`z ↦ z + k`. -/
def IsShift (x y k : ZMod 7) : Prop := ∀ z, chosen x (chosen y z) = chosen (x * y) z + k

instance (x y k : ZMod 7) : Decidable (IsShift x y k) := inferInstanceAs (Decidable (∀ _, _))

/-- Drill `dev.grp.sections.cocycle.square-roots/table-mod-seven`. The shifts `f(2, 2)`, `f(2, 4)`,
`f(4, 2)`, `f(4, 4)` are `3`, `1`, `4`, `6` and nothing else. For all factors `1`, `2`, `4` the product is
again one of them, and there is exactly one shift. The rest are the compositions in the explanation. -/
theorem table_mod_seven :
    ((∀ k, IsShift 2 2 k ↔ k = 3) ∧ (∀ k, IsShift 2 4 k ↔ k = 1) ∧
      (∀ k, IsShift 4 2 k ↔ k = 4) ∧ (∀ k, IsShift 4 4 k ↔ k = 6)) ∧
    (∀ x ∈ ({1, 2, 4} : Finset (ZMod 7)), ∀ y ∈ ({1, 2, 4} : Finset (ZMod 7)),
      x * y ∈ ({1, 2, 4} : Finset (ZMod 7)) ∧ ∃ k, IsShift x y k ∧ ∀ l, IsShift x y l → l = k) ∧
    (∀ z, (chosen 1 z = z ∧ chosen 2 z = 2 * z + 1 ∧ chosen 4 z = 4 * z) ∧
      chosen 2 (chosen 2 z) = 4 * z + 3 ∧ chosen 2 (chosen 4 z) = z + 1 ∧
      chosen 4 (chosen 2 z) = z + 4 ∧ chosen 4 (chosen 4 z) = 2 * z) ∧
    ((2 : ZMod 7) * 2 = 4 ∧ (2 : ZMod 7) * 4 = 1 ∧ (4 : ZMod 7) * 2 = 1 ∧ (4 : ZMod 7) * 4 = 2 ∧
      (-1 : ZMod 7) = 6) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  decide

/-! ### What the equation forbids -/

/-- The equation `x · f(y, z) + f(x, yz) = f(x, y) + f(xy, z)` for all `x`, `y`, `z`. -/
def Equation {Q A : Type*} [Group Q] [AddCommGroup A] [MulAction Q A] (f : Q → Q → A) : Prop :=
  ∀ x y z, x • f y z + f x (y * z) = f x y + f (x * y) z

/-- Drill `dev.grp.sections.cocycle.square-roots/one-cell`. Let `Q = {e, t}` be any group with two
elements that acts on the remainders modulo `8` by `t · a = 3a`. There is a table `f` with `0` in the
cells of `e`, with `f(t, t) = k`, and with the equation for all `x, y, z`, exactly if `k = 0` or `k = 4`.
So of the options `0, 1, 2, 4, 6` the first and the fourth are possible and the others are not. For
`x = y = z = t` the equation says `3k = k`, that is `2k = 0`; if one of `x`, `y`, `z` is `e`, it holds for
every `k`. Such a `Q` with such an action exists. -/
theorem one_cell :
    (∀ (Q : Type*) [Group Q] [MulAction Q (ZMod 8)] (t : Q), t ≠ 1 → (∀ x : Q, x = 1 ∨ x = t) →
      (∀ a : ZMod 8, t • a = 3 * a) →
      let Possible : ZMod 8 → Prop := fun k => ∃ f : Q → Q → ZMod 8,
        (f 1 1 = 0 ∧ f 1 t = 0 ∧ f t 1 = 0 ∧ f t t = k) ∧ Equation f
      (Possible 0 ∧ ¬ Possible 1 ∧ ¬ Possible 2 ∧ Possible 4 ∧ ¬ Possible 6) ∧
      (∀ k, Possible k ↔ k = 0 ∨ k = 4) ∧
      (∀ f : Q → Q → ZMod 8, f 1 1 = 0 → f 1 t = 0 → f t 1 = 0 →
        (t • f t t + f t (t * t) = f t t + f (t * t) t ↔ 3 * f t t = f t t) ∧
        (∀ x y z, x = 1 ∨ y = 1 ∨ z = 1 →
          x • f y z + f x (y * z) = f x y + f (x * y) z))) ∧
    (∀ k : ZMod 8, (3 * k = k ↔ 2 * k = 0) ∧ (2 * k = 0 ↔ k = 0 ∨ k = 4)) ∧
    (∃ (_ : MulAction (Multiplicative (ZMod 2)) (ZMod 8)) (t : Multiplicative (ZMod 2)),
      t ≠ 1 ∧ (∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = t) ∧ ∀ a : ZMod 8, t • a = 3 * a) := by
  have num : ∀ k : ZMod 8, (3 * k = k ↔ 2 * k = 0) ∧ (2 * k = 0 ↔ k = 0 ∨ k = 4) := by decide
  refine ⟨?_, num,
    ⟨{ smul := fun u a => if u = 1 then a else 3 * a
       one_smul := by decide
       mul_smul := by decide }, Multiplicative.ofAdd 1, by decide, by decide, by decide⟩⟩
  intro Q _ _ t ht hQ hact Possible
  have htt : t * t = 1 := by
    rcases hQ (t * t) with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) ht
  have zero : ∀ x : Q, x • (0 : ZMod 8) = 0 := by
    intro x
    rcases hQ x with rfl | rfl
    · exact one_smul _ _
    · rw [hact, mul_zero]
  have cells : ∀ f : Q → Q → ZMod 8, f 1 1 = 0 → f 1 t = 0 → f t 1 = 0 →
      (t • f t t + f t (t * t) = f t t + f (t * t) t ↔ 3 * f t t = f t t) ∧
      (∀ x y z, x = 1 ∨ y = 1 ∨ z = 1 → x • f y z + f x (y * z) = f x y + f (x * y) z) := by
    intro f h1 h2 h3
    have l : ∀ y, f 1 y = 0 := fun y => by rcases hQ y with rfl | rfl <;> assumption
    have r : ∀ x, f x 1 = 0 := fun x => by rcases hQ x with rfl | rfl <;> assumption
    refine ⟨by rw [htt, hact, l, r, add_zero, add_zero], ?_⟩
    rintro x y z (rfl | rfl | rfl)
    · rw [one_smul, l, l, one_mul, add_zero, zero_add]
    · rw [l, r, zero, one_mul, mul_one]
    · rw [r, r, zero, mul_one, zero_add, add_zero]
  have main : ∀ k, Possible k ↔ k = 0 ∨ k = 4 := by
    intro k
    rw [← (num k).2, ← (num k).1]
    constructor
    · rintro ⟨f, ⟨h1, h2, h3, rfl⟩, hf⟩
      exact (cells f h1 h2 h3).1.1 (hf t t t)
    · intro hk
      classical
      let f : Q → Q → ZMod 8 := fun x y => if x = t ∧ y = t then k else 0
      have h1 : f 1 1 = 0 := by simp [f, ht.symm]
      have h2 : f 1 t = 0 := by simp [f, ht.symm]
      have h3 : f t 1 = 0 := by simp [f, ht.symm]
      have h4 : f t t = k := by simp [f]
      refine ⟨f, ⟨h1, h2, h3, h4⟩, fun x y z => ?_⟩
      obtain ⟨c1, c2⟩ := cells f h1 h2 h3
      rcases hQ x with hx | hx
      · exact c2 x y z (.inl hx)
      rcases hQ y with hy | hy
      · exact c2 x y z (.inr (.inl hy))
      rcases hQ z with hz | hz
      · exact c2 x y z (.inr (.inr hz))
      rw [hx, hy, hz]
      exact c1.2 (by rw [h4, hk])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, main, cells⟩ <;> rw [main] <;> decide

/-- The numbers chosen modulo `12` for `0, 1, 2, 3` modulo `4`, with the number `k` for `1`. -/
def four (k : ZMod 12) : ZMod 4 → ZMod 12 := ![0, k, 2, 3]

/-- Drill `dev.grp.sections.cocycle.square-roots/replace-one`. With the choice `0, 5, 2, 3` the errors
`f(1, 1)`, `f(2, 3)`, `f(1, 3)`, `f(3, 3)` are `8`, `0`, `8`, `4`. With `1` in the place of `5` they are
`0`, `4`, `4`, `4`. In both choices the numbers have the right remainders modulo `4`. The sums are those
of the explanation. -/
theorem replace_one :
    (err (four 5) 1 1 = 8 ∧ err (four 5) 2 3 = 0 ∧ err (four 5) 1 3 = 8 ∧ err (four 5) 3 3 = 4) ∧
    (err (four 1) 1 1 = 0 ∧ err (four 1) 2 3 = 4 ∧ err (four 1) 1 3 = 4 ∧ err (four 1) 3 3 = 4) ∧
    (∀ x, ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) (four 5 x) = x ∧
      ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) (four 1 x) = x) ∧
    ((2 : ZMod 4) + 3 = 1 ∧ (5 + 5 - 2 : ℤ) = 8 ∧ (2 + 3 - 5 : ℤ) = 0 ∧ (5 + 3 - 0 : ℤ) = 8 ∧
      (3 + 3 - 2 : ℤ) = 4) := by
  decide

end Arche.Drills.Items.SquareRoots
