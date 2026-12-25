import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SeaAndGarden

/-!
Certificates for the drills of `library/drills/dev.geo.between.wall.sea-and-garden.yaml`.

The real plane is `ℝ × ℝ`. `Convex ℝ C` says that `C` contains with any two points the segment
between them, and `convexHull ℝ S` is the smallest convex set that contains `S`. A line of the plane
is the set of the points with `a x + b y = c`, where `a` and `b` are not both `0`, and its two open
sides are given by `<` and `>`. Lengths are the usual ones: the square of the distance from `(0, 0)`
is written `x ^ 2 + y ^ 2`.
-/

open Set

/-! ### Two convex colours -/

/-- The red points are `R` and all others are blue. Both colours are convex. -/
def BothConvex (R : Set (ℝ × ℝ)) : Prop := Convex ℝ R ∧ Convex ℝ Rᶜ

/-- A disc with its border is convex. -/
theorem disc_convex (m n r : ℝ) :
    Convex ℝ {p : ℝ × ℝ | (p.1 - m) ^ 2 + (p.2 - n) ^ 2 ≤ r} := by
  intro p hp q hq a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2 - q.2))]

/-- Drill `dev.geo.between.wall.sea-and-garden/which-paintings`. In the cases 0, 2 and 3 both colours
are convex, in the cases 1 and 4 they are not. Then the reasons: the disc is convex but the points
outside of it are not; in the third case a point strictly between two red points, one of which has
`x < 0`, has `x < 0`; in the last case `(0, 0)` and `(0, 1)` are red, and `(0, 1 / √2)` lies between
them and is blue. -/
theorem which_paintings :
    (BothConvex {p | 0 ≤ p.2} ∧
      ¬ BothConvex {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
      BothConvex {p | p.1 < 0 ∨ p.1 = 0 ∧ p.2 < 0} ∧
      BothConvex ∅ ∧
      ¬ BothConvex {p | p.1 < 0 ∨ p.1 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.2}) ∧
    (Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
      ¬ Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}ᶜ) ∧
    (∀ P Q : ℝ × ℝ, P.1 < 0 → Q.1 ≤ 0 → ∀ t : ℝ, 0 < t → t < 1 →
      ((1 - t) • P + t • Q).1 < 0) ∧
    (((0, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 < 0 ∨ p.1 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.2} ∧
      ((0, 1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 < 0 ∨ p.1 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.2} ∧
      ((0, 1 / √2) : ℝ × ℝ) ∈ segment ℝ ((0, 0) : ℝ × ℝ) (0, 1) ∧
      ((0, 1 / √2) : ℝ × ℝ) ∉ {p : ℝ × ℝ | p.1 < 0 ∨ p.1 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.2}) := by
  have disc : Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
    simpa using disc_convex 0 0 1
  have out : ¬ Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}ᶜ := by
    intro h
    have := h (x := ((2, 0) : ℝ × ℝ)) (by simp) (y := ((-2, 0) : ℝ × ℝ))
      (by simp) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    apply this
    simp
  have r0 : ((0, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 < 0 ∨ p.1 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.2} :=
    Or.inr ⟨rfl, 0, by simp⟩
  have r1 : ((0, 1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 < 0 ∨ p.1 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.2} :=
    Or.inr ⟨rfl, 1, by simp⟩
  have s : ((0, 1 / √2) : ℝ × ℝ) ∈ segment ℝ ((0, 0) : ℝ × ℝ) (0, 1) := by
    have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
    have h2 : 1 / √2 ≤ 1 := (div_le_one (by positivity)).mpr h1
    exact ⟨1 - 1 / √2, 1 / √2, by linarith, by positivity, by ring, by ext <;> simp⟩
  have b : ((0, 1 / √2) : ℝ × ℝ) ∉
      {p : ℝ × ℝ | p.1 < 0 ∨ p.1 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.2} := by
    rintro (h | ⟨-, q, hq⟩)
    · exact lt_irrefl _ h
    · refine irrational_sqrt_two ⟨q⁻¹, ?_⟩
      simp only at hq
      rw [Rat.cast_inv, hq, one_div, inv_inv]
  refine ⟨⟨⟨?_, ?_⟩, fun h => out h.2, ⟨?_, ?_⟩, ⟨convex_empty, by simpa using convex_univ⟩,
    fun h => b (h.1.segment_subset r0 r1 s)⟩, ⟨disc, out⟩, ?_, r0, r1, s, b⟩
  · intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    positivity
  · intro p hp q hq a b ha hb hab
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hq
    · nlinarith [mul_neg_of_pos_of_neg ha hp, mul_nonpos_of_nonneg_of_nonpos hb hq.le]
  · intro p hp q hq a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hq
    rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : a = 1 := by linarith
      simpa using hp
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    rcases hp with hp | ⟨hp, hp'⟩ <;> rcases hq with hq | ⟨hq, hq'⟩
    · left; nlinarith [mul_neg_of_pos_of_neg ha hp, mul_neg_of_pos_of_neg hb hq]
    · left; rw [hq]; nlinarith [mul_neg_of_pos_of_neg ha hp]
    · left; rw [hp]; nlinarith [mul_neg_of_pos_of_neg hb hq]
    · right
      exact ⟨by simp [hp, hq],
        by nlinarith [mul_neg_of_pos_of_neg ha hp', mul_neg_of_pos_of_neg hb hq']⟩
  · have key : ({p : ℝ × ℝ | p.1 < 0 ∨ p.1 = 0 ∧ p.2 < 0} : Set (ℝ × ℝ))ᶜ =
        {p | 0 < p.1 ∨ p.1 = 0 ∧ 0 ≤ p.2} := by
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_and, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1.eq_or_lt with h | h
        · exact Or.inr ⟨h.symm, h2 h.symm⟩
        · exact Or.inl h
      · rintro (h | ⟨h, h'⟩)
        · exact ⟨h.le, fun e => absurd e h.ne'⟩
        · exact ⟨h.ge, fun _ => h'⟩
    rw [key]
    intro p hp q hq a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hq
    rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : a = 1 := by linarith
      simpa using hp
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    rcases hp with hp | ⟨hp, hp'⟩ <;> rcases hq with hq | ⟨hq, hq'⟩
    · left; positivity
    · left; rw [hq]; nlinarith [mul_pos ha hp]
    · left; rw [hp]; nlinarith [mul_pos hb hq]
    · right; exact ⟨by simp [hp, hq], by positivity⟩
  · intro P Q hP hQ t h0 h1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h1) hP,
      mul_nonpos_of_nonneg_of_nonpos h0.le hQ]

/-! ### Is there a border? -/

/-- The numbers in `R` are red and all others are blue. Both colours occur, no blue number lies
between two red ones, and no red number between two blue ones. -/
def IsPainting {K : Type*} [LinearOrder K] (R : Set K) : Prop :=
  R.Nonempty ∧ Rᶜ.Nonempty ∧
    (∀ r ∈ R, ∀ s ∈ R, ∀ x ∉ R, ¬ (r < x ∧ x < s)) ∧
    (∀ r ∉ R, ∀ s ∉ R, ∀ x ∈ R, ¬ (r < x ∧ x < s))

/-- All numbers smaller than `c` have one colour, and all larger numbers have the other. -/
def IsBorder {K : Type*} [LinearOrder K] (R : Set K) (c : K) : Prop :=
  ((∀ x < c, x ∈ R) ∧ ∀ x > c, x ∉ R) ∨ ((∀ x < c, x ∉ R) ∧ ∀ x > c, x ∈ R)

/-- The painting of the rational line: red are the negative numbers and those with a square less
than `2`. -/
def redRational : Set ℚ := {x | x < 0 ∨ x ^ 2 < 2}

/-- If some red number is smaller than some blue one, the least upper bound of the red numbers exists
in `ℝ`, all smaller numbers are red and all larger ones are blue. -/
theorem real_border {R : Set ℝ} (h : IsPainting R) (hl : ∃ r ∈ R, ∃ b ∉ R, r < b) :
    IsLUB R (sSup R) ∧ (∀ x < sSup R, x ∈ R) ∧ ∀ x > sSup R, x ∉ R := by
  obtain ⟨hR, -, h1, h2⟩ := h
  obtain ⟨r, hr, b, hb, hrb⟩ := hl
  have key : ∀ s ∈ R, ∀ x ∉ R, s < x := by
    intro s hs x hx
    by_contra hsx
    have hxs : x < s := lt_of_le_of_ne (not_lt.mp hsx) fun e => hx (e ▸ hs)
    rcases lt_trichotomy x r with hxr | rfl | hrx
    · exact h2 x hx b hb r hr ⟨hxr, hrb⟩
    · exact hx hr
    · exact h1 r hr s hs x hx ⟨hrx, hxs⟩
  have bdd : BddAbove R := ⟨b, fun s hs => (key s hs b hb).le⟩
  refine ⟨isLUB_csSup hR bdd, fun x hx => ?_, fun x hx hxR => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup hR hx
    by_contra hxR
    exact lt_asymm hxs (key s hs x hxR)
  · exact absurd (le_csSup bdd hxR) (not_le.mpr hx)

theorem mem_redRational (x : ℚ) : x ∈ redRational ↔ (x : ℝ) < √2 := by
  simp only [redRational, mem_ofPred_eq]
  have e : x ^ 2 < 2 ↔ (x : ℝ) ^ 2 < 2 := by exact_mod_cast Iff.rfl
  rw [e]
  constructor
  · rintro (h | h)
    · exact lt_of_lt_of_le (by exact_mod_cast h) (Real.sqrt_nonneg 2)
    · exact Real.lt_sqrt_of_sq_lt h
  · intro h
    rcases lt_or_ge x 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ((Real.lt_sqrt (by exact_mod_cast h0)).mp h)

/-- Drill `dev.geo.between.wall.sea-and-garden/is-there-a-border`. On the real line every such
painting has a border, and on the rational line not every one has. If red is on the left on the real
line, the least upper bound of the red numbers is a border. On the rational line the painting of the
explanation is allowed, it has no border, and as near as one likes to each rational number there is a
red number above it or a blue one below it. -/
theorem is_there_a_border :
    (∀ R : Set ℝ, IsPainting R → ∃ c, IsBorder R c) ∧
    ¬ (∀ R : Set ℚ, IsPainting R → ∃ c, IsBorder R c) ∧
    (∀ R : Set ℝ, IsPainting R → (∃ r ∈ R, ∃ b ∉ R, r < b) →
      IsLUB R (sSup R) ∧ (∀ x < sSup R, x ∈ R) ∧ ∀ x > sSup R, x ∉ R) ∧
    IsPainting redRational ∧ (¬ ∃ c, IsBorder redRational c) ∧
    ∀ c ε : ℚ, 0 < ε → (∃ r ∈ redRational, c < r ∧ r < c + ε) ∨
      ∃ b ∉ redRational, c - ε < b ∧ b < c := by
  have paint : IsPainting redRational := by
    refine ⟨⟨0, by simp [redRational]⟩, ⟨2, by simp [redRational]; norm_num⟩, ?_, ?_⟩
    · rintro r - s hs x hx ⟨-, h⟩
      rw [mem_redRational] at hs hx
      exact hx (lt_trans (by exact_mod_cast h) hs)
    · rintro r hr s - x hx ⟨h, -⟩
      rw [mem_redRational] at hr hx
      exact hr (lt_trans (by exact_mod_cast h) hx)
  have near : ∀ c ε : ℚ, 0 < ε → (∃ r ∈ redRational, c < r ∧ r < c + ε) ∨
      ∃ b ∉ redRational, c - ε < b ∧ b < c := by
    intro c ε hε
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    rcases lt_trichotomy (c : ℝ) √2 with h | h | h
    · left
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right (c : ℝ) hε'))
      exact ⟨q, (mem_redRational q).mpr (h2.trans_le (min_le_left _ _)), by exact_mod_cast h1,
        by exact_mod_cast h2.trans_le (min_le_right _ _)⟩
    · exact absurd ⟨c, h⟩ irrational_sqrt_two
    · right
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt h (sub_lt_self (c : ℝ) hε'))
      exact ⟨q, fun hq => lt_asymm ((mem_redRational q).mp hq) ((le_max_left _ _).trans_lt h1),
        by exact_mod_cast (le_max_right _ _).trans_lt h1, by exact_mod_cast h2⟩
  have none : ¬ ∃ c, IsBorder redRational c := by
    rintro ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases near c 1 one_pos with ⟨r, hr, h, -⟩ | ⟨b, hb, -, h⟩
      · exact h2 r h hr
      · exact hb (h1 b h)
    · refine h1 (min (c - 1) (-1)) ((min_le_left _ _).trans_lt (by linarith)) (Or.inl ?_)
      exact (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨fun R hR => ?_, fun h => none (h _ paint), fun R => real_border, paint, none, near⟩
  obtain ⟨r, hr⟩ := hR.1
  obtain ⟨b, hb⟩ := hR.2.1
  rcases lt_trichotomy r b with h | rfl | h
  · exact ⟨_, Or.inl (real_border hR ⟨r, hr, b, hb, h⟩).2⟩
  · exact absurd hr hb
  · have hR' : IsPainting Rᶜ :=
      ⟨hR.2.1, by simpa using hR.1, fun p hp q hq x hx => hR.2.2.2 p hp q hq x (not_not.mp hx),
        fun p hp q hq x hx => hR.2.2.1 p (not_not.mp hp) q (not_not.mp hq) x hx⟩
    obtain ⟨-, h1, h2⟩ := real_border hR' ⟨b, hb, r, not_not.mpr hr, h⟩
    exact ⟨_, Or.inr ⟨h1, fun x hx => not_not.mp (h2 x hx)⟩⟩

/-! ### Find the direction -/

/-- The product `u · v` of two vectors of the plane. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- `u · a ≤ u · b` for all `a` in `A` and all `b` in `B`. -/
def Directs (A B : Set (ℝ × ℝ)) (u : ℝ × ℝ) : Prop := ∀ a ∈ A, ∀ b ∈ B, dot u a ≤ dot u b

/-- Drill `dev.geo.between.wall.sea-and-garden/which-directions`. The vectors `(0, 1)` and `(1, 1)`
have the property, and the other three do not. Then the numbers of the explanation: for each vector
the products with the two points of `A` and with the two points of `B`. -/
theorem which_directions :
    (Directs {(0, 0), (1, 0)} {(0, 2), (3, 2)} (0, 1) ∧
      Directs {(0, 0), (1, 0)} {(0, 2), (3, 2)} (1, 1) ∧
      ¬ Directs {(0, 0), (1, 0)} {(0, 2), (3, 2)} (1, 0) ∧
      ¬ Directs {(0, 0), (1, 0)} {(0, 2), (3, 2)} (0, -1) ∧
      ¬ Directs {(0, 0), (1, 0)} {(0, 2), (3, 2)} (-1, 1)) ∧
    (dot (0, 1) (0, 0) = 0 ∧ dot (0, 1) (1, 0) = 0 ∧
      dot (0, 1) (0, 2) = 2 ∧ dot (0, 1) (3, 2) = 2) ∧
    (dot (1, 1) (0, 0) = 0 ∧ dot (1, 1) (1, 0) = 1 ∧
      dot (1, 1) (0, 2) = 2 ∧ dot (1, 1) (3, 2) = 5) ∧
    (dot (1, 0) (0, 0) = 0 ∧ dot (1, 0) (1, 0) = 1 ∧
      dot (1, 0) (0, 2) = 0 ∧ dot (1, 0) (3, 2) = 3) ∧
    (dot (0, -1) (0, 0) = 0 ∧ dot (0, -1) (1, 0) = 0 ∧
      dot (0, -1) (0, 2) = -2 ∧ dot (0, -1) (3, 2) = -2) ∧
    (dot (-1, 1) (0, 0) = 0 ∧ dot (-1, 1) (1, 0) = -1 ∧
      dot (-1, 1) (0, 2) = 2 ∧ dot (-1, 1) (3, 2) = -1) := by
  simp only [Directs, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, dot]
  norm_num

/-- The triangle with the corners `(3, 1)`, `(1, 3)` and `(4, 4)`, with its inside. -/
def triangle : Set (ℝ × ℝ) := convexHull ℝ {(3, 1), (1, 3), (4, 4)}

/-- The points of the triangle are the averages of its corners. -/
theorem mem_triangle (y : ℝ × ℝ) : y ∈ triangle ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a + b + c = 1 ∧ y = (3 * a + b + 4 * c, a + 3 * b + 4 * c) := by
  rw [triangle, convexHull_insert (by simp), convexHull_pair]
  simp only [convexJoin, mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left]
  constructor
  · rintro ⟨z, ⟨s, t, hs, ht, hst, rfl⟩, p, q, hp, hq, hpq, rfl⟩
    refine ⟨p, q * s, q * t, hp, by positivity, by positivity, ?_, ?_⟩
    · rw [add_assoc, ← mul_add, hst, mul_one, hpq]
    · ext <;> simp <;> ring
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    rcases (add_nonneg hb hc).eq_or_lt with h0 | h0
    · obtain rfl : b = 0 := by linarith
      obtain rfl : c = 0 := by linarith
      obtain rfl : a = 1 := by linarith
      exact ⟨(1, 3), left_mem_segment ℝ _ _, 1, 0, by norm_num, le_rfl, by norm_num,
        by ext <;> simp⟩
    · refine ⟨_, ⟨b / (b + c), c / (b + c), by positivity, by positivity, by field_simp, rfl⟩,
        a, b + c, ha, h0.le, by linarith, ?_⟩
      ext <;> simp <;> field_simp <;> ring

/-- Drill `dev.geo.between.wall.sea-and-garden/nearest-point`. The point `(2, 2)` of the triangle is
nearer to `(0, 0)` than every other point of it, and `8` is the smallest value of `(2, 2) · y` on the
triangle. Then the reasons: the points of the triangle have `x + y ≥ 4`, with equality exactly on the
side between `(3, 1)` and `(1, 3)`; `(2, 2)` is on this side and is the nearest point of the line
`x + y = 4`; `8` is the square of its length; and each line `2x + 2y = c` with `0 < c < 8` has
`(0, 0)` on one open side and the triangle on the other. -/
theorem nearest_point :
    (((2, 2) : ℝ × ℝ) ∈ triangle ∧
      ∀ y ∈ triangle, y ≠ (2, 2) → (2 : ℝ) ^ 2 + 2 ^ 2 < y.1 ^ 2 + y.2 ^ 2) ∧
    IsLeast ((fun y => dot (2, 2) y) '' triangle) 8 ∧
    (∀ y ∈ triangle, 4 ≤ y.1 + y.2 ∧
      (y.1 + y.2 = 4 ↔ y ∈ segment ℝ ((3, 1) : ℝ × ℝ) (1, 3))) ∧
    ((2, 2) : ℝ × ℝ) ∈ segment ℝ ((3, 1) : ℝ × ℝ) (1, 3) ∧
    (∀ y : ℝ × ℝ, y.1 + y.2 = 4 → y ≠ (2, 2) → (2 : ℝ) ^ 2 + 2 ^ 2 < y.1 ^ 2 + y.2 ^ 2) ∧
    (∀ y : ℝ × ℝ, dot (2, 2) y = 2 * (y.1 + y.2)) ∧ (8 : ℝ) = 2 ^ 2 + 2 ^ 2 ∧
    ∀ c : ℝ, 0 < c → c < 8 → dot (2, 2) (0, 0) < c ∧ ∀ y ∈ triangle, c < dot (2, 2) y := by
  have sum : ∀ y ∈ triangle, 4 ≤ y.1 + y.2 := by
    intro y hy
    obtain ⟨a, b, c, ha, hb, hc, h, rfl⟩ := (mem_triangle y).mp hy
    simp only
    linarith
  have near : ∀ y : ℝ × ℝ, 4 ≤ y.1 + y.2 → y ≠ (2, 2) →
      (2 : ℝ) ^ 2 + 2 ^ 2 < y.1 ^ 2 + y.2 ^ 2 := by
    intro y hy hne
    by_contra hle
    have h1 : (y.1 - 2) ^ 2 + (y.2 - 2) ^ 2 ≤ 0 := by nlinarith
    have e1 : y.1 - 2 = 0 := by nlinarith [sq_nonneg (y.1 - 2), sq_nonneg (y.2 - 2)]
    have e2 : y.2 - 2 = 0 := by nlinarith [sq_nonneg (y.1 - 2), sq_nonneg (y.2 - 2)]
    exact hne (Prod.ext (by simpa using by linarith) (by simpa using by linarith))
  have mem : ((2, 2) : ℝ × ℝ) ∈ triangle :=
    (mem_triangle _).mpr ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num,
      by ext <;> norm_num⟩
  have d : ∀ y : ℝ × ℝ, dot (2, 2) y = 2 * (y.1 + y.2) := fun y => by simp only [dot]; ring
  refine ⟨⟨mem, fun y hy => near y (sum y hy)⟩, ⟨⟨(2, 2), mem, by norm_num [dot]⟩, ?_⟩,
    fun y hy => ⟨sum y hy, ?_, ?_⟩, ?_, fun y hy => near y hy.ge, d, by norm_num,
    fun c h0 h8 => ⟨by simpa [dot] using h0, fun y hy => ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    have := sum y hy
    simp only [d]
    linarith
  · intro h
    obtain ⟨a, b, c, ha, hb, hc, h1, rfl⟩ := (mem_triangle y).mp hy
    simp only at h
    obtain rfl : c = 0 := by linarith
    exact ⟨a, b, ha, hb, by linarith, by ext <;> simp <;> ring⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp
    linarith
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  · have := sum y hy
    rw [d]
    linarith

/-! ### Is there room? -/

/-- There is a line `a x + b y = c` that touches neither `A` nor `B` and has `A` on one side and `B`
on the other. (If `A` is on the side `>`, change the signs of `a`, `b` and `c`.) -/
def HasLine (A B : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ p ∈ A, a * p.1 + b * p.2 < c) ∧ ∀ p ∈ B, c < a * p.1 + b * p.2

/-- The two sets are closed and convex and have no common point. -/
def Allowed (A B : Set (ℝ × ℝ)) : Prop :=
  (IsClosed A ∧ Convex ℝ A) ∧ (IsClosed B ∧ Convex ℝ B) ∧ Disjoint A B

/-- If neither set is empty and one of them is bounded, there is always such a line. -/
theorem hasLine_of_bounded {A B : Set (ℝ × ℝ)} (h : Allowed A B) (hA : A.Nonempty)
    (hB : B.Nonempty) (hb : Bornology.IsBounded A ∨ Bornology.IsBounded B) : HasLine A B := by
  obtain ⟨⟨cA, vA⟩, ⟨cB, vB⟩, dis⟩ := h
  have key : ∃ (f : StrongDual ℝ (ℝ × ℝ)) (u v : ℝ),
      (∀ a ∈ A, f a < u) ∧ u < v ∧ ∀ b ∈ B, v < f b := by
    rcases hb with hb | hb
    · exact geometric_hahn_banach_compact_closed vA (Metric.isCompact_of_isClosed_isBounded cA hb)
        vB cB dis
    · exact geometric_hahn_banach_closed_compact vA cA vB
        (Metric.isCompact_of_isClosed_isBounded cB hb) dis
  obtain ⟨f, u, v, h1, huv, h2⟩ := key
  have e : ∀ p : ℝ × ℝ, f p = f (1, 0) * p.1 + f (0, 1) * p.2 := by
    intro p
    have : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  refine ⟨f (1, 0), f (0, 1), u, ?_, fun p hp => e p ▸ h1 p hp,
    fun p hp => e p ▸ huv.trans (h2 p hp)⟩
  by_contra hne
  push Not at hne
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have ha := h1 a ha
  have hb := h2 b hb
  rw [e, hne.1, hne.2] at ha hb
  linarith

/-- The points with `a x + b y ≤ c` form a closed convex set. -/
theorem side_closed_convex (a b c : ℝ) :
    IsClosed {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ c} ∧
      Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ c} := by
  refine ⟨isClosed_le (by fun_prop) continuous_const, ?_⟩
  intro p hp q hq s t hs ht hst
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  obtain rfl : s = 1 - t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hp hs, mul_le_mul_of_nonneg_left hq ht]

/-- A line is a closed convex set. -/
theorem line_closed_convex (a b c : ℝ) :
    IsClosed {p : ℝ × ℝ | a * p.1 + b * p.2 = c} ∧
      Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 = c} := by
  have e : {p : ℝ × ℝ | a * p.1 + b * p.2 = c} =
      {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ c} ∩ {p : ℝ × ℝ | -a * p.1 + -b * p.2 ≤ -c} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h; constructor <;> linarith
    · rintro ⟨h1, h2⟩; linarith
  rw [e]
  exact ⟨(side_closed_convex a b c).1.inter (side_closed_convex (-a) (-b) (-c)).1,
    (side_closed_convex a b c).2.inter (side_closed_convex (-a) (-b) (-c)).2⟩

/-- A line is not empty. -/
theorem line_nonempty {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    ∃ p : ℝ × ℝ, a * p.1 + b * p.2 = c := by
  rcases h with h | h
  · exact ⟨(c / a, 0), by simp; field_simp⟩
  · exact ⟨(0, c / b), by simp; field_simp⟩

/-- A disc with its border is closed. -/
theorem disc_closed (m n r : ℝ) :
    IsClosed {p : ℝ × ℝ | (p.1 - m) ^ 2 + (p.2 - n) ^ 2 ≤ r} :=
  isClosed_le (by fun_prop) continuous_const

/-- A disc is bounded. -/
theorem disc_bounded (m n r : ℝ) :
    Bornology.IsBounded {p : ℝ × ℝ | (p.1 - m) ^ 2 + (p.2 - n) ^ 2 ≤ r ^ 2} := by
  refine (Metric.isBounded_closedBall (x := ((m, n) : ℝ × ℝ)) (r := |r|)).subset fun p hp => ?_
  simp only [mem_ofPred_eq] at hp
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (sq_le_sq.mp (by nlinarith [sq_nonneg (p.2 - n)]))
    (sq_le_sq.mp (by nlinarith [sq_nonneg (p.1 - m)]))

/-- The points with `y ≥ e ^ x`. -/
def aboveExp : Set (ℝ × ℝ) := {p | Real.exp p.1 ≤ p.2}

/-- The points with `x > 0` and `x y ≥ 1`. -/
def branch : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 1 ≤ p.1 * p.2}

theorem exp_allowed : Allowed {p | p.2 = 0} aboveExp := by
  refine ⟨by simpa using line_closed_convex 0 1 0,
    ⟨isClosed_le (by fun_prop) continuous_snd, ?_⟩, ?_⟩
  · have h := convexOn_exp.convex_epigraph
    simpa [aboveExp] using h
  · rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_ofPred_eq, aboveExp] at hp hq
    linarith [Real.exp_pos p.1]

theorem branch_allowed : Allowed {p | p.1 ≤ 0} branch := by
  refine ⟨by simpa using side_closed_convex 1 0 0, ⟨?_, ?_⟩, ?_⟩
  · have e : branch = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 1 ≤ p.1 * p.2} := by
      ext p
      simp only [branch, mem_ofPred_eq, mem_inter_iff]
      refine ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 fun e => ?_, h.2⟩⟩
      have := h.2
      rw [← e] at this
      norm_num at this
    rw [e]
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const (by fun_prop))
  · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ s t hs ht hst
    have pos : 0 < s * p.1 + t * q.1 := by
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        simpa using hq
      · nlinarith [mul_pos hs hp, mul_nonneg ht hq.le]
    refine ⟨by simpa using pos, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have cross : 2 ≤ p.1 * q.2 + q.1 * p.2 := by
      have hp2 : 1 / p.1 ≤ p.2 := by rw [div_le_iff₀ hp]; linarith
      have hq2 : 1 / q.1 ≤ q.2 := by rw [div_le_iff₀ hq]; linarith
      have h1 := mul_le_mul_of_nonneg_left hq2 hp.le
      have h2 := mul_le_mul_of_nonneg_left hp2 hq.le
      have h3 : 2 ≤ p.1 * (1 / q.1) + q.1 * (1 / p.1) := by
        have e : p.1 * (1 / q.1) + q.1 * (1 / p.1) - 2 = (p.1 - q.1) ^ 2 / (p.1 * q.1) := by
          field_simp
          ring
        have : 0 ≤ (p.1 - q.1) ^ 2 / (p.1 * q.1) := by positivity
        linarith
      linarith
    obtain rfl : s = 1 - t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hp' (mul_nonneg hs hs),
      mul_le_mul_of_nonneg_left hq' (mul_nonneg ht ht),
      mul_le_mul_of_nonneg_left cross (mul_nonneg hs ht)]
  · rw [Set.disjoint_left]
    intro p hp hq
    exact absurd hq.1 (not_lt.mpr hp)

/-- Drill `dev.geo.between.wall.sea-and-garden/room-for-a-line`. In all five cases the sets are closed
and convex and have no common point. For every disc and every half-plane that do not meet, and for
every point and every line that does not contain it, there is a line as asked, and so there is for the
lines `y = 0` and `y = 1`. In the cases 1 and 3 there is none. Then the reasons: there is always such
a line if neither set is empty and one is bounded; in the second case every line that is not
horizontal meets `y = 0`, every horizontal line at a height `c > 0` meets the other set, and that set
has points at every height `c > 0`; in the fourth case only the line `x = 0` has the sets on its two
sides, even if they may touch it, and it belongs to the first set. -/
theorem room_for_a_line :
    (Allowed {p | p.2 = 0} {p | p.2 = 1} ∧ HasLine {p | p.2 = 0} {p | p.2 = 1}) ∧
    (Allowed {p | p.2 = 0} aboveExp ∧ ¬ HasLine {p | p.2 = 0} aboveExp) ∧
    (∀ m n r a b c : ℝ, 0 < r → (a ≠ 0 ∨ b ≠ 0) →
      Disjoint {p : ℝ × ℝ | (p.1 - m) ^ 2 + (p.2 - n) ^ 2 ≤ r ^ 2} {p | a * p.1 + b * p.2 ≤ c} →
      Allowed {p | (p.1 - m) ^ 2 + (p.2 - n) ^ 2 ≤ r ^ 2} {p | a * p.1 + b * p.2 ≤ c} ∧
      HasLine {p | (p.1 - m) ^ 2 + (p.2 - n) ^ 2 ≤ r ^ 2} {p | a * p.1 + b * p.2 ≤ c}) ∧
    (Allowed {p | p.1 ≤ 0} branch ∧ ¬ HasLine {p | p.1 ≤ 0} branch) ∧
    (∀ (P : ℝ × ℝ) (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) → a * P.1 + b * P.2 ≠ c →
      Allowed {P} {p | a * p.1 + b * p.2 = c} ∧ HasLine {P} {p | a * p.1 + b * p.2 = c}) ∧
    (∀ A B : Set (ℝ × ℝ), Allowed A B → A.Nonempty → B.Nonempty →
      (Bornology.IsBounded A ∨ Bornology.IsBounded B) → HasLine A B) ∧
    ((∀ a b c : ℝ, a ≠ 0 → ∃ p : ℝ × ℝ, p.2 = 0 ∧ a * p.1 + b * p.2 = c) ∧
      ∀ c : ℝ, 0 < c → ∃ p ∈ aboveExp, p.2 = c) ∧
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (∀ p : ℝ × ℝ, p.1 ≤ 0 → a * p.1 + b * p.2 ≤ c) →
      (∀ p ∈ branch, c ≤ a * p.1 + b * p.2) →
      {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = {p | p.1 = 0}) ∧
    {p : ℝ × ℝ | p.1 = 0} ⊆ {p | p.1 ≤ 0} := by
  have meets : ∀ a b c : ℝ, a ≠ 0 → ∃ p : ℝ × ℝ, p.2 = 0 ∧ a * p.1 + b * p.2 = c :=
    fun a b c h => ⟨(c / a, 0), rfl, by simp; field_simp⟩
  have high : ∀ c : ℝ, 0 < c → ∃ p ∈ aboveExp, p.2 = c :=
    fun c hc => ⟨(Real.log c, c), by simp [aboveExp, Real.exp_log hc], rfl⟩
  have only : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      (∀ p : ℝ × ℝ, p.1 ≤ 0 → a * p.1 + b * p.2 ≤ c) →
      (∀ p ∈ branch, c ≤ a * p.1 + b * p.2) →
      {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = {p | p.1 = 0} := by
    intro a b c hab h1 h2
    have hb : b = 0 := by
      by_contra hb
      have := h1 (0, (c + 1) / b) le_rfl
      simp only [mul_zero, zero_add] at this
      rw [mul_div_cancel₀ _ hb] at this
      linarith
    subst hb
    have ha : a ≠ 0 := by simpa using hab
    have hc : 0 ≤ c := by simpa using h1 (0, 0) le_rfl
    have hc0 : c = 0 := by
      by_contra hne
      have hc : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
      have h3 := h2 (1, 1) ⟨by norm_num, by norm_num⟩
      simp only [mul_one, add_zero] at h3
      have ha : 0 < a := hc.trans_le h3
      have h4 := h2 (c / (2 * a), 2 * a / c) ⟨by positivity, by simp only; field_simp; rfl⟩
      have e : a * (c / (2 * a)) = c / 2 := by field_simp
      simp only [zero_mul, add_zero] at h4
      rw [e] at h4
      linarith
    subst hc0
    ext p
    simp [ha]
  refine ⟨⟨⟨by simpa using line_closed_convex 0 1 0, by simpa using line_closed_convex 0 1 1, ?_⟩,
    0, 1, 1 / 2, by simp, ?_, ?_⟩, ⟨exp_allowed, ?_⟩, ?_, ⟨branch_allowed, ?_⟩, ?_,
    fun A B h hA hB hb => hasLine_of_bounded h hA hB hb, ⟨meets, high⟩, only,
    fun p hp => le_of_eq hp⟩
  · rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_ofPred_eq] at hp hq
    linarith
  · intro p hp
    simp only [mem_ofPred_eq] at hp
    rw [hp]; norm_num
  · intro p hp
    simp only [mem_ofPred_eq] at hp
    rw [hp]; norm_num
  · rintro ⟨a, b, c, hab, h1, h2⟩
    have ha : a = 0 := by
      by_contra ha
      obtain ⟨p, hp, e⟩ := meets a b c ha
      exact absurd (h1 p hp) (by rw [e]; exact lt_irrefl _)
    subst ha
    have hc : 0 < c := by simpa using h1 (0, 0) rfl
    have h3 : c < b := by simpa using h2 (0, 1) (by simp [aboveExp])
    obtain ⟨p, hp, e⟩ := high (c / b) (div_pos hc (hc.trans h3))
    have h4 := h2 p hp
    rw [e, mul_div_cancel₀ _ (hc.trans h3).ne'] at h4
    simp at h4
  · intro m n r a b c hr hab dis
    have al : Allowed {p : ℝ × ℝ | (p.1 - m) ^ 2 + (p.2 - n) ^ 2 ≤ r ^ 2}
        {p | a * p.1 + b * p.2 ≤ c} :=
      ⟨⟨disc_closed m n _, disc_convex m n _⟩, side_closed_convex a b c, dis⟩
    obtain ⟨p, hp⟩ := line_nonempty hab c
    exact ⟨al, hasLine_of_bounded al ⟨(m, n), by simp; positivity⟩ ⟨p, hp.le⟩
      (Or.inl (disc_bounded m n r))⟩
  · rintro ⟨a, b, c, hab, h1, h2⟩
    have e := only a b c hab (fun p hp => (h1 p hp).le) (fun p hp => (h2 p hp).le)
    have h0 : ((0, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | a * p.1 + b * p.2 = c} := by rw [e]; rfl
    exact absurd (h1 (0, 0) (le_refl (0 : ℝ))) (by rw [h0]; exact lt_irrefl _)
  · intro P a b c hab hP
    have al : Allowed {P} {p | a * p.1 + b * p.2 = c} :=
      ⟨⟨isClosed_singleton, convex_singleton _⟩, line_closed_convex a b c,
        Set.disjoint_singleton_left.mpr hP⟩
    obtain ⟨p, hp⟩ := line_nonempty hab c
    exact ⟨al, hasLine_of_bounded al (singleton_nonempty _) ⟨p, hp⟩
      (Or.inl Bornology.isBounded_singleton)⟩

/-- Drill `dev.geo.between.wall.sea-and-garden/red-and-blue`. There is no line with the three red
points on one open side and the two blue points on the other. Then the reasons: `(1, 1)` is the
average of the red points with the weights `1/2`, `1/4` and `1/4`, the open sides of every line are
convex, and an open side that contains the three red points contains `(1, 1)`. -/
theorem red_and_blue :
    ¬ HasLine {(0, 0), (4, 0), (0, 4)} {(1, 1), (5, 5)} ∧
    ¬ HasLine {(1, 1), (5, 5)} {(0, 0), (4, 0), (0, 4)} ∧
    ((1 / 2 : ℝ) • ((0, 0) : ℝ × ℝ) + (1 / 4 : ℝ) • ((4, 0) : ℝ × ℝ) +
      (1 / 4 : ℝ) • ((0, 4) : ℝ × ℝ) = (1, 1) ∧ (1 / 2 + 1 / 4 + 1 / 4 : ℝ) = 1) ∧
    (∀ a b c : ℝ, Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 < c} ∧
      Convex ℝ {p : ℝ × ℝ | c < a * p.1 + b * p.2}) ∧
    ∀ C : Set (ℝ × ℝ), Convex ℝ C → (0, 0) ∈ C → (4, 0) ∈ C → (0, 4) ∈ C → (1, 1) ∈ C := by
  have lt : ∀ a b c : ℝ, Convex ℝ {p : ℝ × ℝ | a * p.1 + b * p.2 < c} := by
    intro a b c p hp q hq s t hs ht hst
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simpa using hq
    · obtain rfl : t = 1 - s := by linarith
      nlinarith [mul_lt_mul_of_pos_left hp hs, mul_le_mul_of_nonneg_left hq.le ht]
  have hull : ∀ C : Set (ℝ × ℝ), Convex ℝ C → (0, 0) ∈ C → (4, 0) ∈ C → (0, 4) ∈ C →
      (1, 1) ∈ C := by
    intro C hC h0 h1 h2
    have h3 : ((2, 2) : ℝ × ℝ) ∈ C := by
      have := hC h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      convert this using 1
      ext <;> norm_num
    have := hC h0 h3 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    ext <;> norm_num
  have gt : ∀ a b c : ℝ, Convex ℝ {p : ℝ × ℝ | c < a * p.1 + b * p.2} := by
    intro a b c
    convert lt (-a) (-b) (-c) using 3
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ⟨by ext <;> norm_num, by norm_num⟩, fun a b c => ⟨lt a b c, gt a b c⟩, hull⟩
  · rintro ⟨a, b, c, -, h1, h2⟩
    exact lt_asymm (h2 (1, 1) (by simp))
      (hull _ (lt a b c) (h1 (0, 0) (by simp)) (h1 (4, 0) (by simp)) (h1 (0, 4) (by simp)))
  · rintro ⟨a, b, c, -, h1, h2⟩
    exact lt_asymm (h1 (1, 1) (by simp))
      (hull _ (gt a b c) (h2 (0, 0) (by simp)) (h2 (4, 0) (by simp)) (h2 (0, 4) (by simp)))

end Arche.Drills.Items.SeaAndGarden
