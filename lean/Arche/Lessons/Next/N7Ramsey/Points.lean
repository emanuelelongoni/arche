import Arche.Lessons.Ramsey.HappyEnding

/-! Points in the plane: eight points without a convex pentagon, and the number of convex
quadrilaterals. `HappyEnding.Position S` says that no point of `S` lies in the convex hull of the
others, that is, that `S` is in convex position. -/

namespace Arche.Lessons.Next.N7Ramsey.Points
open Finset Ramsey.HappyEnding
open scoped Classical

/-- No three different points of `S` lie on a line. -/
def NoThree (S : Finset Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ ({x, y, z} : Set Plane)

/-- Twice the signed area of a triangle. -/
def area (x y z : Plane) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

lemma collinear_iff {x y z : Plane} (ne : x ≠ y) :
    Collinear ℝ ({x, y, z} : Set Plane) ↔ area x y z = 0 := by
  rw [collinear_iff_of_mem (p₀ := x) (by simp)]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨r, rfl⟩ := h y (by simp)
    obtain ⟨t, rfl⟩ := h z (by simp)
    simp [area]
    ring
  · intro h
    refine ⟨y - x, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    unfold area at h
    by_cases h0 : y 0 - x 0 = 0
    · have h1 : y 1 - x 1 ≠ 0 := by
        intro h1
        apply ne
        funext i
        fin_cases i
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp h1).symm
      refine ⟨(p 1 - x 1) / (y 1 - x 1), ?_⟩
      have p0 : p 0 = x 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h1)
      funext i
      fin_cases i
      · simp [h0, p0]
      · simp [div_mul_cancel₀ _ h1]
    · refine ⟨(p 0 - x 0) / (y 0 - x 0), ?_⟩
      funext i
      fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp
        field_simp
        linarith

/-- The form in which the certified theorem on five points states the hypothesis. -/
lemma NoThree.general {S : Finset Plane} (h : NoThree S) : General S := by
  intro x hx y hy ne
  let f : Plane →ₗ[ℝ] ℝ := (y 0 - x 0) • LinearMap.proj 1 - (y 1 - x 1) • LinearMap.proj 0
  have val (p) : f p = (y 0 - x 0) * p 1 - (y 1 - x 1) * p 0 := by simp [f]
  refine ⟨f, by rw [val, val]; ring, fun z hz zx zy e => ?_⟩
  apply h x hx y hy z hz ne zx.symm zy.symm
  rw [collinear_iff ne, area]
  rw [val, val] at e
  linarith

/-- A point of a triangle, by its weights. -/
lemma in_triangle {p a b c : Plane} (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (one : u + v + w = 1) (e0 : u * a 0 + v * b 0 + w * c 0 = p 0)
    (e1 : u * a 1 + v * b 1 + w * c 1 = p 1) :
    p ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  have cv := convex_convexHull ℝ ({a, b, c} : Set Plane)
  have mem := cv.sum_mem (t := univ) (w := ![u, v, w]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> assumption) (by simp [Fin.sum_univ_three, one])
    (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
  convert mem using 1
  funext i
  fin_cases i
  · simp [Fin.sum_univ_three, ← e0]
  · simp [Fin.sum_univ_three, ← e1]

/-- A set in convex position does not contain a triangle and a further point in it. -/
lemma Position.no {T : Finset Plane} (h : Position T) {p a b c : Plane}
    (tri : p ∈ convexHull ℝ ({a, b, c} : Set Plane)) (pa : a ≠ p) (pb : b ≠ p) (pc : c ≠ p) :
    ¬ (p ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T) := by
  rintro ⟨hp, ha, hb, hc⟩
  refine h p hp (convexHull_mono ?_ tri)
  rintro q (rfl | rfl | rfl)
  exacts [⟨ha, pa⟩, ⟨hb, pb⟩, ⟨hc, pc⟩]

/-! ## Eight points

`(false, i)` is the inner point and `(true, i)` the outer point after `i` quarter turns. -/

/-- The quarter turn `(x, y) ↦ (-y, x)`. -/
def turn : Plane →ₗ[ℝ] Plane := LinearMap.pi ![-LinearMap.proj 1, LinearMap.proj 0]

lemma turn_apply (p : Plane) : turn p = ![-p 1, p 0] := by
  funext i
  fin_cases i <;> simp [turn]

abbrev Name := Bool × Fin 4

/-- The coordinates, as whole numbers. -/
def coord : Name → ℤ × ℤ
  | (false, i) => ![(1, 0), (0, 1), (-1, 0), (0, -1)] i
  | (true, i) => ![(3, -1), (1, 3), (-3, 1), (-1, -3)] i

noncomputable def pt (a : Name) : Plane := ![((coord a).1 : ℝ), ((coord a).2 : ℝ)]

/-- The name of the point after `r` quarter turns. -/
def rot (r : Fin 4) (a : Name) : Name := (a.1, a.2 + r)

lemma pt_inj : Function.Injective pt := by
  intro a b e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have : ∀ a b : Name, coord a = coord b → a = b := by decide
  exact this a b (Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1))

/-- A quarter turn carries each of the two sets to itself. -/
lemma turn_pt (a : Name) : turn (pt a) = pt (rot 1 a) := by
  have h : ∀ a : Name, coord (rot 1 a) = (-(coord a).2, (coord a).1) := by decide
  rw [turn_apply, pt, pt, h a]
  simp

noncomputable def eight : Finset Plane := univ.image pt

/-- The point `a` lies in the triangle of `b`, `c`, `d`. -/
def In (a b c d : Name) : Prop := pt a ∈ convexHull ℝ ({pt b, pt c, pt d} : Set Plane)

lemma In.turned {a b c d : Name} (h : In a b c d) (r : Fin 4) :
    In (rot r a) (rot r b) (rot r c) (rot r d) := by
  have once {a b c d : Name} (h : In a b c d) : In (rot 1 a) (rot 1 b) (rot 1 c) (rot 1 d) := by
    have h' := Set.mem_image_of_mem turn h
    rw [turn.isLinear.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton] at h'
    simp only [turn_pt] at h'
    exact h'
  have add (r s : Fin 4) (a : Name) : rot s (rot r a) = rot (r + s) a :=
    Prod.ext rfl (add_assoc ..)
  have zero (a : Name) : rot 0 a = a := Prod.ext rfl (add_zero _)
  have h1 := once h
  have h2 := once h1
  have h3 := once h2
  simp only [add] at h2 h3
  fin_cases r
  · change In (rot 0 a) (rot 0 b) (rot 0 c) (rot 0 d)
    simpa only [zero] using h
  · exact h1
  · exact h2
  · exact h3

/-- (i) `(1,0)` in the triangle `(3,-1)`, `(0,1)`, `(0,-1)`. -/
lemma tri1 : In (false, 0) (true, 0) (false, 1) (false, 3) := by
  apply in_triangle (1/3) (1/2) (1/6) <;> norm_num [pt, coord]

/-- (ii) `(0,-1)` in the triangle `(-1,-3)`, `(1,0)`, `(0,1)`. -/
lemma tri2 : In (false, 3) (true, 3) (false, 0) (false, 1) := by
  apply in_triangle (2/5) (2/5) (1/5) <;> norm_num [pt, coord]

/-- (iii) `(0,1)` in the triangle `(1,3)`, `(-3,1)`, `(0,-1)`. -/
lemma tri3 : In (false, 1) (true, 1) (true, 2) (false, 3) := by
  apply in_triangle (3/7) (1/7) (3/7) <;> norm_num [pt, coord]

/-- `(1,0)` in the triangle of the outer points except `(-3,1)`. -/
lemma tri4 : In (false, 0) (true, 0) (true, 1) (true, 3) := by
  apply in_triangle (3/10) (2/5) (3/10) <;> norm_num [pt, coord]

/-- `(0,-1)` in the same triangle. -/
lemma tri5 : In (false, 3) (true, 0) (true, 1) (true, 3) := by
  apply in_triangle (1/10) (3/10) (3/5) <;> norm_num [pt, coord]

/-- `(0,1)` in the triangle `(1,3)`, `(-1,0)`, `(3,-1)`. -/
lemma tri6 : In (false, 1) (true, 1) (false, 2) (true, 0) := by
  apply in_triangle (5/14) (4/7) (1/14) <;> norm_num [pt, coord]

/-- After some number of quarter turns the four points `a`, `b`, `c`, `d` belong to `U`. -/
abbrev Hit (U : Finset Name) (a b c d : Name) : Prop :=
  ∃ r, rot r a ∈ U ∧ rot r b ∈ U ∧ rot r c ∈ U ∧ rot r d ∈ U

/-- The number of inner points in `U`. -/
abbrev inner (U : Finset Name) : ℕ := (U.filter fun a => a.1 = false).card

/-- One inner point and all outer ones: it lies in the square, already in a triangle of it. -/
lemma one_inner : ∀ U : Finset Name, U.card = 5 → inner U ≤ 1 →
    Hit U (false, 0) (true, 0) (true, 1) (true, 3) := by decide +kernel

lemma four_inner : ∀ U : Finset Name, U.card = 5 → inner U = 4 →
    Hit U (false, 0) (true, 0) (false, 1) (false, 3) := by decide +kernel

lemma three_inner : ∀ U : Finset Name, U.card = 5 → inner U = 3 →
    Hit U (false, 0) (true, 0) (false, 1) (false, 3) ∨
    Hit U (false, 3) (true, 3) (false, 0) (false, 1) ∨
    Hit U (false, 1) (true, 1) (true, 2) (false, 3) := by decide +kernel

lemma two_inner : ∀ U : Finset Name, U.card = 5 → inner U = 2 →
    Hit U (false, 0) (true, 0) (true, 1) (true, 3) ∨
    Hit U (false, 3) (true, 0) (true, 1) (true, 3) ∨
    Hit U (false, 1) (true, 1) (false, 2) (true, 0) := by decide +kernel

/-- No three of the eight points lie on a line. -/
lemma eight_noThree : NoThree eight := by
  have table : ∀ a b c : Name, a ≠ b → a ≠ c → b ≠ c →
      ((coord b).1 - (coord a).1) * ((coord c).2 - (coord a).2) -
        ((coord b).2 - (coord a).2) * ((coord c).1 - (coord a).1) ≠ 0 := by decide +kernel
  intro x hx y hy z hz xy xz yz
  obtain ⟨a, -, rfl⟩ := mem_image.mp hx
  obtain ⟨b, -, rfl⟩ := mem_image.mp hy
  obtain ⟨c, -, rfl⟩ := mem_image.mp hz
  rw [collinear_iff xy]
  have h := table a b c (fun e => xy (congrArg pt e)) (fun e => xz (congrArg pt e))
    (fun e => yz (congrArg pt e))
  simp only [area, pt, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact_mod_cast h

/-- No five of the points are in convex position. -/
lemma no_pentagon (T : Finset Plane) (sub : T ⊆ eight) (five : T.card = 5) : ¬ Position T := by
  intro pos
  obtain ⟨U, -, rfl⟩ := subset_image_iff.mp sub
  rw [card_image_of_injective _ pt_inj] at five
  have no {a b c d : Name} (h : In a b c d) (ne : b ≠ a ∧ c ≠ a ∧ d ≠ a) : ¬ Hit U a b c d := by
    rintro ⟨r, ha, hb, hc, hd⟩
    have inj : Function.Injective (rot r) := fun x y e =>
      Prod.ext (congrArg Prod.fst e :) (add_right_cancel (congrArg Prod.snd e :))
    have d {x y : Name} (h : x ≠ y) : pt (rot r x) ≠ pt (rot r y) :=
      fun e => h (inj (pt_inj e))
    exact Position.no pos (h.turned r) (d ne.1) (d ne.2.1) (d ne.2.2)
      ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, mem_image_of_mem _ hc, mem_image_of_mem _ hd⟩
  have n1 := no tri1 (by decide)
  have n4 := no tri4 (by decide)
  have cap : inner U ≤ 4 := by
    have : (univ.filter fun a : Name => a.1 = false).card = 4 := by decide
    exact this ▸ card_le_card (filter_subset_filter _ (subset_univ U))
  rcases (by omega : inner U ≤ 1 ∨ inner U = 4 ∨ inner U = 3 ∨ inner U = 2) with h | h | h | h
  · exact n4 (one_inner U five h)
  · exact n1 (four_inner U five h)
  · rcases three_inner U five h with h | h | h
    exacts [n1 h, no tri2 (by decide) h, no tri3 (by decide) h]
  · rcases two_inner U five h with h | h | h
    exacts [n4 h, no tri5 (by decide) h, no tri6 (by decide) h]

/-- **comb.disorder.eg-eight-points.** -/
theorem eight_points :
    ((eight : Set Plane) = {![1, 0], ![0, 1], ![-1, 0], ![0, -1],
      ![3, -1], ![1, 3], ![-3, 1], ![-1, -3]}) ∧ eight.card = 8 ∧
    (turn '' (pt '' {a | a.1 = false}) = pt '' {a | a.1 = false} ∧
      turn '' (pt '' {a | a.1 = true}) = pt '' {a | a.1 = true}) ∧
    NoThree eight ∧ ∀ T ⊆ eight, T.card = 5 → ¬ Position T := by
  have orbit (b : Bool) : turn '' (pt '' {a | a.1 = b}) = pt '' {a | a.1 = b} := by
    ext p
    constructor
    · rintro ⟨_, ⟨a, h, rfl⟩, rfl⟩
      exact ⟨rot 1 a, h, (turn_pt a).symm⟩
    · rintro ⟨a, h, rfl⟩
      refine ⟨_, ⟨rot 3 a, h, rfl⟩, ?_⟩
      rw [turn_pt]
      exact congrArg pt (Prod.ext rfl (show a.2 + 3 + 1 = a.2 by rw [add_assoc]; exact add_zero _))
  refine ⟨?_, (card_image_of_injective _ pt_inj).trans (by decide), ⟨orbit _, orbit _⟩,
    eight_noThree, no_pentagon⟩
  ext p
  simp only [eight, coe_image, coe_univ, Set.image_univ, Set.mem_range, Prod.exists, Bool.exists_bool,
    Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [pt, coord, eq_comm, or_assoc]

/-! ## Convex quadrilaterals -/

/-- The sets of four points of `S` in convex position. -/
noncomputable def quads (S : Finset Plane) : Finset (Finset Plane) :=
  (S.powersetCard 4).filter Position

lemma count_pairs (A B : Finset (Finset Plane)) :
    ∑ F ∈ A, (B.filter fun T => T ⊆ F).card = ∑ T ∈ B, (A.filter fun F => T ⊆ F).card := by
  simp only [card_filter]
  exact sum_comm

/-- Step 1: count the pairs of a set of five and a set of four in convex position in it. -/
lemma many_quads {S : Finset Plane} (hn : 5 ≤ S.card) (g : NoThree S) :
    S.card.choose 4 ≤ 5 * (quads S).card := by
  have low : ∀ F ∈ S.powersetCard 5, 1 ≤ ((quads S).filter fun T => T ⊆ F).card := by
    intro F hF
    obtain ⟨sub, five⟩ := mem_powersetCard.mp hF
    obtain ⟨T, TF, four, pos⟩ := both.1 F (g.general.sub sub) five
    exact card_pos.mpr ⟨T, by simp [quads, mem_powersetCard, TF, TF.trans sub, four, pos]⟩
  have high : ∀ T ∈ quads S, ((S.powersetCard 5).filter fun F => T ⊆ F).card = S.card - 4 := by
    intro T hT
    obtain ⟨sub, four⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
    -- the sets of five that contain `T` arise by one further point
    rw [← four, ← card_sdiff_of_subset sub]
    symm
    refine card_bij (fun x _ => insert x T) (fun x hx => ?_) (fun x hx y hy e => ?_)
      (fun F hF => ?_)
    · obtain ⟨xS, xT⟩ := mem_sdiff.mp hx
      simp [mem_powersetCard, insert_subset_iff, xS, sub, card_insert_of_notMem xT, four]
    · have : x ∈ insert y T := by
        have := mem_insert_self x T
        rwa [show insert x T = insert y T from e] at this
      exact (mem_insert.mp this).resolve_right (mem_sdiff.mp hx).2
    · obtain ⟨h, TF⟩ := mem_filter.mp hF
      obtain ⟨FS, five⟩ := mem_powersetCard.mp h
      obtain ⟨x, hx⟩ := card_eq_one.mp
        (show (F \ T).card = 1 by rw [card_sdiff_of_subset TF, five, four])
      have xm : x ∈ F \ T := by rw [hx]; exact mem_singleton_self x
      refine ⟨x, mem_sdiff.mpr ⟨FS (mem_sdiff.mp xm).1, (mem_sdiff.mp xm).2⟩, ?_⟩
      rw [insert_eq, ← hx, sdiff_union_of_subset TF]
  have count : S.card.choose 5 ≤ (quads S).card * (S.card - 4) := by
    calc
      _ = ∑ _F ∈ S.powersetCard 5, 1 := by rw [sum_const, smul_eq_mul, mul_one, card_powersetCard]
      _ ≤ ∑ F ∈ S.powersetCard 5, ((quads S).filter fun T => T ⊆ F).card := sum_le_sum low
      _ = ∑ T ∈ quads S, ((S.powersetCard 5).filter fun F => T ⊆ F).card :=
        count_pairs _ _
      _ = _ := by rw [sum_congr rfl high, sum_const, smul_eq_mul]
  have pascal : S.card.choose 5 * 5 = S.card.choose 4 * (S.card - 4) :=
    Nat.choose_succ_right_eq _ 4
  refine Nat.le_of_mul_le_mul_right (c := S.card - 4) ?_ (by omega)
  rw [← pascal]
  calc
    _ ≤ (quads S).card * (S.card - 4) * 5 := Nat.mul_le_mul_right 5 count
    _ = _ := by ring

/-- The five points of part (b). -/
def spot : Fin 5 → ℤ × ℤ := ![(0, 0), (6, 0), (0, 6), (1, 2), (2, 1)]

noncomputable def sp (i : Fin 5) : Plane := ![((spot i).1 : ℝ), ((spot i).2 : ℝ)]

lemma sp_inj : Function.Injective sp := by
  intro a b e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  simp only [sp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have : ∀ a b : Fin 5, spot a = spot b → a = b := by decide
  exact this a b (Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1))

noncomputable def five : Finset Plane := univ.image sp

lemma five_noThree : NoThree five := by
  have table : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      ((spot b).1 - (spot a).1) * ((spot c).2 - (spot a).2) -
        ((spot b).2 - (spot a).2) * ((spot c).1 - (spot a).1) ≠ 0 := by decide +kernel
  intro x hx y hy z hz xy xz yz
  obtain ⟨a, -, rfl⟩ := mem_image.mp hx
  obtain ⟨b, -, rfl⟩ := mem_image.mp hy
  obtain ⟨c, -, rfl⟩ := mem_image.mp hz
  rw [collinear_iff xy]
  have h := table a b c (fun e => xy (congrArg sp e)) (fun e => xz (congrArg sp e))
    (fun e => yz (congrArg sp e))
  simp only [area, sp, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact_mod_cast h

/-- A point where a linear function is smaller than at all points of `A` is outside the hull. -/
lemma outside_of_lt {A : Set Plane} {p : Plane} (u v : ℝ)
    (h : ∀ q ∈ A, u * p 0 + v * p 1 < u * q 0 + v * q 1) : p ∉ convexHull ℝ A := by
  let f : Plane →ₗ[ℝ] ℝ := u • LinearMap.proj 0 + v • LinearMap.proj 1
  have val (q) : f q = u * q 0 + v * q 1 := by simp [f]
  intro mem
  have : f p < f p := convexHull_min (fun q hq => by
    show f p < f q
    rw [val, val]; exact h q hq) (convex_halfSpace_gt f.isLinear (f p)) mem
  exact lt_irrefl _ this

/-- The four sets without one of the points `1`, …, `4` are excluded. -/
lemma without (U : Finset (Fin 5)) (h : U.card = 4) (h1 : ¬ (3 ∈ U ∧ 0 ∈ U ∧ 1 ∈ U ∧ 2 ∈ U))
    (h2 : ¬ (4 ∈ U ∧ 0 ∈ U ∧ 1 ∈ U ∧ 2 ∈ U)) (h3 : ¬ (3 ∈ U ∧ 0 ∈ U ∧ 2 ∈ U ∧ 4 ∈ U))
    (h4 : ¬ (4 ∈ U ∧ 0 ∈ U ∧ 1 ∈ U ∧ 3 ∈ U)) : U = {1, 2, 3, 4} := by
  obtain ⟨x, hx⟩ := card_eq_one.mp (show Uᶜ.card = 1 by rw [card_compl, h]; rfl)
  obtain rfl : U = {x}ᶜ := by rw [← hx, compl_compl]
  have : x = 0 := by
    fin_cases x
    · rfl
    · exact (h3 (by simp)).elim
    · exact (h4 (by simp)).elim
    · exact (h2 (by simp)).elim
    · exact (h1 (by simp)).elim
  subst this
  ext i
  fin_cases i <;> simp

/-- Step 2: exactly the set without `(0,0)` is in convex position. -/
lemma quad_iff (U : Finset (Fin 5)) (h : U.card = 4) :
    Position (U.image sp) ↔ U = {1, 2, 3, 4} := by
  constructor
  · intro pos
    have no {p a b c : Fin 5} (tri : sp p ∈ convexHull ℝ ({sp a, sp b, sp c} : Set Plane))
        (ne : a ≠ p ∧ b ≠ p ∧ c ≠ p) : ¬ (p ∈ U ∧ a ∈ U ∧ b ∈ U ∧ c ∈ U) := fun m =>
      Position.no pos tri (sp_inj.ne ne.1) (sp_inj.ne ne.2.1) (sp_inj.ne ne.2.2)
        ⟨mem_image_of_mem _ m.1, mem_image_of_mem _ m.2.1, mem_image_of_mem _ m.2.2.1,
          mem_image_of_mem _ m.2.2.2⟩
    -- one of the two inner points is left out
    have h1 := no (p := 3) (a := 0) (b := 1) (c := 2)
      (by apply in_triangle (1/2) (1/6) (1/3) <;> norm_num [sp, spot]) (by decide)
    have h2 := no (p := 4) (a := 0) (b := 1) (c := 2)
      (by apply in_triangle (1/2) (1/3) (1/6) <;> norm_num [sp, spot]) (by decide)
    -- `(6,0)` or `(0,6)` is left out
    have h3 := no (p := 3) (a := 0) (b := 2) (c := 4)
      (by apply in_triangle (1/4) (1/4) (1/2) <;> norm_num [sp, spot]) (by decide)
    have h4 := no (p := 4) (a := 0) (b := 1) (c := 3)
      (by apply in_triangle (1/4) (1/4) (1/2) <;> norm_num [sp, spot]) (by decide)
    exact without U h h1 h2 h3 h4
  · rintro rfl x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have rest (u v : ℝ) (lt : ∀ j ∈ ({1, 2, 3, 4} : Finset (Fin 5)), j ≠ i →
        u * sp i 0 + v * sp i 1 < u * sp j 0 + v * sp j 1) :
        sp i ∉ convexHull ℝ ((({1, 2, 3, 4} : Finset (Fin 5)).image sp : Set Plane) \ {sp i}) := by
      apply outside_of_lt u v
      rintro q ⟨hq, ne⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hq)
      exact lt j hj fun e => ne (congrArg sp e)
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · apply rest (-1) 0
      intro j hj ne
      fin_cases j <;> simp at hj ne <;> norm_num [sp, spot]
    · apply rest 0 (-1)
      intro j hj ne
      fin_cases j <;> simp at hj ne <;> norm_num [sp, spot]
    · apply rest 2 1
      intro j hj ne
      fin_cases j <;> simp at hj ne <;> norm_num [sp, spot]
    · apply rest 1 2
      intro j hj ne
      fin_cases j <;> simp at hj ne <;> norm_num [sp, spot]

/-- **x.comb.disorder.quadrilaterals.solution.** -/
theorem quadrilaterals :
    (∀ S : Finset Plane, 5 ≤ S.card → NoThree S →
      (1 / 5 : ℚ) * S.card.choose 4 ≤ (quads S).card) ∧
    ((five : Set Plane) = {![0, 0], ![6, 0], ![0, 6], ![1, 2], ![2, 1]} ∧ five.card = 5 ∧
      NoThree five ∧ (quads five).card = 1) := by
  refine ⟨fun S hn g => ?_, ?_, (card_image_of_injective _ sp_inj).trans (by simp),
    five_noThree, ?_⟩
  · have h : (S.card.choose 4 : ℚ) ≤ 5 * (quads S).card := by exact_mod_cast many_quads hn g
    linarith
  · ext p
    simp only [five, coe_image, coe_univ, Set.image_univ, Set.mem_range, Fin.exists_fin_succ,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [sp, spot, eq_comm]
  · rw [card_eq_one]
    refine ⟨({1, 2, 3, 4} : Finset (Fin 5)).image sp, ?_⟩
    ext T
    rw [mem_singleton, quads, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨sub, four⟩, pos⟩
      obtain ⟨U, -, rfl⟩ := subset_image_iff.mp sub
      rw [card_image_of_injective _ sp_inj] at four
      rw [(quad_iff U four).mp pos]
    · rintro rfl
      exact ⟨⟨image_subset_image (subset_univ _), (card_image_of_injective _ sp_inj).trans rfl⟩,
        (quad_iff _ rfl).mpr rfl⟩

end Arche.Lessons.Next.N7Ramsey.Points
