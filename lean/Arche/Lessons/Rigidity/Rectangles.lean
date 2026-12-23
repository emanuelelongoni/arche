import Arche.Lessons.Rigidity.Dissection

namespace Arche.Lessons.Rigidity.Rectangles
open Set MeasureTheory Dissection

/-! ### Regions given by inequalities, and simple isometries -/

/-- The points with `a x + b y ≤ c` for all `(a, b, c)` in the list. -/
def region (L : List (ℝ × ℝ × ℝ)) : Set Plane :=
  {x | ∀ t ∈ L, t.1 * x 0 + t.2.1 * x 1 ≤ t.2.2}

/-- The rectangle `[0, a] × [0, b]`. -/
def rect (a b : ℝ) : Set Plane := region [(-1, 0, 0), (1, 0, a), (0, -1, 0), (0, 1, b)]

lemma memRect {a b : ℝ} {x : Plane} :
    x ∈ rect a b ↔ 0 ≤ x 0 ∧ x 0 ≤ a ∧ 0 ≤ x 1 ∧ x 1 ≤ b := by
  simp [rect, region]

lemma innerPair (a b : ℝ) (x : Plane) : inner ℝ !₂[a, b] x = a * x 0 + b * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma pairNe {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : (!₂[a, b] : Plane) ≠ 0 := by
  intro e
  have e0 := congrArg (fun v : Plane => v 0) e
  have e1 := congrArg (fun v : Plane => v 1) e
  simp at e0 e1
  exact h.elim (· e0) (· e1)

lemma regionPiece {L : List (ℝ × ℝ × ℝ)} (ne : ∀ t ∈ L, t.1 ≠ 0 ∨ t.2.1 ≠ 0) (u v : ℝ)
    (i : ∀ t ∈ L, t.1 * u + t.2.1 * v < t.2.2) (M : ℝ)
    (b : ∀ x ∈ region L, |x 0| ≤ M ∧ |x 1| ≤ M) : IsPiece (region L) := by
  let F : Set (Set Plane) := (fun t : ℝ × ℝ × ℝ => half !₂[t.1, t.2.1] t.2.2) '' {t | t ∈ L}
  have fin : F.Finite := L.finite_toSet.image _
  have eq : region L = ⋂₀ F := by
    ext x; simp [F, region, half, innerPair]
  refine ⟨?_, ⟨!₂[u, v], ?_⟩, F, fin, ?_, eq⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨M + M, fun x hx => ?_⟩
    obtain ⟨h0, h1⟩ := b x hx
    have : ‖x‖ ≤ |x 0| + |x 1| := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    linarith
  · rw [eq, interiorPiece fin]
    simp only [F, mem_iInter]
    rintro _ ⟨t, ht, rfl⟩
    rw [interiorHalf (pairNe (ne t ht))]
    simpa [innerPair] using i t ht
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, _, pairNe (ne t ht), rfl⟩

/-- Two sets on different sides of a line do not overlap. -/
lemma apart {P Q : Set Plane} (a b c : ℝ) (ne : a ≠ 0 ∨ b ≠ 0)
    (hP : ∀ x ∈ P, a * x 0 + b * x 1 ≤ c) (hQ : ∀ x ∈ Q, c ≤ a * x 0 + b * x 1) :
    NonOverlap P Q := by
  have n := pairNe ne
  refine NonOverlap.mono (P := half !₂[a, b] c) (Q := half (-!₂[a, b]) (-c)) ?_
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [NonOverlap, interiorHalf n, interiorHalf (neg_ne_zero.mpr n), disjoint_left]
    intro x h1 h2
    simp only [mem_ofPred_eq, inner_neg_left] at h1 h2
    linarith
  · simpa only [half, mem_ofPred_eq, innerPair] using hP x hx
  · simpa only [half, mem_ofPred_eq, inner_neg_left, innerPair, neg_le_neg_iff] using hQ x hx

/-- The translation by `(u, v)`. -/
noncomputable def shift (u v : ℝ) : Plane ≃ᵢ Plane := IsometryEquiv.addRight !₂[u, v]

/-- The half-turn about `(u, v)`. -/
noncomputable def halfTurn (u v : ℝ) : Plane ≃ᵢ Plane := IsometryEquiv.subLeft !₂[2 * u, 2 * v]

lemma memShift {u v : ℝ} {L : List (ℝ × ℝ × ℝ)} {y : Plane} : y ∈ shift u v '' region L ↔
    ∀ t ∈ L, t.1 * (y 0 - u) + t.2.1 * (y 1 - v) ≤ t.2.2 := by
  rw [← IsometryEquiv.preimage_symm]
  simp [shift, region, sub_eq_add_neg]

lemma memTurn {u v : ℝ} {L : List (ℝ × ℝ × ℝ)} {y : Plane} : y ∈ halfTurn u v '' region L ↔
    ∀ t ∈ L, t.1 * (2 * u - y 0) + t.2.1 * (2 * v - y 1) ≤ t.2.2 := by
  rw [← IsometryEquiv.preimage_symm]
  simp [halfTurn, region, sub_eq_add_neg, add_comm]

/-- Checks that a point satisfies each inequality of a list strictly. -/
macro "inner_point" h:(" [" term,* "]")? : tactic => do
  let hs : Lean.TSyntaxArray `term := match h with
    | some h => h.raw[1].getSepArgs.map (⟨·⟩)
    | none => #[]
  `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]; repeat' apply And.intro) <;> nlinarith [$hs,*])

lemma equidecThree {P Q p₁ p₂ p₃ : Set Plane} (g₁ g₂ g₃ : Plane ≃ᵢ Plane)
    (h₁ : IsPiece p₁) (h₂ : IsPiece p₂) (h₃ : IsPiece p₃)
    (n₁₂ : NonOverlap p₁ p₂) (n₁₃ : NonOverlap p₁ p₃) (n₂₃ : NonOverlap p₂ p₃)
    (m₁₂ : NonOverlap (g₁ '' p₁) (g₂ '' p₂)) (m₁₃ : NonOverlap (g₁ '' p₁) (g₃ '' p₃))
    (m₂₃ : NonOverlap (g₂ '' p₂) (g₃ '' p₃))
    (hP : ∀ x, x ∈ P ↔ x ∈ p₁ ∨ x ∈ p₂ ∨ x ∈ p₃)
    (hQ : ∀ x, x ∈ Q ↔ x ∈ g₁ '' p₁ ∨ x ∈ g₂ '' p₂ ∨ x ∈ g₃ '' p₃) : Equidec P Q := by
  refine ⟨3, ![p₁, p₂, p₃], ![g₁, g₂, g₃], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j ij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl ij | assumption | (apply NonOverlap.symm; assumption)
  · ext x; simp [hP, Fin.exists_fin_succ]
  · intro i j ij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl ij | assumption | (apply NonOverlap.symm; assumption)
  · ext x; rw [hQ, mem_iUnion]; simp [Fin.exists_fin_succ]

lemma rectPiece {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsPiece (rect a b) := by
  refine regionPiece (by simp) (a / 2) (b / 2) (by simp; constructor <;> linarith) (a + b)
    fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := memRect.mp hx
  constructor <;> rw [abs_of_nonneg (by assumption)] <;> linarith

lemma congruent {P : Set Plane} (h : IsPiece P) (g : Plane ≃ᵢ Plane) : Equidec P (g '' P) :=
  equidecOf (ι := Unit) (fun _ => g)
    ⟨fun _ => h, fun _ _ ij => absurd rfl ij, (iUnion_const P).symm⟩
    (fun _ _ ij => absurd rfl ij) (iUnion_const _).symm

/-! ### Step 2 -/

/-- The triangle with the corners `(0, 0)`, `(c, 0)`, `(e, h)`. -/
def placed (c e h : ℝ) : Set Plane := region [(0, -1, 0), (-h, e, 0), (h, c - e, h * c)]

lemma placedBound {c e h : ℝ} (he : 0 < e) (ec : e < c) (hh : 0 < h) :
    ∀ x ∈ placed c e h, |x 0| ≤ c + h ∧ |x 1| ≤ c + h := by
  have hd : 0 < c - e := sub_pos.mpr ec
  intro x hx
  simp [placed, region] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have x0 : 0 ≤ x 0 := by by_contra no; nlinarith [mul_nonneg he.le h1]
  have xc : x 0 ≤ c := by by_contra no; nlinarith [mul_nonneg hd.le h1]
  have xh : x 1 ≤ h := by by_contra no; nlinarith
  rw [abs_of_nonneg x0, abs_of_nonneg h1]
  constructor <;> linarith

lemma placedPiece {c e h : ℝ} (he : 0 < e) (ec : e < c) (hh : 0 < h) :
    IsPiece (placed c e h) := by
  refine regionPiece (by simp [hh.ne']) ((c + e) / 3) (h / 3) ?_ _ (placedBound he ec hh)
  inner_point [mul_pos hh (he.trans ec), mul_pos hh (sub_pos.mpr ec)]

/-- Step 2 for a triangle in the special position: cut at the height `h/2` and along the
vertical line through the third corner, and turn the two upper parts. -/
lemma placedRect {c e h : ℝ} (he : 0 < e) (ec : e < c) (hh : 0 < h) :
    Equidec (placed c e h) (rect c (h / 2)) := by
  have hc : 0 < c := he.trans ec
  have hd : 0 < c - e := sub_pos.mpr ec
  have hhe := mul_pos hh he
  have hhd := mul_pos hh hd
  have bound := placedBound he ec hh
  -- the lower part, the left and the right upper part
  let L := region [(0, -1, 0), (-h, e, 0), (h, c - e, h * c), (0, 1, h / 2)]
  let U := region [(0, -1, 0), (-h, e, 0), (h, c - e, h * c), (0, -1, -(h / 2)), (1, 0, e)]
  let V := region [(0, -1, 0), (-h, e, 0), (h, c - e, h * c), (0, -1, -(h / 2)), (-1, 0, -e)]
  have sub {K : List (ℝ × ℝ × ℝ)} : region ((0, -1, 0) :: (-h, e, 0) :: (h, c - e, h * c) :: K)
      ⊆ placed c e h := fun x hx t ht => hx t (by simp at ht ⊢; tauto)
  refine equidecThree (p₁ := L) (p₂ := U) (p₃ := V) (IsometryEquiv.refl _)
    (halfTurn (e / 2) (h / 2)) (halfTurn ((e + c) / 2) (h / 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine regionPiece (by simp [hh.ne']) ((c + e) / 3) (h / 3) ?_ _
      fun x hx => bound x (sub hx)
    inner_point
  · refine regionPiece (by simp [hh.ne']) (7 / 8 * e) (3 / 4 * h) ?_ _
      fun x hx => bound x (sub hx)
    inner_point
  · refine regionPiece (by simp [hh.ne']) (e + (c - e) / 8) (3 / 4 * h) ?_ _
      fun x hx => bound x (sub hx)
    inner_point
  · exact apart 0 1 (h / 2) (by simp) (fun x hx => by simp [L, region] at hx; linarith)
      (fun x hx => by simp [U, region] at hx; linarith)
  · exact apart 0 1 (h / 2) (by simp) (fun x hx => by simp [L, region] at hx; linarith)
      (fun x hx => by simp [V, region] at hx; linarith)
  · exact apart 1 0 e (by simp) (fun x hx => by simp [U, region] at hx; linarith)
      (fun x hx => by simp [V, region] at hx; linarith)
  · rw [imageRefl]
    exact (apart (-h) e 0 (by simp [hh.ne']) (fun x hx => by simp [L, region] at hx; linarith)
      (fun x hx => by simp only [U, memTurn] at hx; simp at hx; linarith))
  · rw [imageRefl]
    exact (apart h (c - e) (h * c) (by simp [hh.ne'])
      (fun x hx => by simp [L, region] at hx; linarith)
      (fun x hx => by simp only [V, memTurn] at hx; simp at hx; linarith))
  · -- the turned parts are on different sides of the line from `(e, 0)` to `(e, h/2)`
    exact apart 1 0 e (by simp)
      (fun x hx => by
        simp only [U, memTurn] at hx; simp at hx
        obtain ⟨h1, h2, h3, h4, h5⟩ := hx
        by_contra no
        nlinarith)
      (fun x hx => by
        simp only [V, memTurn] at hx; simp at hx
        obtain ⟨h1, h2, h3, h4, h5⟩ := hx
        by_contra no
        nlinarith)
  · intro x
    simp [placed, L, U, V, region]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total (x 1) (h / 2) with a | a
      · exact .inl ⟨h1, h2, h3, a⟩
      rcases le_total (x 0) e with b | b
      · exact .inr (.inl ⟨h1, h2, h3, a, b⟩)
      · exact .inr (.inr ⟨h1, h2, h3, a, b⟩)
    · rintro (h | h | h) <;> exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro x
    rw [imageRefl, memRect]
    simp only [L, U, V, memTurn]; simp [region]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (h * x 0) (e * x 1) with a | a
      · refine .inr (.inl ⟨by linarith, by linarith, ?_, by linarith, by linarith⟩)
        nlinarith [mul_nonneg hd.le h3, mul_nonneg hh.le h1]
      rcases le_total (h * c) (h * x 0 + (c - e) * x 1) with b | b
      · refine .inr (.inr ⟨by linarith, ?_, by linarith, by linarith, by linarith⟩)
        nlinarith [mul_nonneg he.le h3, mul_nonneg hh.le (sub_nonneg.mpr h2)]
      · exact .inl ⟨h3, a, b, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
      · refine ⟨?_, ?_, h1, h4⟩ <;> by_contra no <;>
          nlinarith [mul_nonneg he.le h1, mul_nonneg hd.le h1]
      · refine ⟨by linarith, ?_, ?_, by linarith⟩ <;> by_contra no <;> nlinarith
      · refine ⟨?_, by linarith, ?_, by linarith⟩ <;> by_contra no <;> nlinarith

/-! ### Step 3 -/

/-- Cut in the middle and put one half on top of the other. -/
lemma halve {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Equidec (rect a b) (rect (a / 2) (2 * b)) := by
  let p : Bool → Set Plane := fun i => bif i then
    region [(-1, 0, 0), (1, 0, a / 2), (0, -1, 0), (0, 1, b)] else
    region [(-1, 0, -(a / 2)), (1, 0, a), (0, -1, 0), (0, 1, b)]
  let g : Bool → Plane ≃ᵢ Plane := fun i => bif i then IsometryEquiv.refl _ else shift (-(a / 2)) b
  have n : NonOverlap (p true) (p false) := apart 1 0 (a / 2) (by simp)
    (fun x hx => by simp [p, region] at hx; linarith)
    (fun x hx => by simp [p, region] at hx; linarith)
  have m : NonOverlap (g true '' p true) (g false '' p false) := by
    simp only [g, Bool.cond_true, Bool.cond_false, imageRefl]
    exact apart 0 1 b (by simp) (fun x hx => by simp [p, region] at hx; linarith)
      (fun x hx => by simp only [p, Bool.cond_false, memShift] at hx; simp at hx; linarith)
  refine equidecOf (p := p) g ⟨?_, ?_, ?_⟩ ?_ ?_
  · rintro (_ | _)
    · refine regionPiece (by simp) (3 / 4 * a) (b / 2) ?_ (a + b) fun x hx => ?_
      · inner_point
      · simp [region] at hx
        constructor <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · exact rectPiece (by linarith) hb
  · rintro (_ | _) (_ | _) ne
    exacts [absurd rfl ne, n.symm, n, absurd rfl ne]
  · ext x
    rw [memRect, mem_iUnion, Bool.exists_bool, or_comm]
    simp [p, region]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (x 0) (a / 2) with c | c
      · exact .inl ⟨h1, c, h3, h4⟩
      · exact .inr ⟨c, h2, h3, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (_ | _) (_ | _) ne
    exacts [absurd rfl ne, m.symm, m, absurd rfl ne]
  · ext x
    rw [memRect, mem_iUnion, Bool.exists_bool, or_comm]
    simp only [g, p, Bool.cond_true, Bool.cond_false, imageRefl, memShift]
    simp [region]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (x 1) b with c | c
      · exact .inl ⟨h1, h2, h3, c⟩
      · refine .inr ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma halveMany {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Equidec (rect (2 ^ n * a) b) (rect a (2 ^ n * b)) := by
  induction n generalizing b with
  | zero => simpa using Dissection.refl (polygonalOf (ι := Unit) (p := fun _ => rect a b)
      ⟨fun _ => rectPiece ha hb, fun _ _ ij => absurd rfl ij, (iUnion_const _).symm⟩)
  | succ n ih =>
    have := halve (a := 2 ^ (n + 1) * a) (by positivity) hb
    rw [show 2 ^ (n + 1) * a / 2 = 2 ^ n * a by ring] at this
    have := Dissection.trans this (ih (b := 2 * b) (by positivity))
    rwa [show 2 ^ n * (2 * b) = 2 ^ (n + 1) * b by ring] at this

/-- The step-shaped cut for `1 < a < 2`, with `d = a b`. -/
lemma stepCut {a b : ℝ} (h1 : 1 < a) (h2 : a < 2) (hb : 0 < b) :
    Equidec (rect a b) (rect 1 (a * b)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = a * b := ⟨_, rfl⟩
  rw [← hd]
  have a0 : 0 < a := by linarith
  have bd : b < d := by nlinarith
  have db : d < 2 * b := by nlinarith
  have d0 : 0 < d := hb.trans bd
  -- the line `d x + a y = a d`
  let X := region [(-d, -a, -(a * d)), (1, 0, a), (0, 1, b)]
  let Y := region [(d, a, a * d), (-1, 0, -1), (0, -1, 0)]
  let Z := region [(d, a, a * d), (1, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 1, b)]
  have p1 : d * (a - 1) + a * b = a * d := by rw [hd]; ring
  have p2 : d * 1 + a * (d - b) = a * d := by rw [hd]; ring
  -- the corners of `X` and `Y` give the bounds for their coordinates
  have xX : ∀ x ∈ X, a - 1 ≤ x 0 ∧ 0 ≤ x 1 := by
    intro x hx
    simp [X, region] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    constructor <;> by_contra no <;> nlinarith
  have yY : ∀ x ∈ Y, x 0 ≤ a ∧ x 1 ≤ d - b := by
    intro x hx
    simp [Y, region] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    constructor <;> by_contra no <;> nlinarith
  refine equidecThree (p₁ := X) (p₂ := Y) (p₃ := Z) (shift (1 - a) (d - b)) (shift (-1) b)
    (IsometryEquiv.refl _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine regionPiece (by simp [d0.ne']) (a - 1 / 4) (3 / 4 * b) ?_ (a + b) fun x hx => ?_
    · inner_point
    · obtain ⟨h1, h2⟩ := xX x hx
      simp [region] at hx
      rw [abs_of_nonneg (by linarith), abs_of_nonneg h2]; constructor <;> linarith
  · refine regionPiece (by simp [d0.ne']) (1 + (a - 1) / 4) ((d - b) / 4) ?_ (a + b)
      fun x hx => ?_
    · inner_point [mul_pos d0 (sub_pos.mpr h1)]
    · obtain ⟨h1, h2⟩ := yY x hx
      simp [region] at hx
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; constructor <;> linarith
  · refine regionPiece (by simp [d0.ne']) ((a - 1) / 2) (b / 2) ?_ (a + b) fun x hx => ?_
    · inner_point
    · simp [region] at hx
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; constructor <;> linarith
  · exact (apart d a (a * d) (by simp [d0.ne']) (fun x hx => by simp [Y, region] at hx; linarith)
      (fun x hx => by simp [X, region] at hx; linarith)).symm
  · exact (apart d a (a * d) (by simp [d0.ne']) (fun x hx => by simp [Z, region] at hx; linarith)
      (fun x hx => by simp [X, region] at hx; linarith)).symm
  · exact (apart 1 0 1 (by simp) (fun x hx => by simp [Z, region] at hx; linarith)
      (fun x hx => by simp [Y, region] at hx; linarith)).symm
  · exact (apart d a (a * d) (by simp [d0.ne'])
      (fun x hx => by simp only [Y, memShift] at hx; simp at hx; linarith)
      (fun x hx => by simp only [X, memShift] at hx; simp at hx; linarith)).symm
  · rw [imageRefl]
    exact (apart d a (a * d) (by simp [d0.ne'])
      (fun x hx => by simp [Z, region] at hx; linarith)
      (fun x hx => by simp only [X, memShift] at hx; simp at hx; linarith)).symm
  · rw [imageRefl]
    exact (apart 0 1 b (by simp) (fun x hx => by simp [Z, region] at hx; linarith)
      (fun x hx => by simp only [Y, memShift] at hx; simp at hx; linarith)).symm
  · intro x
    rw [memRect]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (a * d) (d * x 0 + a * x 1) with c | c
      · left; simp [X, region]; exact ⟨by linarith, h2, h4⟩
      rcases le_total 1 (x 0) with e | e
      · right; left; simp [Y, region]; exact ⟨c, e, h3⟩
      · right; right; simp [Z, region]; exact ⟨c, e, h1, h3, h4⟩
    · rintro (h | h | h)
      · have := xX x h
        simp [X, region] at h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · have := yY x h
        simp [Y, region] at h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · simp [Z, region] at h; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro x
    rw [memRect, imageRefl]
    simp only [X, Y, Z, memShift]; simp [region]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_total (a * d) (d * x 0 + a * x 1) with c | c
      · left; refine ⟨?_, ?_, ?_⟩ <;> linarith
      rcases le_total b (x 1) with e | e
      · right; left; refine ⟨?_, ?_, ?_⟩ <;> linarith
      · right; right; exact ⟨c, h2, h1, h3, e⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩)
      · refine ⟨?_, by linarith, ?_, by linarith⟩ <;> by_contra no <;> nlinarith
      · refine ⟨by linarith, ?_, by linarith, ?_⟩ <;> by_contra no <;> nlinarith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Step 3. -/
lemma widthOne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Equidec (rect a b) (rect 1 (a * b)) := by
  -- the case `1 ≤ a < 2`
  have main {a b : ℝ} (h1 : 1 ≤ a) (h2 : a < 2) (hb : 0 < b) :
      Equidec (rect a b) (rect 1 (a * b)) := by
    rcases h1.eq_or_lt with rfl | h1
    · simpa using halveMany one_pos hb 0
    · exact stepCut h1 h2 hb
  obtain ⟨k, k1, k2⟩ := exists_mem_Ico_zpow (y := (2 : ℝ)) ha (by norm_num)
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have pos : (0 : ℝ) < 2 ^ n := by positivity
    rw [zpow_natCast] at k1
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at k2
    have := Dissection.trans (halveMany (a := a / 2 ^ n) (by positivity) hb n)
      (main (by rwa [le_div_iff₀ pos, one_mul]) (by rw [div_lt_iff₀ pos]; linarith)
        (by positivity))
    rwa [mul_div_cancel₀ _ pos.ne', show a / 2 ^ n * (2 ^ n * b) = a * b by field_simp] at this
  · have pos : (0 : ℝ) < 2 ^ n := by positivity
    rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ pos] at k1
    rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one, ← div_eq_inv_mul,
      lt_div_iff₀ pos] at k2
    have := Dissection.trans (Dissection.symm (halveMany (b := b / 2 ^ n) ha (by positivity) n))
      (main (by linarith) (by linarith) (by positivity))
    rwa [mul_div_cancel₀ _ pos.ne', show 2 ^ n * a * (b / 2 ^ n) = a * b by field_simp] at this

end Arche.Lessons.Rigidity.Rectangles
