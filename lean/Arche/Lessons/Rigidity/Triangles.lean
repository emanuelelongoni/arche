import Arche.Lessons.Rigidity.Rectangles
import Mathlib.Analysis.Convex.Join

namespace Arche.Lessons.Rigidity.Triangles
open Set MeasureTheory Dissection Rectangles

/-- The triangle with the corners `A`, `B`, `C`. -/
def tri (A B C : Plane) : Set Plane := convexHull ℝ {A, B, C}

/-- Twice the oriented area. The corners are not on a line if it is not `0`. -/
def det (A B C : Plane) : ℝ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

def IsTriangle (T : Set Plane) : Prop := ∃ A B C, det A B C ≠ 0 ∧ T = tri A B C

lemma memTri {A B C x : Plane} : x ∈ tri A B C ↔ ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
    u + v + w = 1 ∧ u • A + v • B + w • C = x := by
  constructor
  · intro h
    rw [tri, convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at h
    obtain ⟨_, rfl, y, ⟨b, c, hb, hc, bc, rfl⟩, ⟨u, v, hu, hv, uv, rfl⟩⟩ := h
    refine ⟨u, v * b, v * c, hu, by positivity, by positivity, ?_, ?_⟩
    · linear_combination uv + v * bc
    · rw [smul_add, smul_smul, smul_smul, add_assoc]
  · rintro ⟨u, v, w, hu, hv, hw, s, rfl⟩
    have := (convex_convexHull ℝ {A, B, C}).sum_mem (t := Finset.univ) (w := ![u, v, w])
      (z := ![A, B, C]) (by intro i _; fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_three] using s)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simpa [Fin.sum_univ_three, tri] using this

lemma triSwap (A B C : Plane) : tri A B C = tri B A C := by rw [tri, tri, insert_comm]
lemma triTurn (A B C : Plane) : tri A B C = tri B C A := by
  rw [tri, tri, insert_comm, pair_comm A C]
lemma detSwap (A B C : Plane) : det A B C = -det B A C := by simp only [det]; ring
lemma detTurn (A B C : Plane) : det A B C = det B C A := by simp only [det]; ring

/-! ### Step 2 for any triangle -/

/-- The motion that sends `(a, b)` to the origin and the direction `(p, q)` to the first axis. -/
noncomputable def motion (a b p q : ℝ) (h : p ^ 2 + q ^ 2 = 1) : Plane ≃ᵢ Plane :=
  IsometryEquiv.mk' (fun x => !₂[p * (x 0 - a) + q * (x 1 - b), p * (x 1 - b) - q * (x 0 - a)])
    (fun y => !₂[a + p * y 0 - q * y 1, b + q * y 0 + p * y 1])
    (fun y => by
      ext i; fin_cases i <;> simp
      · linear_combination y 0 * h
      · linear_combination y 1 * h)
    (Isometry.of_dist_eq fun x y => by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
      simp
      linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * h)

lemma motionApply (a b p q : ℝ) (h : p ^ 2 + q ^ 2 = 1) (x : Plane) : motion a b p q h x =
    !₂[p * (x 0 - a) + q * (x 1 - b), p * (x 1 - b) - q * (x 0 - a)] := rfl

lemma distSq (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Place the longest side on the first axis, with the third corner above it. -/
lemma place {A B C : Plane} (d : 0 < det A B C) (h1 : dist A C ≤ dist A B)
    (h2 : dist B C ≤ dist A B) : ∃ (g : Plane ≃ᵢ Plane) (c e h : ℝ), 0 < e ∧ e < c ∧ 0 < h ∧
      g '' tri A B C = placed c e h := by
  have ne : A ≠ B := by rintro rfl; simp [det] at d
  have ne' : A ≠ C := by rintro rfl; simp [det] at d
  have ne'' : B ≠ C := by rintro rfl; simp [det] at d; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = dist A B := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ dist_pos.mpr ne
  have s := distSq A B
  have s1 := distSq A C
  have s2 := distSq B C
  have t1 : 0 < dist A C ^ 2 := pow_pos (dist_pos.mpr ne') 2
  have t2 : 0 < dist B C ^ 2 := pow_pos (dist_pos.mpr ne'') 2
  have l1 : dist A C ^ 2 ≤ c ^ 2 := by rw [hc]; gcongr
  have l2 : dist B C ^ 2 ≤ c ^ 2 := by rw [hc]; gcongr
  rw [← hc] at s
  let e := ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) / c
  let h := det A B C / c
  have he : e * c = (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) :=
    div_mul_cancel₀ _ c0.ne'
  have hh : h * c = det A B C := div_mul_cancel₀ _ c0.ne'
  -- the angles at the longest side are acute
  have e0 : 0 < e := by
    have : 0 < e * c := by rw [he]; nlinarith
    exact pos_of_mul_pos_left this c0.le
  have ec : e < c := by
    have : 0 < (c - e) * c := by rw [sub_mul, he]; nlinarith
    linarith [pos_of_mul_pos_left this c0.le]
  have h0 : 0 < h := div_pos d c0
  have unit : ((B 0 - A 0) / c) ^ 2 + ((B 1 - A 1) / c) ^ 2 = 1 := by
    field_simp; linarith
  let g := motion (A 0) (A 1) _ _ unit
  -- the image of a point with the weights `u`, `v`, `w`
  have key (u v w : ℝ) (s1 : u + v + w = 1) :
      g (u • A + v • B + w • C) = !₂[v * c + w * e, w * h] := by
    have hu : u = 1 - v - w := by linarith
    subst hu
    have sc : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = c ^ 2 := by linarith
    simp only [g, motionApply]
    ext i; fin_cases i
    · simp [e]; field_simp; linear_combination v * sc
    · simp [h, det]; field_simp; ring
  refine ⟨g, c, e, h, e0, ec, h0, ?_⟩
  ext y
  simp only [placed, region, mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, v, w, hu, hv, hw, s1, rfl⟩ := memTri.mp hx
    rw [key u v w s1]
    have a1 := mul_nonneg hw h0.le
    have a2 := mul_nonneg h0.le (mul_nonneg hv c0.le)
    have a3 := mul_nonneg hu (mul_nonneg h0.le c0.le)
    have hu : u = 1 - v - w := by linarith
    subst hu
    simp
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨b1, b2, b3⟩
    let w := y 1 / h
    let v := (y 0 - w * e) / c
    have hw : w * h = y 1 := div_mul_cancel₀ _ h0.ne'
    have hv : v * c = y 0 - w * e := div_mul_cancel₀ _ c0.ne'
    have w0 : 0 ≤ w := div_nonneg (by linarith) h0.le
    have v0 : 0 ≤ v := by
      refine div_nonneg ?_ c0.le
      have : 0 ≤ h * (y 0 - w * e) := by linear_combination b2 + e * hw
      exact nonneg_of_mul_nonneg_right this h0
    have u0 : 0 ≤ 1 - v - w := by
      have : 0 ≤ (h * c) * (1 - v - w) := by linear_combination b3 + h * hv + (c - e) * hw
      exact nonneg_of_mul_nonneg_right this (mul_pos h0 c0)
    refine ⟨_, memTri.mpr ⟨1 - v - w, v, w, u0, v0, w0, by ring, rfl⟩, ?_⟩
    rw [key _ _ _ (by ring), hw, hv]
    ext i; fin_cases i <;> simp

lemma placeAny {T : Set Plane} (hT : IsTriangle T) : ∃ (g : Plane ≃ᵢ Plane) (c e h : ℝ),
    0 < e ∧ e < c ∧ 0 < h ∧ g '' T = placed c e h := by
  obtain ⟨A, B, C, d, rfl⟩ := hT
  -- the longest side may be `AB`
  have side {A B C : Plane} (d : det A B C ≠ 0) (h1 : dist A C ≤ dist A B)
      (h2 : dist B C ≤ dist A B) : ∃ (g : Plane ≃ᵢ Plane) (c e h : ℝ),
        0 < e ∧ e < c ∧ 0 < h ∧ g '' tri A B C = placed c e h := by
    rcases lt_or_gt_of_ne d with neg | pos
    · rw [triSwap]
      exact place (by rw [detSwap] at neg; linarith) (by rwa [dist_comm B A])
        (by rwa [dist_comm B A])
    · exact place pos h1 h2
  rcases le_total (dist A B) (dist B C) with a | a <;>
    rcases le_total (dist B C) (dist A C) with b | b <;>
    rcases le_total (dist A B) (dist A C) with c | c
  all_goals first
    | exact side d (by assumption) (by assumption)
    | (rw [triTurn]; exact side (detTurn A B C ▸ d) (by rwa [dist_comm B A])
        (by rwa [dist_comm C A]))
    | (rw [triTurn, triTurn]; exact side (detTurn B C A ▸ detTurn A B C ▸ d)
        (by rwa [dist_comm C B, dist_comm C A]) (by rwa [dist_comm C A]))
    | exact side d (by linarith) (by linarith)

lemma trianglePiece {T : Set Plane} (hT : IsTriangle T) : IsPiece T := by
  obtain ⟨g, c, e, h, h1, h2, h3, eq⟩ := placeAny hT
  have := (placedPiece h1 h2 h3).image g.symm
  rwa [← eq, ← image_comp, IsometryEquiv.symm_comp_self, image_id] at this

/-- Steps 2 and 3: a triangle is equidecomposable with a rectangle of width `1`. -/
lemma triangleRect {T : Set Plane} (hT : IsTriangle T) :
    ∃ s, 0 < s ∧ Equidec T (rect 1 s) := by
  obtain ⟨g, c, e, h, h1, h2, h3, eq⟩ := placeAny hT
  have hc := h1.trans h2
  exact ⟨c * (h / 2), by positivity, Dissection.trans (eq ▸ congruent (trianglePiece hT) g)
    (Dissection.trans (placedRect h1 h2 h3) (widthOne hc (by positivity)))⟩

/-! ### Dividing a piece into triangles -/

/-- `P` is a union of finitely many triangles with the property `S`, no two of which
overlap. -/
def Divided (S : Set Plane → Prop) (P : Set Plane) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (T : ι → Set Plane), (∀ i, IsTriangle (T i) ∧ S (T i)) ∧
    (∀ i j, i ≠ j → NonOverlap (T i) (T j)) ∧ P = ⋃ i, T i

lemma Divided.single {S : Set Plane → Prop} {T : Set Plane} (h : IsTriangle T) (hS : S T) :
    Divided S T :=
  ⟨Unit, inferInstance, fun _ => T, fun _ => ⟨h, hS⟩, fun _ _ ij => absurd rfl ij,
    (iUnion_const _).symm⟩

lemma Divided.sigma {S : Set Plane → Prop} {ι : Type} [Finite ι] {P : ι → Set Plane}
    (h : ∀ i, Divided S (P i)) (n : ∀ i j, i ≠ j → NonOverlap (P i) (P j)) :
    Divided S (⋃ i, P i) := by
  choose κ f T hT m u using h
  refine ⟨Σ i, κ i, inferInstance, fun x => T x.1 x.2, fun x => hT _ _, ?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ ne
    by_cases e : i = j
    · subst e; exact m i a b fun e => ne (by rw [e])
    · exact overlapUnion (u i) (u j) (n i j e) a b
  · rw [iUnion_sigma]; exact iUnion_congr u

lemma Divided.union {S : Set Plane → Prop} {P Q : Set Plane} (hP : Divided S P)
    (hQ : Divided S Q) (n : NonOverlap P Q) : Divided S (P ∪ Q) := by
  rw [union_eq_iUnion]
  refine Divided.sigma (fun i => by cases i <;> assumption) ?_
  rintro (_ | _) (_ | _) ne
  exacts [absurd rfl ne, n.symm, n, absurd rfl ne]

/-- The segment from a corner to an inner point of the opposite side divides a triangle. -/
lemma cevian {A B C : Plane} (d : det A B C ≠ 0) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) {D : Plane}
    (hD : D = (1 - s) • B + s • C) : det A B D ≠ 0 ∧ det A D C ≠ 0 ∧
      tri A B C = tri A B D ∪ tri A D C ∧ NonOverlap (tri A B D) (tri A D C) := by
  have t0 : 0 < 1 - s := by linarith
  have D0 : D 0 = (1 - s) * B 0 + s * C 0 := by simp [hD]
  have D1 : D 1 = (1 - s) * B 1 + s * C 1 := by simp [hD]
  have d1 : det A B D = s * det A B C := by simp only [det, D0, D1]; ring
  have d2 : det A D C = (1 - s) * det A B C := by simp only [det, D0, D1]; ring
  refine ⟨d1 ▸ mul_ne_zero s0.ne' d, d2 ▸ mul_ne_zero t0.ne' d, ?_, ?_⟩
  · ext x
    rw [mem_union, memTri, memTri, memTri]
    constructor
    · rintro ⟨u, v, w, hu, hv, hw, sum, rfl⟩
      rcases le_total (w * (1 - s)) (v * s) with a | a
      · refine .inl ⟨u, v - w * (1 - s) / s, w / s, hu, ?_, by positivity, ?_, ?_⟩
        · rwa [sub_nonneg, div_le_iff₀ s0]
        · field_simp; linear_combination s * sum
        · rw [hD]; ext i; simp; field_simp; ring
      · refine .inr ⟨u, v / (1 - s), w - v * s / (1 - s), hu, by positivity, ?_, ?_, ?_⟩
        · rwa [sub_nonneg, div_le_iff₀ t0]
        · field_simp; linear_combination (1 - s) * sum
        · rw [hD]; ext i; simp; field_simp; ring
    · rintro (⟨u, v, w, hu, hv, hw, sum, rfl⟩ | ⟨u, v, w, hu, hv, hw, sum, rfl⟩)
      · refine ⟨u, v + w * (1 - s), w * s, hu, by positivity, by positivity, ?_, ?_⟩
        · linear_combination sum
        · rw [hD]; ext i; simp; ring
      · refine ⟨u, v * (1 - s), v * s + w, hu, by positivity, by positivity, ?_, ?_⟩
        · linear_combination sum
        · rw [hD]; ext i; simp; ring
  · -- the line through `A` and `D` separates the two parts
    have q := mul_self_pos.mpr d
    have hd : D 0 - A 0 ≠ 0 ∨ D 1 - A 1 ≠ 0 := by
      by_contra no
      push Not at no
      have : det A B D = 0 := by simp only [det, no.1, no.2]; ring
      exact mul_ne_zero s0.ne' d (d1 ▸ this)
    refine apart (-det A B C * (D 1 - A 1)) (det A B C * (D 0 - A 0))
      (det A B C * ((D 0 - A 0) * A 1 - (D 1 - A 1) * A 0))
      (hd.symm.imp (mul_ne_zero (neg_ne_zero.mpr d)) (mul_ne_zero d)) ?_ ?_
    · intro x hx
      obtain ⟨u, v, w, hu, hv, hw, sum, rfl⟩ := memTri.mp hx
      have hu : u = 1 - v - w := by linarith
      have pos := mul_nonneg hv (mul_pos s0 q).le
      have : v * (s * (det A B C * det A B C)) = v * (det A B D * det A B C) := by rw [d1]; ring
      rw [this] at pos
      subst hu
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      unfold det at pos ⊢
      linarith
    · intro x hx
      obtain ⟨u, v, w, hu, hv, hw, sum, rfl⟩ := memTri.mp hx
      have hu : u = 1 - v - w := by linarith
      have pos := mul_nonneg hw (mul_pos t0 q).le
      have : w * ((1 - s) * (det A B C * det A B C)) = w * (det A D C * det A B C) := by
        rw [d2]; ring
      rw [this] at pos
      subst hu
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      unfold det at pos ⊢
      linarith

section
variable (n : Plane) (c : ℝ)

/-- The signed position of a point relative to the line `⟨n, x⟩ = c`. -/
noncomputable def pos (x : Plane) : ℝ := inner ℝ n x - c

/-- All points of `T` are on one side of the line. -/
def OneSide (T : Set Plane) : Prop := (∀ x ∈ T, pos n c x ≤ 0) ∨ ∀ x ∈ T, 0 ≤ pos n c x

variable {n c}

lemma posSum {A B C : Plane} {u v w : ℝ} (s : u + v + w = 1) :
    pos n c (u • A + v • B + w • C) = u * pos n c A + v * pos n c B + w * pos n c C := by
  simp only [pos, inner_add_right, inner_smul_right]
  linear_combination c * s

lemma sideLe {A B C : Plane} (a : pos n c A ≤ 0) (b : pos n c B ≤ 0) (d : pos n c C ≤ 0) :
    OneSide n c (tri A B C) := by
  refine .inl fun x hx => ?_
  obtain ⟨u, v, w, hu, hv, hw, s, rfl⟩ := memTri.mp hx
  rw [posSum s]
  linarith [mul_nonpos_of_nonneg_of_nonpos hu a, mul_nonpos_of_nonneg_of_nonpos hv b,
    mul_nonpos_of_nonneg_of_nonpos hw d]

lemma sideGe {A B C : Plane} (a : 0 ≤ pos n c A) (b : 0 ≤ pos n c B) (d : 0 ≤ pos n c C) :
    OneSide n c (tri A B C) := by
  refine .inr fun x hx => ?_
  obtain ⟨u, v, w, hu, hv, hw, s, rfl⟩ := memTri.mp hx
  rw [posSum s]
  positivity

/-- The point where the line meets a side whose ends are on different sides. -/
lemma meet {B C : Plane} (hB : pos n c B < 0) (hC : 0 < pos n c C) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ pos n c ((1 - s) • B + s • C) = 0 := by
  have h : 0 < pos n c C - pos n c B := by linarith
  refine ⟨-pos n c B / (pos n c C - pos n c B), div_pos (by linarith) h,
    (div_lt_one h).mpr (by linarith), ?_⟩
  have := posSum (n := n) (c := c) (A := 0) (B := B) (C := C) (u := 0)
    (v := 1 - -pos n c B / (pos n c C - pos n c B)) (w := -pos n c B / (pos n c C - pos n c B))
    (by ring)
  rw [zero_smul, zero_add] at this
  rw [this]; field_simp; ring

/-- A line through the corner `A` that separates `B` and `C`. -/
lemma splitCorner {A B C : Plane} (d : det A B C ≠ 0) (hA : pos n c A = 0)
    (hB : pos n c B < 0) (hC : 0 < pos n c C) : Divided (OneSide n c) (tri A B C) := by
  obtain ⟨s, s0, s1, hs⟩ := meet hB hC
  obtain ⟨d1, d2, u, no⟩ := cevian d s0 s1 rfl
  rw [u]
  exact (Divided.single ⟨_, _, _, d1, rfl⟩ (sideLe hA.le hB.le hs.le)).union
    (Divided.single ⟨_, _, _, d2, rfl⟩ (sideGe hA.ge hs.ge hC.le)) no

/-- A line that separates `B` and `C`: divide by the segment from `A` first. -/
lemma splitSide {A B C : Plane} (d : det A B C ≠ 0)
    (hB : pos n c B < 0) (hC : 0 < pos n c C) : Divided (OneSide n c) (tri A B C) := by
  obtain ⟨s, s0, s1, hs⟩ := meet hB hC
  obtain ⟨d1, d2, u, no⟩ := cevian d s0 s1 rfl
  generalize (1 - s) • B + s • C = D at *
  rw [u]
  refine Divided.union ?_ ?_ no
  · rcases le_or_gt (pos n c A) 0 with a | a
    · exact .single ⟨_, _, _, d1, rfl⟩ (sideLe a hB.le hs.le)
    · rw [triTurn, triSwap]
      exact splitCorner (by rw [detTurn, detSwap] at d1; exact neg_ne_zero.mp d1) hs hB a
  · rcases le_or_gt 0 (pos n c A) with a | a
    · exact .single ⟨_, _, _, d2, rfl⟩ (sideGe a hs.ge hC.le)
    · rw [triSwap]
      exact splitCorner (by rw [detSwap] at d2; exact neg_ne_zero.mp d2) hs a hC

lemma splitSides {A B C : Plane} (d : det A B C ≠ 0)
    (h : pos n c B < 0 ∧ 0 < pos n c C ∨ pos n c C < 0 ∧ 0 < pos n c B) :
    Divided (OneSide n c) (tri A B C) := by
  rcases h with ⟨hB, hC⟩ | ⟨hC, hB⟩
  · exact splitSide d hB hC
  · rw [triTurn, triSwap, triTurn, triTurn]
    refine splitSide (fun e => d ?_) hC hB
    rw [detTurn, detSwap, detTurn, detTurn, e, neg_zero]

/-- A line divides a triangle into triangles, each on one side of it. -/
lemma split {T : Set Plane} (hT : IsTriangle T) : Divided (OneSide n c) T := by
  obtain ⟨A, B, C, d, rfl⟩ := hT
  by_cases le : pos n c A ≤ 0 ∧ pos n c B ≤ 0 ∧ pos n c C ≤ 0
  · exact .single ⟨_, _, _, d, rfl⟩ (sideLe le.1 le.2.1 le.2.2)
  by_cases ge : 0 ≤ pos n c A ∧ 0 ≤ pos n c B ∧ 0 ≤ pos n c C
  · exact .single ⟨_, _, _, d, rfl⟩ (sideGe ge.1 ge.2.1 ge.2.2)
  have d' : det B C A ≠ 0 := detTurn A B C ▸ d
  have d'' : det C A B ≠ 0 := detTurn B C A ▸ d'
  have cases : (pos n c B < 0 ∧ 0 < pos n c C ∨ pos n c C < 0 ∧ 0 < pos n c B) ∨
      (pos n c C < 0 ∧ 0 < pos n c A ∨ pos n c A < 0 ∧ 0 < pos n c C) ∨
      (pos n c A < 0 ∧ 0 < pos n c B ∨ pos n c B < 0 ∧ 0 < pos n c A) := by
    by_contra no
    simp only [not_or, not_and, not_lt] at no
    simp only [not_and_or, not_le] at le ge
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := no
    rcases le with l | l | l <;> rcases ge with g | g | g <;>
      first
      | linarith
      | linarith [a1 g]
      | linarith [a2 g]
      | linarith [b1 g]
      | linarith [b2 g]
      | linarith [c1 g]
      | linarith [c2 g]
  rcases cases with h | h | h
  · exact splitSides d h
  · rw [triTurn]; exact splitSides d' h
  · rw [triTurn, triTurn]; exact splitSides d'' h
end

/-- A line divides a union of triangles into triangles on one side of it, and properties
that pass to smaller sets are kept. -/
lemma Divided.refine {S : Set Plane → Prop} (mono : ∀ T T', T' ⊆ T → S T → S T')
    {P : Set Plane} (hP : Divided S P) (n : Plane) (c : ℝ) :
    Divided (fun T => S T ∧ OneSide n c T) P := by
  obtain ⟨ι, f, T, hT, no, rfl⟩ := hP
  refine Divided.sigma (fun i => ?_) no
  obtain ⟨κ, f', U, hU, no', u⟩ := split (n := n) (c := c) (hT i).1
  exact ⟨κ, f', U, fun j => ⟨(hU j).1, mono _ _ (u ▸ subset_iUnion U j) (hT i).2, (hU j).2⟩,
    no', u⟩

/-- A piece is a union of finitely many triangles, no two of which overlap: divide a large
triangle by all boundary lines, and keep the parts whose common part with the piece has
inner points. -/
lemma pieceDivided {P : Set Plane} (hP : IsPiece P) : Divided (fun _ => True) P := by
  obtain ⟨b, -, F, fF, hF, eq⟩ := id hP
  -- a large triangle that contains the piece
  obtain ⟨M, hM⟩ := b.exists_norm_le
  let m := max M 1
  have m0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  let A : Plane := !₂[-m, -m]
  let B : Plane := !₂[3 * m, -m]
  let C : Plane := !₂[-m, 3 * m]
  have big : IsTriangle (tri A B C) := by
    refine ⟨A, B, C, ?_, rfl⟩
    simp [det, A, B, C]
    intro h; linarith
  have sub : P ⊆ tri A B C := by
    intro x hx
    have a0 := abs_le.mp ((PiLp.norm_apply_le x 0).trans ((hM x hx).trans (le_max_left M 1)))
    have a1 := abs_le.mp ((PiLp.norm_apply_le x 1).trans ((hM x hx).trans (le_max_left M 1)))
    change -m ≤ _ ∧ _ ≤ m at a0 a1
    refine memTri.mpr ⟨(2 * m - x 0 - x 1) / (4 * m), (x 0 + m) / (4 * m),
      (x 1 + m) / (4 * m), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · field_simp; ring
    · ext i; fin_cases i <;> simp [A, B, C] <;> field_simp <;> ring
  -- divide it by all boundary lines
  have all : Divided (fun T => ∀ H ∈ F, T ⊆ H ∨ NonOverlap H T) (tri A B C) := by
    clear eq
    induction F, fF using Set.Finite.induction_on with
    | empty => exact .single big (by simp)
    | @insert H F _ _ ih =>
      obtain ⟨n, c, hn, rfl⟩ := hF H (mem_insert _ _)
      have := (ih fun H hH => hF H (mem_insert_of_mem _ hH)).refine (fun T T' sub h H hH =>
        (h H hH).imp sub.trans fun a => a.mono Subset.rfl sub) n c
      obtain ⟨ι, f, T, hT, no, u⟩ := this
      refine ⟨ι, f, T, fun i => ⟨(hT i).1, ?_⟩, no, u⟩
      rintro H (rfl | hH)
      · rcases (hT i).2.2 with h | h
        · exact .inl fun x hx => sub_nonpos.mp (h x hx)
        · refine .inr ?_
          rw [NonOverlap, interiorHalf hn, disjoint_left]
          intro x h1 h2
          exact absurd (h x (interior_subset h2)) (not_le.mpr (sub_neg.mpr h1))
      · exact (hT i).2.1 H hH
  obtain ⟨ι, f, T, hT, no, u⟩ := all
  let κ := {i // (interior (P ∩ T i)).Nonempty}
  refine ⟨κ, inferInstance, fun i => T i.1, fun i => ⟨(hT _).1, trivial⟩,
    fun i j ij => no _ _ (Subtype.coe_injective.ne ij), Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i, h1, h2⟩ := cover hP (fun i => trianglePiece (hT i).1) (u ▸ sub) hx
    exact mem_iUnion.mpr ⟨⟨i, h1⟩, h2.2⟩
  · refine iUnion_subset fun i => ?_
    refine Subset.trans (subset_sInter fun H hH => ((hT i.1).2 H hH).resolve_right fun a => ?_) eq.ge
    obtain ⟨x, hx⟩ := i.2
    rw [interior_inter] at hx
    have PH : P ⊆ H := eq ▸ sInter_subset_of_mem hH
    exact disjoint_left.mp a (interior_mono PH hx.1) hx.2

end Arche.Lessons.Rigidity.Triangles
