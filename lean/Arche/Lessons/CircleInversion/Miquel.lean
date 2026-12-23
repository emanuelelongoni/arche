import Arche.Lessons.CircleInversion.Shared
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! geo.inversion.miquel.proof, with generalised circles in the extended plane. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Miquel
open Complex OnePoint Shared
open scoped ComplexConjugate

/-- The points of a set lie on a generalised circle. -/
def OnCircle (s : Set Plane) := ∃ K, GenCircle K ∧ s ⊆ K

/-- The order of the points does not matter. -/
lemma OnCircle.perm {s : Set Plane} (h : OnCircle s) {p q r u : Plane} (hp : p ∈ s) (hq : q ∈ s)
    (hr : r ∈ s) (hu : u ∈ s) : OnCircle {p, q, r, u} := by
  obtain ⟨C, hC, k⟩ := h
  refine ⟨C, hC, ?_⟩
  rintro x (rfl | rfl | rfl | rfl)
  exacts [k hp, k hq, k hr, k hu]

/-- A complex number is real. -/
def IsReal (z : ℂ) := z.im = 0

lemma IsReal.mul {x y : ℂ} (hx : IsReal x) (hy : IsReal y) : IsReal (x * y) := by
  unfold IsReal at *; rw [mul_im, hx, hy]; ring
lemma IsReal.div {x y : ℂ} (hx : IsReal x) (hy : IsReal y) : IsReal (x / y) := by
  unfold IsReal at *; rw [div_im, hx, hy]; ring

/-! ### A fractional linear map that sends a point to `∞` -/

/-- The map `z ↦ 1 / (z - t)`. -/
def move (t : ℂ) (z : Plane) : Plane :=
  OnePoint.elim z ((0 : ℂ) : Plane) fun x => if x = t then ∞ else ((1 / (x - t) : ℂ) : Plane)

@[simp] lemma moveInfty (t : ℂ) : move t ∞ = (0 : ℂ) := rfl
@[simp] lemma moveSelf (t : ℂ) : move t t = ∞ := by simp [move]
lemma moveCoe {t x : ℂ} (h : x ≠ t) : move t x = ((1 / (x - t) : ℂ) : Plane) := by simp [move, h]

lemma moveInj (t : ℂ) : Function.Injective (move t) := by
  have ne {x : ℂ} (h : x ≠ t) : 1 / (x - t) ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr h)
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y =>
      by_cases hy : y = t
      · simp [hy] at h
      · rw [moveInfty, moveCoe hy, OnePoint.coe_eq_coe] at h; exact (ne hy h.symm).elim
  | coe x =>
    by_cases hx : x = t
    · induction y using OnePoint.rec with
      | infty => simp [hx] at h
      | coe y =>
        by_cases hy : y = t
        · rw [hx, hy]
        · rw [hx, moveSelf, moveCoe hy] at h; exact (infty_ne_coe _ h).elim
    · rw [moveCoe hx] at h
      induction y using OnePoint.rec with
      | infty => rw [moveInfty, OnePoint.coe_eq_coe] at h; exact (ne hx h).elim
      | coe y =>
        by_cases hy : y = t
        · rw [hy, moveSelf] at h; exact (coe_ne_infty _ h).elim
        · rw [moveCoe hy, OnePoint.coe_eq_coe, div_eq_div_iff (sub_ne_zero.mpr hx)
            (sub_ne_zero.mpr hy)] at h
          congr 1; linear_combination -h

/-- The equation of the image of a generalised circle. -/
def push (t : ℂ) (v : E) : E :=
  (v.1 * (t.re ^ 2 + t.im ^ 2) - 2 * (v.2.1.re * t.re + v.2.1.im * t.im) + v.2.2,
    ⟨v.2.1.re - v.1 * t.re, -(v.2.1.im - v.1 * t.im)⟩, v.1)

lemma pushOriented (t : ℂ) (v : E) : Oriented (push t v) ↔ Oriented v := by
  rw [oriented_iff, oriented_iff]; simp only [push]
  constructor <;> intro h <;> linear_combination h

/-- Every equation is the equation of an image. -/
lemma pushSurj (t : ℂ) (u : E) : ∃ v, push t v = u := by
  refine ⟨(u.2.2, ⟨u.2.1.re + u.2.2 * t.re, -u.2.1.im + u.2.2 * t.im⟩,
    u.1 - u.2.2 * (t.re ^ 2 + t.im ^ 2) + 2 * ((u.2.1.re + u.2.2 * t.re) * t.re +
      (-u.2.1.im + u.2.2 * t.im) * t.im)), ?_⟩
  apply E_ext <;> simp only [push] <;> ring

lemma pushMem (t : ℂ) (v : E) (z : Plane) : move t z ∈ K (push t v) ↔ z ∈ K v := by
  rw [mem_K, mem_K]
  induction z using OnePoint.rec with
  | infty => rw [moveInfty, form_p_coe, form_p_infty]; simp [push]
  | coe x =>
    by_cases h : x = t
    · rw [h, moveSelf, form_p_infty, form_p_coe]; simp only [push]
    · rw [moveCoe h, form_p_coe, form_p_coe]
      have n : (x.re - t.re) ^ 2 + (x.im - t.im) ^ 2 ≠ 0 := by
        intro e
        apply h
        apply Complex.ext <;> nlinarith [sq_nonneg (x.re - t.re), sq_nonneg (x.im - t.im)]
      have a : (1 / (x - t)).re = (x.re - t.re) / ((x.re - t.re) ^ 2 + (x.im - t.im) ^ 2) := by
        simp [normSq_apply, sq]
      have b : (1 / (x - t)).im = -(x.im - t.im) / ((x.re - t.re) ^ 2 + (x.im - t.im) ^ 2) := by
        simp [normSq_apply, sq]
      rw [a, b]
      simp only [push]
      rw [← mul_right_inj' n, mul_zero]
      refine Eq.congr ?_ rfl
      field_simp
      ring

/-- The fractional linear map preserves the property to lie on a generalised circle. -/
lemma moveOnCircle (t : ℂ) (s : Set Plane) : OnCircle (move t '' s) ↔ OnCircle s := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨u, hu, rfl⟩ := exists_oriented hC
    obtain ⟨v, rfl⟩ := pushSurj t u
    exact ⟨K v, K_genCircle ((pushOriented t v).mp hu), fun z hz =>
      (pushMem t v z).mp (h ⟨z, hz, rfl⟩)⟩
  · rintro ⟨C, hC, h⟩
    obtain ⟨v, hv, rfl⟩ := exists_oriented hC
    refine ⟨K (push t v), K_genCircle ((pushOriented t v).mpr hv), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (pushMem t v z).mpr (h hz)

/-! ### Four points and the cross ratio -/

/-- With `∞` the generalised circle is a line. -/
lemma lineCriterion {b c d : ℂ} (n : b ≠ c) :
    OnCircle {∞, (b : Plane), (c : Plane), (d : Plane)} ↔ IsReal ((b - d) / (b - c)) := by
  have bc := sub_ne_zero.mpr n
  constructor
  · rintro ⟨C, ⟨a, s, -, rfl⟩ | ⟨w, t, hw, rfl⟩, h⟩
    · exact (infty_notMem_circle a s (h (by simp))).elim
    have hb := (mem_line_coe w b t).mp (h (by simp))
    have hc := (mem_line_coe w c t).mp (h (by simp))
    have hd := (mem_line_coe w d t).mp (h (by simp))
    have hw' : conj w ≠ 0 := (map_ne_zero _).mpr hw
    have x : (conj w * (b - c)).re = 0 := by rw [mul_sub, sub_re, hb, hc, sub_self]
    have y : (conj w * (b - d)).re = 0 := by rw [mul_sub, sub_re, hb, hd, sub_self]
    rw [← mul_div_mul_left _ _ hw', IsReal, div_im, x, y]; ring
  · intro h
    refine ⟨line (I * (b - c)) (conj (I * (b - c)) * b).re, .inr ⟨_, _, by simp [bc], rfl⟩, ?_⟩
    have e : b - d = (b - c) * ((b - d) / (b - c)) := by field_simp
    rw [IsReal] at h
    have x := congrArg re e
    have y := congrArg im e
    rw [mul_re, h] at x
    rw [mul_im, h] at y
    simp only [sub_re, sub_im] at x y
    rintro z (rfl | rfl | rfl | rfl)
    · simp
    · simp
    · rw [mem_line_coe]; simp; ring
    · rw [mem_line_coe]; simp
      linear_combination (b.im - c.im) * x - (b.re - c.re) * y

/-- The bracket of Step 1, which is the cross ratio of `d, c, b, a`. -/
def br (a b c d : ℂ) : ℂ := (a - c) * (b - d) / ((a - d) * (b - c))

/-- Four different points of the plane lie on a generalised circle if and only if the bracket is
real. The point `a` is sent to `∞`. -/
lemma criterion {a b c d : ℂ} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) :
    OnCircle {(a : Plane), (b : Plane), (c : Plane), (d : Plane)} ↔ IsReal (br a b c d) := by
  have x := sub_ne_zero.mpr ab.symm
  have y := sub_ne_zero.mpr ac.symm
  have z := sub_ne_zero.mpr ad.symm
  have z' := sub_ne_zero.mpr ad
  have w := sub_ne_zero.mpr bc
  have w' := sub_ne_zero.mpr bc.symm
  have n : 1 / (b - a) ≠ 1 / (c - a) := by
    rw [Ne, div_eq_div_iff x y]; intro h; apply bc; linear_combination -h
  have n' := sub_ne_zero.mpr n
  rw [← moveOnCircle a]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rw [moveSelf, moveCoe ab.symm, moveCoe ac.symm, moveCoe ad.symm, lineCriterion n]
  have : (1 / (b - a) - 1 / (d - a)) / (1 / (b - a) - 1 / (c - a)) = br a b c d := by
    rw [br, div_eq_div_iff n' (mul_ne_zero z' w)]; field_simp; ring
  rw [this]

lemma brNe {a b c d : ℂ} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    br a b c d ≠ 0 := by
  simp [br, sub_eq_zero, ac, ad, bc, bd]

/-- The identity between the six brackets. -/
lemma identity {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℂ} (a₁ : z₁ ≠ w₁) (a₂ : z₂ ≠ w₂) (a₃ : z₃ ≠ w₃)
    (a₄ : z₄ ≠ w₄) (b₁ : z₂ ≠ z₃) (b₂ : z₄ ≠ z₁) (c₁ : w₃ ≠ w₂) (c₂ : w₁ ≠ w₄) :
    br z₁ w₂ z₂ w₁ * br z₃ w₄ z₄ w₃ / (br z₂ w₃ z₃ w₂ * br z₄ w₁ z₁ w₄) =
      br z₁ z₃ z₂ z₄ * br w₁ w₃ w₂ w₄ := by
  have a₁' := sub_ne_zero.mpr a₁
  have a₂' := sub_ne_zero.mpr a₂
  have a₃' := sub_ne_zero.mpr a₃
  have a₄' := sub_ne_zero.mpr a₄
  have b₁' := sub_ne_zero.mpr b₁
  have b₂' := sub_ne_zero.mpr b₂
  have c₁' := sub_ne_zero.mpr c₁
  have c₂' := sub_ne_zero.mpr c₂
  unfold br
  -- the products of the differences `z_j - w_j` agree after four changes of sign
  rw [← neg_sub z₂ w₂, ← neg_sub z₄ w₄, ← neg_sub z₃ w₃, ← neg_sub z₁ w₁, ← neg_sub z₂ z₃,
    ← neg_sub z₄ z₁]
  field_simp
  ring

/-- Step 1 for points of the plane. -/
lemma finite {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : ℂ}
    (n : [z₁, z₂, z₃, z₄, w₁, w₂, w₃, w₄].Nodup)
    (h₁ : OnCircle {(z₁ : Plane), (z₂ : Plane), (w₁ : Plane), (w₂ : Plane)})
    (h₂ : OnCircle {(z₂ : Plane), (z₃ : Plane), (w₂ : Plane), (w₃ : Plane)})
    (h₃ : OnCircle {(z₃ : Plane), (z₄ : Plane), (w₃ : Plane), (w₄ : Plane)})
    (h₄ : OnCircle {(z₄ : Plane), (z₁ : Plane), (w₄ : Plane), (w₁ : Plane)})
    (h₅ : OnCircle {(z₁ : Plane), (z₂ : Plane), (z₃ : Plane), (z₄ : Plane)}) :
    OnCircle {(w₁ : Plane), (w₂ : Plane), (w₃ : Plane), (w₄ : Plane)} := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at n
  obtain ⟨⟨a12, a13, a14, b11, b12, b13, b14⟩, ⟨a23, a24, b21, b22, b23, b24⟩,
    ⟨a34, b31, b32, b33, b34⟩, ⟨b41, b42, b43, b44⟩, ⟨c12, c13, c14⟩, ⟨c23, c24⟩, c34⟩ := n
  have r₁ : IsReal (br z₁ w₂ z₂ w₁) := (criterion b12 a12 b11 (Ne.symm b22)).mp
    (h₁.perm (by simp) (by simp) (by simp) (by simp))
  have r₃ : IsReal (br z₃ w₄ z₄ w₃) := (criterion b34 a34 b33 (Ne.symm b44)).mp
    (h₃.perm (by simp) (by simp) (by simp) (by simp))
  have r₂ : IsReal (br z₂ w₃ z₃ w₂) := (criterion b23 a23 b22 (Ne.symm b33)).mp
    (h₂.perm (by simp) (by simp) (by simp) (by simp))
  have r₄ : IsReal (br z₄ w₁ z₁ w₄) := (criterion b41 (Ne.symm a14) b44 (Ne.symm b11)).mp
    (h₄.perm (by simp) (by simp) (by simp) (by simp))
  have r₅ : IsReal (br z₁ z₃ z₂ z₄) := (criterion a13 a12 a14 (Ne.symm a23)).mp
    (h₅.perm (by simp) (by simp) (by simp) (by simp))
  have ne : br z₁ z₃ z₂ z₄ ≠ 0 := brNe a12 a14 (Ne.symm a23) a34
  have id := identity b11 b22 b33 b44 a23 (Ne.symm a14) (Ne.symm c23) c14
  have r₆ : IsReal (br w₁ w₃ w₂ w₄) := by
    rw [← mul_div_cancel_left₀ (br w₁ w₃ w₂ w₄) ne, ← id]
    exact ((r₁.mul r₃).div (r₂.mul r₄)).div r₅
  exact ((criterion c13 c12 c14 (Ne.symm c23)).mpr r₆).perm
    (by simp) (by simp) (by simp) (by simp)

/-- Part (a). A point of the plane different from the eight points is sent to `∞`. -/
theorem partA {z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Plane}
    (n : [z₁, z₂, z₃, z₄, w₁, w₂, w₃, w₄].Nodup)
    (h₁ : OnCircle {z₁, z₂, w₁, w₂}) (h₂ : OnCircle {z₂, z₃, w₂, w₃})
    (h₃ : OnCircle {z₃, z₄, w₃, w₄}) (h₄ : OnCircle {z₄, z₁, w₄, w₁})
    (h₅ : OnCircle {z₁, z₂, z₃, z₄}) : OnCircle {w₁, w₂, w₃, w₄} := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (t : Plane) ∉ [z₁, z₂, z₃, z₄, w₁, w₂, w₃, w₄] := by
    have f : ((fun t : ℂ => (t : Plane)) ⁻¹' {x | x ∈ [z₁, z₂, z₃, z₄, w₁, w₂, w₃, w₄]}).Finite :=
      (List.finite_toSet _).preimage (OnePoint.coe_injective.injOn)
    exact f.exists_notMem
  have fin (z : Plane) (h : (t : Plane) ≠ z) : ∃ x : ℂ, move t z = x := by
    induction z using OnePoint.rec with
    | infty => exact ⟨0, rfl⟩
    | coe x => exact ⟨_, moveCoe fun e => h (by rw [e])⟩
  have m := n.map (moveInj t)
  simp only [List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at ht
  obtain ⟨t₁, t₂, t₃, t₄, s₁, s₂, s₃, s₄⟩ := ht
  obtain ⟨x₁, e₁⟩ := fin _ t₁
  obtain ⟨x₂, e₂⟩ := fin _ t₂
  obtain ⟨x₃, e₃⟩ := fin _ t₃
  obtain ⟨x₄, e₄⟩ := fin _ t₄
  obtain ⟨y₁, f₁⟩ := fin _ s₁
  obtain ⟨y₂, f₂⟩ := fin _ s₂
  obtain ⟨y₃, f₃⟩ := fin _ s₃
  obtain ⟨y₄, f₄⟩ := fin _ s₄
  rw [← moveOnCircle t] at h₁ h₂ h₃ h₄ h₅ ⊢
  simp only [Set.image_insert_eq, Set.image_singleton, List.map_cons, List.map_nil, e₁, e₂, e₃,
    e₄, f₁, f₂, f₃, f₄] at h₁ h₂ h₃ h₄ h₅ m ⊢
  refine finite (List.Nodup.of_map (fun t : ℂ => (t : Plane)) ?_) h₁ h₂ h₃ h₄ h₅
  simpa only [List.map_cons, List.map_nil] using m

/-! ### Step 2: the triangle -/

/-- A point on two sides of a triangle is their common vertex. -/
lemma vertex {a b c x : ℂ} (h : ¬ Collinear ℝ {a, b, c}) (h₁ : x ∈ line[ℝ, a, b])
    (h₂ : x ∈ line[ℝ, a, c]) : x = a := by
  by_contra n
  apply h
  have l₁ : Collinear ℝ {a, x, b} := by
    have := collinear_insert_of_mem_affineSpan_pair h₁
    rwa [Set.insert_comm] at this
  have l₂ : Collinear ℝ {a, x, c} := by
    have := collinear_insert_of_mem_affineSpan_pair h₂
    rwa [Set.insert_comm] at this
  have b' : b ∈ line[ℝ, a, x] :=
    l₁.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm n)
  have c' : c ∈ line[ℝ, a, x] :=
    l₂.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm n)
  exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ a x) b' c'

/-- Three points on a line lie on a generalised circle with `∞`. -/
lemma sideCircle {b c d : ℂ} (n : b ≠ c) (h : d ∈ line[ℝ, b, c]) :
    OnCircle {∞, (b : Plane), (c : Plane), (d : Plane)} := by
  rw [lineCriterion n]
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have bc := sub_ne_zero.mpr n
  have : (b - AffineMap.lineMap b c t) / (b - c) = t := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, real_smul]; field_simp; ring
  rw [this, IsReal, ofReal_im]

/-- Part (b). -/
theorem partB {a b c d e f m o₁ o₂ : ℂ} {s₁ s₂ : ℝ} (tri : ¬ Collinear ℝ {a, b, c})
    (hd : d ∈ line[ℝ, b, c]) (he : e ∈ line[ℝ, c, a]) (hf : f ∈ line[ℝ, a, b])
    (nd : d ∉ ({a, b, c} : Set ℂ)) (ne : e ∉ ({a, b, c} : Set ℂ)) (nf : f ∉ ({a, b, c} : Set ℂ))
    (p₁ : 0 < s₁) (p₂ : 0 < s₂)
    (h₁ : {(a : Plane), (e : Plane), (f : Plane), (m : Plane)} ⊆ circle o₁ s₁)
    (h₂ : {(b : Plane), (f : Plane), (d : Plane), (m : Plane)} ⊆ circle o₂ s₂)
    (mf : m ≠ f) (nm : m ∉ ({a, b, c, d, e} : Set ℂ)) :
    OnCircle {(c : Plane), (d : Plane), (e : Plane), (m : Plane)} := by
  have t₁ : ¬ Collinear ℝ {b, a, c} := by rwa [Set.insert_comm]
  have t₂ : ¬ Collinear ℝ {c, a, b} := by rwa [Set.insert_comm, Set.pair_comm]
  have ab : a ≠ b := by rintro rfl; simp [collinear_pair] at tri
  have ac : a ≠ c := by rintro rfl; simp [collinear_pair] at t₁
  have bc : b ≠ c := by rintro rfl; simp [collinear_pair] at tri
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at nd ne nf nm
  -- the points on different sides are different
  have de : d ≠ e := by
    rintro rfl
    exact nd.2.2 (vertex t₂ he (by rwa [AffineSubspace.affineSpan_pair_comm] at hd))
  have df : d ≠ f := by
    rintro rfl
    exact nd.2.1 (vertex t₁ (by rwa [AffineSubspace.affineSpan_pair_comm] at hf) hd)
  have ef : e ≠ f := by
    rintro rfl
    exact ne.1 (vertex tri hf (by rwa [AffineSubspace.affineSpan_pair_comm] at he))
  have g₁ : OnCircle {(a : Plane), (e : Plane), (f : Plane), (m : Plane)} :=
    ⟨_, .inl ⟨_, _, p₁, rfl⟩, h₁⟩
  have g₂ : OnCircle {(b : Plane), (f : Plane), (d : Plane), (m : Plane)} :=
    ⟨_, .inl ⟨_, _, p₂, rfl⟩, h₂⟩
  have key := partA (z₁ := ∞) (z₂ := a) (z₃ := f) (z₄ := b) (w₁ := c) (w₂ := e) (w₃ := m)
    (w₄ := d) ?_
    ((sideCircle ac.symm he).perm (by simp) (by simp) (by simp) (by simp))
    (g₁.perm (by simp) (by simp) (by simp) (by simp))
    (g₂.perm (by simp) (by simp) (by simp) (by simp))
    ((sideCircle bc hd).perm (by simp) (by simp) (by simp) (by simp))
    ((sideCircle ab hf).perm (by simp) (by simp) (by simp) (by simp))
  · exact key.perm (by simp) (by simp) (by simp) (by simp)
  · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true, OnePoint.coe_eq_coe, OnePoint.infty_ne_coe]
    tauto

/-- geo.inversion.miquel.proof. Both parts. In (a) the points are in the extended plane. In (b)
`o₁, s₁` and `o₂, s₂` are the centres and radii of the circle through `a, e, f` and of the circle
through `b, f, d`. -/
theorem certificate :
    (∀ z₁ z₂ z₃ z₄ w₁ w₂ w₃ w₄ : Plane, [z₁, z₂, z₃, z₄, w₁, w₂, w₃, w₄].Nodup →
      OnCircle {z₁, z₂, w₁, w₂} → OnCircle {z₂, z₃, w₂, w₃} → OnCircle {z₃, z₄, w₃, w₄} →
      OnCircle {z₄, z₁, w₄, w₁} → OnCircle {z₁, z₂, z₃, z₄} → OnCircle {w₁, w₂, w₃, w₄}) ∧
    (∀ (a b c d e f m o₁ o₂ : ℂ) (s₁ s₂ : ℝ), ¬ Collinear ℝ {a, b, c} →
      d ∈ line[ℝ, b, c] → e ∈ line[ℝ, c, a] → f ∈ line[ℝ, a, b] →
      d ∉ ({a, b, c} : Set ℂ) → e ∉ ({a, b, c} : Set ℂ) → f ∉ ({a, b, c} : Set ℂ) →
      0 < s₁ → 0 < s₂ →
      {(a : Plane), (e : Plane), (f : Plane), (m : Plane)} ⊆ circle o₁ s₁ →
      {(b : Plane), (f : Plane), (d : Plane), (m : Plane)} ⊆ circle o₂ s₂ →
      m ≠ f → m ∉ ({a, b, c, d, e} : Set ℂ) →
      OnCircle {(c : Plane), (d : Plane), (e : Plane), (m : Plane)}) :=
  ⟨fun _ _ _ _ _ _ _ _ => partA, fun _ _ _ _ _ _ _ _ _ _ _ => partB⟩

end Arche.Lessons.CircleInversion.Miquel
