import Arche.Lessons.CircleInversion.Descartes
import Arche.Lessons.Next.N10Circles.SharedC
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! geo.circles.fourth-circle.proof: three circles that touch in three different points, and the
two circles that touch all three. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.FourthCircle

open Complex OnePoint Module
open CircleInversion.Shared CircleInversion.Touching CircleInversion.Coaxal
open CircleInversion.Descartes (eq_of_three)
open SharedC (Tri W mem_W)

/-! ### Touching and the product -/

/-- Two generalised circles touch exactly if the product of their vectors is `1` or `-1`
(geo.inversion.coaxal). -/
lemma touch_iff_form {u v : E} (hu : Oriented u) (hv : Oriented v) (hne : K u ≠ K v) :
    Touch (K u) (K v) ↔ form u v = 1 ∨ form u v = -1 := by
  obtain ⟨c2, c1, c0⟩ := count hu hv hne
  have e : (∃! z, z ∈ K u ∧ z ∈ K v) ↔ (K u ∩ K v).encard = 1 := by
    rw [Set.encard_eq_one]
    constructor
    · rintro ⟨z, hz, u⟩
      exact ⟨z, Set.ext fun y => ⟨fun h => u y h, fun h => by rw [Set.mem_singleton_iff.mp h]; exact hz⟩⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by change z ∈ K u ∩ K v; rw [hz]; rfl, fun y hy => by
        have : y ∈ K u ∩ K v := hy
        rwa [hz] at this⟩
  rw [Touch, e, ← abs_eq zero_le_one]
  refine ⟨fun h => ?_, fun h => ⟨hne, c1 h⟩⟩
  rcases lt_trichotomy |form u v| 1 with g | g | g
  · rw [c2 g] at h; norm_num at h
  · exact g
  · rw [c0 g] at h; norm_num at h

lemma touch_ne {A C : Set Plane} (h : Touch A C) : A ≠ C := h.1

/-- The form as a bilinear map. -/
def B : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ form form_add_left (fun c x y => form_smul_left c x y)
    (fun x y z => form_add_right y z x) (fun c x y => form_smul_right c y x)

@[simp] lemma B_apply (u v : E) : B u v = form u v := rfl

/-- `v₁, v₂, v₃` are oriented circles with the products `-1`. -/
abbrev Three (v₁ v₂ v₃ : E) : Prop := Tri B v₁ v₂ v₃

/-! ### Step 1, part (a) -/

/-- Two oriented circles with the product `-1`: the sum is a multiple of the vector of a common
point. -/
lemma sum_point {u v : E} (hu : Oriented u) (hv : Oriented v) (hne : K u ≠ K v)
    (h : form u v = -1) : ∃ (z : Plane) (t : ℝ), t ≠ 0 ∧ u + v = t • p z ∧ z ∈ K u ∧ z ∈ K v := by
  have uu : form u u = 1 := hu
  have vv : form v v = 1 := hv
  have iso : form (u + v) (u + v) = 0 := by
    rw [form_add_left, form_add_right, form_add_right, form_comm v u, uu, vv, h]; norm_num
  obtain ⟨z, t, e⟩ := exists_point iso
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e
    exact hne (by rw [eq_neg_of_add_eq_zero_left e, K_neg])
  refine ⟨z, t, ht, e, ?_, ?_⟩
  · have : form u (t • p z) = 0 := by rw [← e, form_add_right, uu, h]; norm_num
    rw [form_smul_right] at this
    exact (mul_eq_zero.mp this).resolve_left ht
  · have : form v (t • p z) = 0 := by rw [← e, form_add_right, vv, form_comm, h]; norm_num
    rw [form_smul_right] at this
    exact (mul_eq_zero.mp this).resolve_left ht

/-- If the products are `-1, -1, 1`, then the three circles have a common point. -/
lemma common_of_wrong_sign {v₁ v₂ v₃ : E} (o1 : Oriented v₁) (o2 : Oriented v₂) (o3 : Oriented v₃)
    (n12 : K v₁ ≠ K v₂) (n13 : K v₁ ≠ K v₃) (h12 : form v₁ v₂ = -1) (h13 : form v₁ v₃ = -1)
    (h23 : form v₂ v₃ = 1) : ∃ z, z ∈ K v₁ ∧ z ∈ K v₂ ∧ z ∈ K v₃ := by
  obtain ⟨z, t, ht, ex, z1, z2⟩ := sum_point o1 o2 n12 h12
  obtain ⟨z', t', ht', ey, z1', z3'⟩ := sum_point o1 o3 n13 h13
  have xy : form (v₁ + v₂) (v₁ + v₃) = 0 := by
    rw [form_add_left, form_add_right, form_add_right, form_comm v₂ v₁, h12, h13, h23,
      show form v₁ v₁ = 1 from o1]; norm_num
  -- both sums are orthogonal multiples of vectors of points, so the points are equal
  rw [ex, ey, form_smul_left, form_smul_right] at xy
  have := (mul_eq_zero.mp ((mul_eq_zero.mp xy).resolve_left ht)).resolve_left ht'
  rw [form_p_eq_zero] at this
  exact ⟨z, z1, z2, this ▸ z3'⟩

/-- A circle can be oriented so that its product with a touching one is `-1`. -/
lemma orient {v₁ : E} (o1 : Oriented v₁) {C : Set Plane} (hC : GenCircle C)
    (h : Touch (K v₁) C) : ∃ v, Oriented v ∧ K v = C ∧ form v₁ v = -1 := by
  obtain ⟨v, o, rfl⟩ := exists_oriented hC
  rcases (touch_iff_form o1 o h.1).mp h with g | g
  · exact ⟨-v, oriented_neg o, K_neg v, by rw [form_neg_right, g]⟩
  · exact ⟨v, o, rfl, g⟩

/-- The data of the theorem: three generalised circles that touch in the points `x, y, z`. -/
structure Data (K₁ K₂ K₃ : Set Plane) (x y z : Plane) : Prop where
  g1 : GenCircle K₁
  g2 : GenCircle K₂
  g3 : GenCircle K₃
  t12 : Touch K₁ K₂
  t13 : Touch K₁ K₃
  t23 : Touch K₂ K₃
  hx : x ∈ K₁ ∧ x ∈ K₂
  hy : y ∈ K₁ ∧ y ∈ K₃
  hz : z ∈ K₂ ∧ z ∈ K₃
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable {K₁ K₂ K₃ : Set Plane} {x y z : Plane}

lemma form_symm_B (u v : E) : B u v = B v u := form_comm u v

lemma exists_three (h : Data K₁ K₂ K₃ x y z) :
    ∃ v₁ v₂ v₃, Three v₁ v₂ v₃ ∧ K v₁ = K₁ ∧ K v₂ = K₂ ∧ K v₃ = K₃ := by
  obtain ⟨v₁, o1, rfl⟩ := exists_oriented h.g1
  obtain ⟨v₂, o2, rfl, h12⟩ := orient o1 h.g2 h.t12
  obtain ⟨v₃, o3, rfl, h13⟩ := orient o1 h.g3 h.t13
  refine ⟨v₁, v₂, v₃, ⟨form_symm_B, o1, o2, o3, h12, h13, ?_⟩, rfl, rfl, rfl⟩
  refine ((touch_iff_form o2 o3 h.t23.1).mp h.t23).resolve_left fun h23 => ?_
  obtain ⟨w, w1, w2, w3⟩ := common_of_wrong_sign o1 o2 o3 h.t12.1 h.t13.1 h12 h13 h23
  exact h.xy ((h.t12.2.unique h.hx ⟨w1, w2⟩).trans (h.t13.2.unique ⟨w1, w3⟩ h.hy))

lemma three_unique {v₁ v₂ v₃ w₁ w₂ w₃ : E} (h : Three v₁ v₂ v₃) (h' : Three w₁ w₂ w₃)
    (e1 : K v₁ = K w₁) (e2 : K v₂ = K w₂) (e3 : K v₃ = K w₃) :
    (w₁ = v₁ ∧ w₂ = v₂ ∧ w₃ = v₃) ∨ (w₁ = -v₁ ∧ w₂ = -v₂ ∧ w₃ = -v₃) := by
  have a := h'.h12
  have b := h'.h13
  have a' := h.h12
  have b' := h.h13
  simp only [B_apply] at a b a' b'
  rcases (K_eq_iff h.h11 h'.h11).mp e1 with rfl | rfl <;>
  rcases (K_eq_iff h.h22 h'.h22).mp e2 with rfl | rfl <;>
  rcases (K_eq_iff h.h33 h'.h33).mp e3 with rfl | rfl <;>
  simp only [form_neg_left, form_neg_right, a', b'] at a b <;>
  first
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl, rfl⟩
    | (exfalso; linarith)

/-! ### Step 2, part (b) -/

/-- The vectors `(k, w, -k)`. -/
def posPart : (ℝ × ℂ) →ₗ[ℝ] E where
  toFun x := (x.1, x.2, -x.1)
  map_add' x y := by ext <;> simp; ring
  map_smul' c x := by ext <;> simp

lemma posPart_injective : Function.Injective posPart := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun u : E => u.2.1) h
  exact Prod.ext h1 h2

lemma posPart_pos (x : ℝ × ℂ) (hx : x ≠ 0) : 0 < B (posPart x) (posPart x) := by
  have e : B (posPart x) (posPart x) = x.2.re ^ 2 + x.2.im ^ 2 + x.1 ^ 2 := by
    simp [form_eq, posPart]; ring
  rw [e]
  by_contra h
  apply hx
  have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.2.re, sq_nonneg x.2.im, sq_nonneg x.1]
  have h2 : x.2.re = 0 := by nlinarith [sq_nonneg x.2.re, sq_nonneg x.2.im, sq_nonneg x.1]
  have h3 : x.2.im = 0 := by nlinarith [sq_nonneg x.2.re, sq_nonneg x.2.im, sq_nonneg x.1]
  exact Prod.ext h1 (Complex.ext h2 h3)

/-- `d` is an oriented circle orthogonal to the three. -/
def Orth (v₁ v₂ v₃ d : E) : Prop :=
  Oriented d ∧ form d v₁ = 0 ∧ form d v₂ = 0 ∧ form d v₃ = 0

/-- The solutions of the three conditions form a line, and it is spanned by an oriented circle. -/
lemma exists_orth {v₁ v₂ v₃ : E} (h : Three v₁ v₂ v₃) : ∃ d, Orth v₁ v₂ v₃ d := by
  have dim : finrank ℝ (W B v₁ v₂ v₃) = 1 := by
    have := SharedC.finrank_W h
    have e : finrank ℝ E = 4 := by simp [Complex.finrank_real_complex]
    omega
  obtain ⟨⟨d₀, hd⟩, hne, -⟩ := finrank_eq_one_iff'.mp dim
  have hne' : d₀ ≠ 0 := fun e => hne (Subtype.ext e)
  have pos : 0 < form d₀ d₀ := SharedC.pos_W h posPart posPart_injective
    (by simp [Complex.finrank_real_complex]) posPart_pos hd hne'
  obtain ⟨h1, h2, h3⟩ := mem_W.mp hd
  simp only [B_apply] at h1 h2 h3
  refine ⟨(√(form d₀ d₀))⁻¹ • d₀, ?_, ?_, ?_, ?_⟩
  · rw [Oriented, form_smul_left, form_smul_right, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  all_goals rw [form_smul_left]; simp [h1, h2, h3]

/-- Every solution is a multiple of `d`. -/
lemma multiple {v₁ v₂ v₃ d : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d) {t : E}
    (h1 : form t v₁ = 0) (h2 : form t v₂ = 0) (h3 : form t v₃ = 0) : ∃ c : ℝ, t = c • d := by
  have dim : finrank ℝ (W B v₁ v₂ v₃) = 1 := by
    have := SharedC.finrank_W h
    have e : finrank ℝ E = 4 := by simp [Complex.finrank_real_complex]
    omega
  have hne : (⟨d, mem_W.mpr hd.2⟩ : W B v₁ v₂ v₃) ≠ 0 := by
    intro e
    have e' : d = 0 := congrArg Subtype.val e
    have := hd.1
    rw [Oriented, e'] at this
    simp [form_eq] at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp dim ⟨t, mem_W.mpr ⟨h1, h2, h3⟩⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

lemma orth_unique {v₁ v₂ v₃ d d' : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d)
    (hd' : Orth v₁ v₂ v₃ d') : d' = d ∨ d' = -d := by
  obtain ⟨c, rfl⟩ := multiple h hd hd'.2.1 hd'.2.2.1 hd'.2.2.2
  have := hd'.1
  rw [Oriented, form_smul_left, form_smul_right, show form d d = 1 from hd.1, mul_one] at this
  rcases mul_self_eq_one_iff.mp this with rfl | rfl
  · left; simp
  · right; simp

/-- The point of contact of two circles with the product `-1` is on every circle orthogonal to
both. -/
lemma contact_mem {u v d : E} (hu : Oriented u) (hv : Oriented v) (h : form u v = -1)
    (ht : Touch (K u) (K v)) (h1 : form d u = 0) (h2 : form d v = 0) {z : Plane}
    (hz : z ∈ K u ∧ z ∈ K v) : z ∈ K d := by
  obtain ⟨z', t, t0, e, z1, z2⟩ := sum_point hu hv ht.1 h
  obtain rfl := ht.2.unique hz ⟨z1, z2⟩
  have : form d (t • p z) = 0 := by rw [← e, form_add_right, h1, h2, add_zero]
  rw [form_smul_right] at this
  exact (mul_eq_zero.mp this).resolve_left t0

/-! ### Step 3, part (c) -/

lemma tri_perm {v₁ v₂ v₃ : E} (h : Three v₁ v₂ v₃) : Three v₂ v₃ v₁ :=
  ⟨h.symm, h.h22, h.h33, h.h11, h.h23, h.h21, h.h31⟩

lemma orth_perm {v₁ v₂ v₃ d : E} (h : Orth v₁ v₂ v₃ d) : Orth v₂ v₃ v₁ d :=
  ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩

/-- The products `-1, -1, 1` belong to `v₃` only. -/
lemma eq_third {v₁ v₂ v₃ d u : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d) (hu : Oriented u)
    (h1 : form u v₁ = -1) (h2 : form u v₂ = -1) (h3 : form u v₃ = 1) : u = v₃ := by
  have a := h.h31; have b := h.h32; have c := h.h33
  simp only [B_apply] at a b c
  obtain ⟨t, ht⟩ := multiple h hd (t := u - v₃) (by rw [form_sub_left, h1, a]; norm_num)
    (by rw [form_sub_left, h2, b]; norm_num) (by rw [form_sub_left, h3, c]; norm_num)
  have e : u = v₃ + t • d := by rw [← ht]; abel
  have := hu
  rw [Oriented, e, form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
    form_smul_right, form_smul_right, form_comm v₃ d, hd.2.2.2, c, show form d d = 1 from hd.1]
    at this
  have ht0 : t = 0 := by nlinarith
  rw [e, ht0]; simp

/-- The two vectors `v₁ + v₂ + v₃ ± 2 d`. -/
def uPlus (v₁ v₂ v₃ d : E) : E := v₁ + v₂ + v₃ + (2 : ℝ) • d
def uMinus (v₁ v₂ v₃ d : E) : E := v₁ + v₂ + v₃ - (2 : ℝ) • d

lemma form_sd {v₁ v₂ v₃ d : E} (hd : Orth v₁ v₂ v₃ d) : form (v₁ + v₂ + v₃) d = 0 := by
  rw [form_comm, form_add_right, form_add_right, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num

/-- Products of `s + t d`. -/
lemma products {v₁ v₂ v₃ d : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d) (t r : ℝ) :
    form (v₁ + v₂ + v₃ + t • d) v₁ = -1 ∧ form (v₁ + v₂ + v₃ + t • d) v₂ = -1 ∧
    form (v₁ + v₂ + v₃ + t • d) v₃ = -1 ∧
    form (v₁ + v₂ + v₃ + t • d) (v₁ + v₂ + v₃ + r • d) = -3 + t * r := by
  obtain ⟨s1, s2, s3, ss⟩ := h.sum
  simp only [B_apply] at s1 s2 s3 ss
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [form_add_left, form_smul_left, s1, hd.2.1]; norm_num
  · rw [form_add_left, form_smul_left, s2, hd.2.2.1]; norm_num
  · rw [form_add_left, form_smul_left, s3, hd.2.2.2]; norm_num
  · have sd := form_sd hd
    generalize v₁ + v₂ + v₃ = s at ss sd ⊢
    rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, ss, form_comm d, sd, show form d d = 1 from hd.1]; ring

/-- The products `-1, -1, -1` belong to the two vectors only. -/
lemma eq_plus_or_minus {v₁ v₂ v₃ d u : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d)
    (hu : Oriented u) (h1 : form u v₁ = -1) (h2 : form u v₂ = -1) (h3 : form u v₃ = -1) :
    u = uPlus v₁ v₂ v₃ d ∨ u = uMinus v₁ v₂ v₃ d := by
  obtain ⟨s1, s2, s3, -⟩ := h.sum
  simp only [B_apply] at s1 s2 s3
  obtain ⟨t, ht⟩ := multiple h hd (t := u - (v₁ + v₂ + v₃)) (by rw [form_sub_left, h1, s1]; norm_num)
    (by rw [form_sub_left, h2, s2]; norm_num) (by rw [form_sub_left, h3, s3]; norm_num)
  have e : u = v₁ + v₂ + v₃ + t • d := by rw [← ht]; abel
  have l := (products h hd t t).2.2.2
  rw [← e, show form u u = 1 from hu] at l
  have : (t - 2) * (t + 2) = 0 := by linarith
  rcases mul_eq_zero.mp this with g | g
  · left; rw [e, uPlus, show t = 2 by linarith]
  · right; rw [e, uMinus, show t = -2 by linarith, neg_smul]; abel

/-- A circle that touches all three is one of the two. -/
lemma touching_only {v₁ v₂ v₃ d u : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d)
    (hu : Oriented u) (t1 : Touch (K u) (K v₁)) (t2 : Touch (K u) (K v₂))
    (t3 : Touch (K u) (K v₃)) :
    K u = K (uPlus v₁ v₂ v₃ d) ∨ K u = K (uMinus v₁ v₂ v₃ d) := by
  -- the case that at least two signs are `-1`
  have all {u : E} (hu : Oriented u) (h1 : form u v₁ = -1) (h2 : form u v₂ = -1)
      (h3 : form u v₃ = -1) : K u = K (uPlus v₁ v₂ v₃ d) ∨ K u = K (uMinus v₁ v₂ v₃ d) :=
    (eq_plus_or_minus h hd hu h1 h2 h3).imp (congrArg K) (congrArg K)
  have hn := oriented_neg hu
  have p1 := tri_perm h
  have q1 := orth_perm hd
  have ng (v : E) {c : ℝ} (g : form u v = c) : form (-u) v = -c := by rw [form_neg_left, g]
  rcases (touch_iff_form hu h.h11 t1.1).mp t1 with g1 | g1 <;>
  rcases (touch_iff_form hu h.h22 t2.1).mp t2 with g2 | g2 <;>
  rcases (touch_iff_form hu h.h33 t3.1).mp t3 with g3 | g3
  · rw [← K_neg u]; exact all hn (ng _ g1) (ng _ g2) (ng _ g3)
  · refine absurd ?_ t3.1
    rw [← K_neg u, eq_third h hd hn (ng _ g1) (ng _ g2) (by rw [ng _ g3, neg_neg])]
  · refine absurd ?_ t2.1
    rw [← K_neg u, eq_third (tri_perm p1) (orth_perm q1) hn (ng _ g3) (ng _ g1)
      (by rw [ng _ g2, neg_neg])]
  · refine absurd ?_ t1.1
    rw [eq_third p1 q1 hu g2 g3 g1]
  · refine absurd ?_ t1.1
    rw [← K_neg u, eq_third p1 q1 hn (ng _ g2) (ng _ g3) (by rw [ng _ g1, neg_neg])]
  · refine absurd ?_ t2.1
    rw [eq_third (tri_perm p1) (orth_perm q1) hu g3 g1 g2]
  · refine absurd ?_ t3.1
    rw [eq_third h hd hu g1 g2 g3]
  · exact all hu g1 g2 g3

/-- A vector with the products `-1, -1, -1` belongs to a circle that touches all three. -/
lemma touch_of_products {v₁ v₂ v₃ u : E} (h : Three v₁ v₂ v₃) (hu : Oriented u)
    (h1 : form u v₁ = -1) (h2 : form u v₂ = -1) (h3 : form u v₃ = -1) :
    Touch (K u) (K v₁) ∧ Touch (K u) (K v₂) ∧ Touch (K u) (K v₃) := by
  -- `u` is not plus or minus one of the three
  have key {v w : E} (hv : Oriented v) (uv : form u v = -1) (uw : form u w = -1)
      (vw : form v w = -1) : Touch (K u) (K v) := by
    refine (touch_iff_form hu hv fun e => ?_).mpr (Or.inr uv)
    have vv : form v v = 1 := hv
    rcases (K_eq_iff hv hu).mp e.symm with rfl | rfl
    · linarith
    · rw [form_neg_left] at uw; linarith
  exact ⟨key h.h11 h1 h2 h.h12, key h.h22 h2 h1 h.h21, key h.h33 h3 h1 h.h31⟩

lemma uPlus_eq (v₁ v₂ v₃ d : E) : uPlus v₁ v₂ v₃ d = v₁ + v₂ + v₃ + (2 : ℝ) • d := rfl
lemma uMinus_eq (v₁ v₂ v₃ d : E) : uMinus v₁ v₂ v₃ d = v₁ + v₂ + v₃ + (-2 : ℝ) • d := by
  rw [uMinus, neg_smul]; abel

lemma uPlus_oriented {v₁ v₂ v₃ d : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d) :
    Oriented (uPlus v₁ v₂ v₃ d) := by
  rw [Oriented, uPlus_eq, (products h hd _ _).2.2.2]; norm_num
lemma uMinus_oriented {v₁ v₂ v₃ d : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d) :
    Oriented (uMinus v₁ v₂ v₃ d) := by
  rw [Oriented, uMinus_eq, (products h hd _ _).2.2.2]; norm_num

lemma plus_ne_minus {v₁ v₂ v₃ d : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d) :
    K (uPlus v₁ v₂ v₃ d) ≠ K (uMinus v₁ v₂ v₃ d) := by
  intro e
  have pm : form (uPlus v₁ v₂ v₃ d) (uMinus v₁ v₂ v₃ d) = -7 := by
    rw [uPlus_eq, uMinus_eq, (products h hd _ _).2.2.2]; norm_num
  have pp : form (uPlus v₁ v₂ v₃ d) (uPlus v₁ v₂ v₃ d) = 1 := uPlus_oriented h hd
  rcases (K_eq_iff (uPlus_oriented h hd) (uMinus_oriented h hd)).mp e with g | g
  · rw [g, pp] at pm; norm_num at pm
  · rw [g, form_neg_right, pp] at pm; norm_num at pm

/-- The reflection in `d` fixes the three vectors and exchanges the other two. -/
lemma reflection {v₁ v₂ v₃ d : E} (hd : Orth v₁ v₂ v₃ d) :
    sigma d v₁ = v₁ ∧ sigma d v₂ = v₂ ∧ sigma d v₃ = v₃ ∧
      sigma d (uPlus v₁ v₂ v₃ d) = uMinus v₁ v₂ v₃ d ∧
      sigma d (uMinus v₁ v₂ v₃ d) = uPlus v₁ v₂ v₃ d := by
  have dd : form d d = 1 := hd.1
  have fix {v : E} (h : form d v = 0) : sigma d v = v := by rw [sigma, form_comm, h]; simp
  refine ⟨fix hd.2.1, fix hd.2.2.1, fix hd.2.2.2, ?_, ?_⟩
  · rw [sigma, uPlus, form_add_left, form_sd hd, form_smul_left, dd, uMinus]; module
  · rw [sigma, uMinus, form_sub_left, form_sd hd, form_smul_left, dd, uPlus]; module

/-! ### Step 4, part (d) -/

/-- The square of the curvature of `d`. -/
lemma curvature_d {v₁ v₂ v₃ d : E} (h : Three v₁ v₂ v₃) (hd : Orth v₁ v₂ v₃ d) :
    d.1 ^ 2 = v₁.1 * v₂.1 + v₂.1 * v₃.1 + v₃.1 * v₁.1 := by
  set S := v₁.1 + v₂.1 + v₃.1 with hS
  set e : E := p ∞ with he
  have cur (v : E) : form v e = -v.1 / 2 := form_p_infty v
  -- the vector `e'` of the prose
  set f : E := (-(v₁.1 - S) / 4) • v₁ + (-(v₂.1 - S) / 4) • v₂ + (-(v₃.1 - S) / 4) • v₃ with hf
  set e' : E := f + (-d.1 / 2) • d with he'
  have dd : form d d = 1 := hd.1
  obtain ⟨c1, c2, c3⟩ := h.comb (-(v₁.1 - S) / 4) (-(v₂.1 - S) / 4) (-(v₃.1 - S) / 4)
  simp only [B_apply, ← hf] at c1 c2 c3
  have fd : form f d = 0 := by
    rw [hf, form_add_left, form_add_left, form_smul_left, form_smul_left, form_smul_left,
      form_comm _ d, form_comm _ d, form_comm _ d, hd.2.1, hd.2.2.1, hd.2.2.2]; ring
  have a1 : form (e - e') v₁ = 0 := by
    rw [form_sub_left, form_comm, cur, he', form_add_left, form_smul_left, c1, hd.2.1, hS]; ring
  have a2 : form (e - e') v₂ = 0 := by
    rw [form_sub_left, form_comm, cur, he', form_add_left, form_smul_left, c2, hd.2.2.1, hS]; ring
  have a3 : form (e - e') v₃ = 0 := by
    rw [form_sub_left, form_comm, cur, he', form_add_left, form_smul_left, c3, hd.2.2.2, hS]; ring
  have a4 : form (e - e') d = 0 := by
    rw [form_sub_left, form_comm, cur, he', form_add_left, form_smul_left, fd, dd]; ring
  have eq : e = e' := by
    obtain ⟨t, ht⟩ := multiple h hd a1 a2 a3
    rw [ht, form_smul_left, dd, mul_one] at a4
    rw [a4, zero_smul] at ht
    exact sub_eq_zero.mp ht
  have zero : form e' e = 0 := by rw [← eq]; exact form_p_self ∞
  rw [he', hf, form_add_left, form_add_left, form_add_left, form_smul_left, form_smul_left,
    form_smul_left, form_smul_left, cur, cur, cur, cur] at zero
  rw [hS] at zero
  linear_combination 4 * zero

/-- geo.circles.fourth-circle.proof. The circles `K₁, K₂, K₃` touch pairwise in the different
points `x, y, z`. The four parts (a), (b), (c), (d) come in this order; `Three v₁ v₂ v₃` says that
the vectors have length one and the products `-1`, and the curvature is the first entry. -/
theorem fourth_circle (h : Data K₁ K₂ K₃ x y z) :
    ((∃ v₁ v₂ v₃, Three v₁ v₂ v₃ ∧ K v₁ = K₁ ∧ K v₂ = K₂ ∧ K v₃ = K₃) ∧
      ∀ v₁ v₂ v₃ w₁ w₂ w₃, Three v₁ v₂ v₃ → Three w₁ w₂ w₃ → K v₁ = K₁ → K v₂ = K₂ → K v₃ = K₃ →
        K w₁ = K₁ → K w₂ = K₂ → K w₃ = K₃ →
        (w₁ = v₁ ∧ w₂ = v₂ ∧ w₃ = v₃) ∨ (w₁ = -v₁ ∧ w₂ = -v₂ ∧ w₃ = -v₃)) ∧
    ∀ v₁ v₂ v₃, Three v₁ v₂ v₃ → K v₁ = K₁ → K v₂ = K₂ → K v₃ = K₃ →
      (∃ d, Orth v₁ v₂ v₃ d) ∧
      ∀ d, Orth v₁ v₂ v₃ d →
        ((∀ d', Orth v₁ v₂ v₃ d' ↔ d' = d ∨ d' = -d) ∧
          ∀ C, GenCircle C ∧ x ∈ C ∧ y ∈ C ∧ z ∈ C ↔ C = K d) ∧
        ({C | GenCircle C ∧ C ≠ K₁ ∧ C ≠ K₂ ∧ C ≠ K₃ ∧ Touch C K₁ ∧ Touch C K₂ ∧ Touch C K₃} =
            {K (uPlus v₁ v₂ v₃ d), K (uMinus v₁ v₂ v₃ d)} ∧
          K (uPlus v₁ v₂ v₃ d) ≠ K (uMinus v₁ v₂ v₃ d) ∧
          Oriented (uPlus v₁ v₂ v₃ d) ∧ Oriented (uMinus v₁ v₂ v₃ d) ∧
          ∀ I, InversionIn (K d) I →
            I '' K (uPlus v₁ v₂ v₃ d) = K (uMinus v₁ v₂ v₃ d) ∧
            I '' K (uMinus v₁ v₂ v₃ d) = K (uPlus v₁ v₂ v₃ d) ∧
            I '' K₁ = K₁ ∧ I '' K₂ = K₂ ∧ I '' K₃ = K₃) ∧
        ((uPlus v₁ v₂ v₃ d).1 + (uMinus v₁ v₂ v₃ d).1 = 2 * (v₁.1 + v₂.1 + v₃.1) ∧
          0 ≤ v₁.1 * v₂.1 + v₂.1 * v₃.1 + v₃.1 * v₁.1 ∧
          ({(uPlus v₁ v₂ v₃ d).1, (uMinus v₁ v₂ v₃ d).1} : Set ℝ) =
            {v₁.1 + v₂.1 + v₃.1 + 2 * √(v₁.1 * v₂.1 + v₂.1 * v₃.1 + v₃.1 * v₁.1),
             v₁.1 + v₂.1 + v₃.1 - 2 * √(v₁.1 * v₂.1 + v₂.1 * v₃.1 + v₃.1 * v₁.1)}) := by
  refine ⟨⟨exists_three h, fun v₁ v₂ v₃ w₁ w₂ w₃ hv hw a1 a2 a3 b1 b2 b3 =>
    three_unique hv hw (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm)⟩, ?_⟩
  rintro v₁ v₂ v₃ hv rfl rfl rfl
  refine ⟨exists_orth hv, fun d hd => ⟨⟨fun d' => ⟨orth_unique hv hd, ?_⟩, fun C => ?_⟩,
    ⟨?_, plus_ne_minus hv hd, uPlus_oriented hv hd, uMinus_oriented hv hd, ?_⟩, ?_, ?_, ?_⟩⟩
  · rintro (rfl | rfl)
    · exact hd
    · exact ⟨oriented_neg hd.1, by rw [form_neg_left, hd.2.1, neg_zero],
        by rw [form_neg_left, hd.2.2.1, neg_zero], by rw [form_neg_left, hd.2.2.2, neg_zero]⟩
  · have dx : x ∈ K d := contact_mem hv.h11 hv.h22 hv.h12 h.t12 hd.2.1 hd.2.2.1 h.hx
    have dy : y ∈ K d := contact_mem hv.h11 hv.h33 hv.h13 h.t13 hd.2.1 hd.2.2.2 h.hy
    have dz : z ∈ K d := contact_mem hv.h22 hv.h33 hv.h23 h.t23 hd.2.2.1 hd.2.2.2 h.hz
    constructor
    · rintro ⟨gC, cx, cy, cz⟩
      exact eq_of_three gC (K_genCircle hd.1) h.xy h.xz h.yz ⟨cx, dx⟩ ⟨cy, dy⟩ ⟨cz, dz⟩
    · rintro rfl
      exact ⟨K_genCircle hd.1, dx, dy, dz⟩
  · ext C
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨gC, -, -, -, t1, t2, t3⟩
      obtain ⟨u, hu, rfl⟩ := exists_oriented gC
      exact touching_only hv hd hu t1 t2 t3
    · have conv {t : ℝ} (o : Oriented (v₁ + v₂ + v₃ + t • d)) :
          let C := K (v₁ + v₂ + v₃ + t • d)
          GenCircle C ∧ C ≠ K v₁ ∧ C ≠ K v₂ ∧ C ≠ K v₃ ∧ Touch C (K v₁) ∧ Touch C (K v₂) ∧
            Touch C (K v₃) := by
        obtain ⟨q1, q2, q3, -⟩ := products hv hd t 0
        obtain ⟨t1, t2, t3⟩ := touch_of_products hv o q1 q2 q3
        exact ⟨K_genCircle o, t1.1, t2.1, t3.1, t1, t2, t3⟩
      rintro (rfl | rfl)
      · exact conv (uPlus_oriented hv hd)
      · have o := uMinus_oriented hv hd
        rw [uMinus_eq] at o ⊢
        exact conv o
  · intro I hI
    obtain ⟨r1, r2, r3, r4, r5⟩ := reflection hd
    have im := fun v (hv : Oriented v) => ((touching hd.1 hI).1.2.2.2 v hv).2.1
    rw [im _ (uPlus_oriented hv hd), im _ (uMinus_oriented hv hd), im _ hv.h11, im _ hv.h22,
      im _ hv.h33, r1, r2, r3, r4, r5]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp [uPlus, uMinus]; ring
  · rw [← curvature_d hv hd]; positivity
  · rw [← curvature_d hv hd, Real.sqrt_sq_eq_abs]
    have a : (uPlus v₁ v₂ v₃ d).1 = v₁.1 + v₂.1 + v₃.1 + 2 * d.1 := by simp [uPlus]
    have b : (uMinus v₁ v₂ v₃ d).1 = v₁.1 + v₂.1 + v₃.1 - 2 * d.1 := by simp [uMinus]
    rw [a, b]
    rcases abs_choice d.1 with g | g <;> rw [g]
    rw [Set.pair_comm]; congr 1 <;> [ring; (congr 1; ring)]

end Arche.Lessons.Next.N10Circles.FourthCircle
end
