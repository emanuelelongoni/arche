import Arche.Lessons.GeoPlane.Reflect
import Arche.Lessons.GeoPlane.SphereTriangle
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-! Poincaré's theorem for a triangle on the unit sphere. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.PoincareSphere
open Set Metric Topology Real Reflect SphereTriangle
open scoped RealInnerProductSpace

/-- The vector product. -/
def cro (u v : E3) : E3 := !₂[u 1*v 2 - u 2*v 1, u 2*v 0 - u 0*v 2, u 0*v 1 - u 1*v 0]

lemma cro_apply (u v : E3) : cro u v 0 = u 1*v 2 - u 2*v 1 ∧ cro u v 1 = u 2*v 0 - u 0*v 2 ∧
    cro u v 2 = u 0*v 1 - u 1*v 0 := ⟨rfl, rfl, rfl⟩

lemma ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

/-- The products of `c × a` and `a × b`. -/
lemma cro_cro (a b c : E3) : ⟪cro c a, cro a b⟫ = ⟪a, b⟫ * ⟪a, c⟫ - ⟪b, c⟫ * ⟪a, a⟫ := by
  simp only [inner3, cro_apply]; ring

lemma cro_sq (a b : E3) : ⟪cro a b, cro a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫^2 := by
  simp only [inner3, cro_apply]; ring

variable (A : Fin 3 → E3)

def side (i : Fin 3) : E3 := cro (A (i+1)) (A (i+2))
/-- The volume spanned by the corners, with its sign. -/
def vol : ℝ := ⟪side A 0, A 0⟫
def wt (i : Fin 3) (x : E3) : ℝ := ⟪side A i, x⟫
/-- The unit normal of the plane of the side `i`, on the side of the corner `i`. -/
def nor (i : Fin 3) : E3 := (SignType.sign (vol A) / ‖side A i‖ : ℝ) • side A i
def ht (i : Fin 3) (x : E3) : ℝ := ⟪nor A i, x⟫

lemma ht_eq (i : Fin 3) (x : E3) : ht A i x = SignType.sign (vol A) / ‖side A i‖ * wt A i x := by
  rw [ht, nor, real_inner_smul_left, wt]

lemma wt_point (x : E3) : wt A 0 x • A 0 + wt A 1 x • A 1 + wt A 2 x • A 2 = vol A • x := by
  refine ext3 ?_ ?_ ?_ <;> simp [wt, vol, side, inner3, cro_apply] <;> ring

lemma wt_corner (i : Fin 3) : wt A i (A i) = vol A ∧ wt A i (A (i+1)) = 0 ∧ wt A i (A (i+2)) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;> simp [wt, vol, side, inner3, cro_apply] <;> ring

/-- The corners `A 0`, `A 1`, `A 2` of a spherical triangle. -/
structure Corners : Prop where
  one : ∀ i, ‖A i‖ = 1
  ind : LinearIndependent ℝ A

variable {A}
variable (T : Corners A)
include T

lemma Corners.triangle (i : Fin 3) : Triangle (A i) (A (i+1)) (A (i+2)) := by
  refine ⟨T.one _, T.one _, T.one _, ?_⟩
  have := T.ind.comp ![i, i+1, i+2] (by fin_cases i <;> decide)
  convert this using 1
  funext k; fin_cases k <;> rfl

lemma side_norm (i : Fin 3) : 0 < ‖side A i‖ ∧ ‖side A i‖ = √(1 - ⟪A (i+1), A (i+2)⟫^2) := by
  have h : ‖side A i‖ = √(1 - ⟪A (i+1), A (i+2)⟫^2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, side, cro_sq, sq_one (T.one _),
      sq_one (T.one _), one_mul]
  refine ⟨?_, h⟩
  rw [h]
  have := (T.triangle (i+1)).pos.1
  rw [show i+1+1 = i+2 by fin_cases i <;> rfl] at this
  exact Real.sqrt_pos.mpr (by linarith)

lemma vol_ne : vol A ≠ 0 := by
  intro h
  have k := wt_point A (side A 0)
  rw [h, zero_smul] at k
  have := Fintype.linearIndependent_iff.mp T.ind (fun i => wt A i (side A 0)) (by
    rw [Fin.sum_univ_three]; exact k) 0
  simp only [wt, real_inner_self_eq_norm_sq] at this
  have p := (side_norm T 0).1
  exact absurd this (by positivity)

lemma sign_sq : ((SignType.sign (vol A) : ℝ))^2 = 1 := by
  rcases lt_or_gt_of_ne (vol_ne T) with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num

lemma sign_vol : (SignType.sign (vol A) : ℝ) * vol A = |vol A| := by
  rcases lt_or_gt_of_ne (vol_ne T) with h | h
  · rw [sign_neg h, abs_of_neg h]; norm_num
  · rw [sign_pos h, abs_of_pos h]; norm_num

lemma ht_zero {i : Fin 3} {x : E3} : ht A i x = 0 ↔ wt A i x = 0 := by
  have h : (SignType.sign (vol A) / ‖side A i‖ : ℝ) ≠ 0 :=
    div_ne_zero (fun k => by have := sign_sq T; rw [k] at this; norm_num at this) (side_norm T i).1.ne'
  rw [ht_eq, mul_eq_zero, or_iff_right h]

lemma ht_wt (i : Fin 3) (x : E3) : ‖side A i‖ * ht A i x / |vol A| = wt A i x / vol A := by
  have a := vol_ne T
  have b := (side_norm T i).1
  have c := abs_pos.mpr a
  rw [div_eq_div_iff c.ne' a, ht_eq, ← sign_vol T]; field_simp

lemma nor_one (i : Fin 3) : ⟪nor A i, nor A i⟫ = 1 := by
  have b := (side_norm T i).1
  rw [nor, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have := sign_sq T
  field_simp; exact this

/-- The product of two normals is minus the cosine of the angle between the sides. -/
lemma nor_next (i : Fin 3) :
    ⟪nor A i, nor A (i+1)⟫ = -cos (angle (A (i+2)) (A (i+2+1)) (A (i+2+2))) := by
  have a := (side_norm T i).1
  have b := (side_norm T (i+1)).1
  have s := sign_sq T
  have e1 : i+2+1 = i := by fin_cases i <;> rfl
  have e2 : i+2+2 = i+1 := by fin_cases i <;> rfl
  have e3 : i+1+1 = i+2 := by fin_cases i <;> rfl
  have e4 : i+1+2 = i := by fin_cases i <;> rfl
  have n1 := (side_norm T i).2
  have n2 := (side_norm T (i+1)).2
  rw [e3, e4] at n2
  rw [e1, e2, angle, InnerProductGeometry.cos_angle, tangent_inner (T.one _), tangent_norm (T.one _) (T.one _),
    tangent_norm (T.one _) (T.one _), ← n2, real_inner_comm (A (i+1)) (A (i+2)), ← n1, nor, nor,
    real_inner_smul_left, real_inner_smul_right]
  have c : ⟪side A i, side A (i+1)⟫ = ⟪A (i+2), A i⟫ * ⟪A (i+1), A (i+2)⟫ - ⟪A i, A (i+1)⟫ := by
    rw [side, side, e3, e4, cro_cro, sq_one (T.one _), mul_one, real_inner_comm (A (i+1)) (A (i+2))]
  rw [c]
  field_simp
  rw [s]; ring

/-- The reflection of the space in the plane of the side `i`. -/
def mir (A : Fin 3 → E3) (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 := (Submodule.span ℝ {A (i+1), A (i+2)}).reflection

omit T in
lemma mir_mir (i : Fin 3) (x : E3) : mir A i (mir A i x) = x := Submodule.reflection_reflection _ x

lemma mem_span {i : Fin 3} {x : E3} : ht A i x = 0 ↔ x ∈ Submodule.span ℝ {A (i+1), A (i+2)} := by
  rw [ht_zero T]
  constructor
  · intro h
    have e : wt A (i+1) x • A (i+1) + wt A (i+2) x • A (i+2) = vol A • x := by
      rw [← wt_point A x]
      have : ∀ f : Fin 3 → E3, f 0 + f 1 + f 2 = f i + f (i+1) + f (i+2) := fun f => by
        fin_cases i <;> simp <;> abel
      rw [this fun k => wt A k x • A k, h, zero_smul, zero_add]
    rw [show x = (vol A)⁻¹ • (vol A • x) by rw [smul_smul, inv_mul_cancel₀ (vol_ne T), one_smul], ← e]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
  · intro h
    obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.mp h
    have := wt_corner A i
    simp only [wt] at this ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, this.2.1, this.2.2]; ring

lemma mir_ht (i : Fin 3) (x : E3) : mir A i x = x - (2 * ht A i x) • nor A i := by
  have hy : ht A i (x - ht A i x • nor A i) = 0 := by
    have e : ht A i (x - ht A i x • nor A i) = ht A i x - ht A i x * ⟪nor A i, nor A i⟫ := by
      rw [← real_inner_smul_right]; exact inner_sub_right _ _ _
    rw [e, nor_one T]; ring
  have a := Submodule.reflection_mem_subspace_eq_self ((mem_span T).mp hy)
  have b : nor A i ∈ (Submodule.span ℝ {A (i+1), A (i+2)})ᗮ := by
    rw [Submodule.mem_orthogonal']
    exact fun u hu => (mem_span T).mpr hu
  have c := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg b
  have d : mir A i (x - ht A i x • nor A i) + ht A i x • mir A i (nor A i) = mir A i x := by
    rw [← map_smul, ← map_add, sub_add_cancel]
  rw [← d]; unfold mir; rw [a, c]; module

lemma ht_reflect (i j : Fin 3) (x : E3) :
    ht A j (mir A i x) = ht A j x - 2 * ⟪nor A i, nor A j⟫ * ht A i x := by
  rw [mir_ht T]
  unfold ht
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (nor A i)]
  ring

omit T
/-- The unit sphere, with the distance of the space. -/
abbrev S := sphere (0 : E3) 1

lemma S_norm (x : S) : ‖(x : E3)‖ = 1 := by simp

/-- An orthogonal map as an isometry of the sphere. -/
def onS (g : E3 ≃ₗᵢ[ℝ] E3) : S ≃ᵢ S where
  toFun x := ⟨g x, by simp⟩
  invFun x := ⟨g.symm x, by simp⟩
  left_inv x := Subtype.ext (g.symm_apply_apply _)
  right_inv x := Subtype.ext (g.apply_symm_apply _)
  isometry_toFun := Isometry.of_dist_eq fun x y => g.dist_map x y

/-- The triangle with its interior: the points of the sphere in the cone of the corners. -/
def tri (A : Fin 3 → E3) : Set S := {x | ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧ (x : E3) = ∑ i, c i • A i}

include T
lemma ht_comb (c : Fin 3 → ℝ) (i : Fin 3) : ‖side A i‖ * ht A i (∑ k, c k • A k) = c i * |vol A| := by
  have e : wt A i (∑ k, c k • A k) = c i * vol A := by
    have h : wt A i (∑ k, c k • A k) = ∑ k, c k * wt A i (A k) := by
      simp only [wt, inner_sum, real_inner_smul_right]
    have p : ∀ f : Fin 3 → ℝ, ∑ k, f k = f i + f (i+1) + f (i+2) := fun f => by
      rw [Fin.sum_univ_three]; fin_cases i <;> simp <;> ring
    rw [h, p, (wt_corner A i).1, (wt_corner A i).2.1, (wt_corner A i).2.2]; ring
  have := ht_wt T i (∑ k, c k • A k)
  rw [e, mul_div_cancel_right₀ _ (vol_ne T), div_eq_iff (abs_pos.mpr (vol_ne T)).ne'] at this
  exact this

lemma mem_tri {x : S} : (∀ i, 0 ≤ ht A i x) ↔ x ∈ tri A := by
  constructor
  · intro h
    refine ⟨fun i => wt A i x / vol A, fun i => ?_, ?_⟩
    · change 0 ≤ wt A i x / vol A
      rw [← ht_wt T]; exact div_nonneg (mul_nonneg (norm_nonneg _) (h i)) (abs_nonneg _)
    · refine smul_right_injective E3 (vol_ne T) ?_
      simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ (vol_ne T)]
      rw [Fin.sum_univ_three, wt_point]
  · rintro ⟨c, hc, e⟩ i
    rw [e]
    have := ht_comb T c i
    exact nonneg_of_mul_nonneg_right (this ▸ mul_nonneg (hc i) (abs_nonneg _)) (side_norm T i).1

lemma zero_of (x : E3) (h : ∀ i, ht A i x = 0) : x = 0 := by
  have k := wt_point A x
  rw [(ht_zero T).mp (h 0), (ht_zero T).mp (h 1), (ht_zero T).mp (h 2)] at k
  simp only [zero_smul, add_zero] at k
  exact (smul_eq_zero.mp k.symm).resolve_left (vol_ne T)

/-- The triangle is the image of a convex set under `x ↦ x/‖x‖`. -/
lemma path : IsPathConnected {x : S | ∀ i, 0 ≤ ht A i x} := by
  let K : Set E3 := {x | (∀ i, 0 ≤ ht A i x) ∧ 0 < ∑ i, ht A i x}
  have lin : ∀ i (p q : ℝ) (x y : E3), ht A i (p • x + q • y) = p * ht A i x + q * ht A i y := by
    intro i p q x y; rw [ht, inner_add_right, real_inner_smul_right, real_inner_smul_right]; rfl
  have conv : Convex ℝ K := by
    intro x hx y hy p q hp hq hpq
    refine ⟨fun i => ?_, ?_⟩
    · rw [lin]; exact add_nonneg (mul_nonneg hp (hx.1 i)) (mul_nonneg hq (hy.1 i))
    · simp only [lin, Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases hp.eq_or_lt with h | h
      · rw [← h] at hpq ⊢
        have : q = 1 := by linarith
        rw [this]; linarith [hy.2]
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx.2) (mul_nonneg hq hy.2.le)
  have ne : ∀ x ∈ K, x ≠ 0 := by
    rintro x hx rfl
    have := hx.2
    simp [ht] at this
  have inK : ∀ x : E3, x ≠ 0 → (∀ i, 0 ≤ ht A i x) → x ∈ K := fun x hx h => by
    refine ⟨h, lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h i) fun k => hx ?_⟩
    exact zero_of T x fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).mp k.symm i (Finset.mem_univ i)
  have nonempty : K.Nonempty := by
    refine ⟨A 0, inK _ (T.ind.ne_zero 0) fun i => ?_⟩
    have := ht_comb T (Pi.single 0 1) i
    rw [show ∑ k, (Pi.single 0 1 : Fin 3 → ℝ) k • A k = A 0 by simp] at this
    refine nonneg_of_mul_nonneg_right (this ▸ mul_nonneg ?_ (abs_nonneg _)) (side_norm T i).1
    fin_cases i <;> simp
  rw [IsInducing.subtypeVal.isPathConnected_iff]
  have im : Subtype.val '' {x : S | ∀ i, 0 ≤ ht A i x} = (fun x : E3 => ‖x‖⁻¹ • x) '' K := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, inK x (fun h => by have := S_norm x; rw [h, norm_zero] at this; norm_num at this) hx, by
        change ‖(x:E3)‖⁻¹ • (x:E3) = x
        rw [S_norm, inv_one, one_smul]⟩
    · rintro ⟨x, hx, rfl⟩
      have p := norm_pos_iff.mpr (ne x hx)
      refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, p.ne']⟩, fun i => ?_, rfl⟩
      change 0 ≤ ht A i (‖x‖⁻¹ • x)
      rw [ht, real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr p.le) (hx.1 i)
  rw [im]
  refine (conv.isPathConnected nonempty).image' ?_
  exact (continuousOn_id.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (ne x hx)).smul continuousOn_id

/-- The triangle with the reflections in the great circles of its sides. -/
def data (N : Fin 3 → ℕ) (hN : ∀ k, 2 ≤ N k)
    (ang : ∀ k, angle (A k) (A (k+1)) (A (k+2)) = π / N k) : Data S (cox N hN) where
  φ i x := ht A i x
  s i := onS (mir A i)
  cont i := by unfold ht; fun_prop
  two i j h := by rw [cox_apply h]; exact hN _
  neg i x := by
    change ht A i (mir A i x) = _
    rw [ht_reflect T, nor_one T]; ring
  mix i j h x := by
    change ht A j (mir A i x) = _
    rw [ht_reflect T, cox_apply h]
    have next : ∀ i, ⟪nor A i, nor A (i+1)⟫ = -cos (π / N (i+2)) := fun i => by rw [nor_next T, ang]
    have cs : ∀ i j : Fin 3, i ≠ j → (j = i+1 ∧ third i j = i+2) ∨ (i = j+1 ∧ third i j = j+2) := by decide
    rcases cs i j h with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [e, next]; ring
    · rw [e, real_inner_comm, next]; ring
  fix i x h := Subtype.ext (by
    change mir A i x = x
    rw [mir_ht T, h]; simp)
  invol i x := Subtype.ext (mir_mir i x)
  sep i j h := by
    have cs : ∀ i j : Fin 3, i ≠ j → (third i j = i+1 ∨ third i j = i+2) ∧ (third i j = j+1 ∨ third i j = j+2) ∧
      ∀ l, l = i ∨ l = j ∨ l = third i j := by decide
    obtain ⟨a, b, c⟩ := cs i j h
    have zero : ∀ i k : Fin 3, k = i+1 ∨ k = i+2 → ht A i (A k) = 0 := by
      rintro i k (rfl | rfl)
      · exact (ht_zero T).mpr (wt_corner A i).2.1
      · exact (ht_zero T).mpr (wt_corner A i).2.2
    refine ⟨⟨A (third i j), by simp [T.one]⟩, zero i _ a, zero j _ b, fun x y hi hj hd => ?_⟩
    -- the products with the corner agree
    have pr : ⟪(x : E3), A (third i j)⟫ = ⟪(y : E3), A (third i j)⟫ := by
      have d : ‖(x : E3) - A (third i j)‖ = ‖(y : E3) - A (third i j)‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact hd
      have d := congrArg (·^2) d
      simp only [norm_sub_sq_real, S_norm] at d
      linarith
    set v : E3 := x - y with hv
    have sub : ∀ l, ht A l x = ht A l y → wt A l v = 0 := fun l e => (ht_zero T).mp (by
      rw [ht, hv, inner_sub_right]; exact sub_eq_zero.mpr e)
    have wi := sub i hi
    have wj := sub j hj
    have pv : ⟪A (third i j), v⟫ = 0 := by
      rw [hv, inner_sub_right, real_inner_comm, pr, real_inner_comm, sub_self]
    have k := congrArg (fun u => ⟪u, v⟫) (wt_point A v)
    simp only [inner_add_left, real_inner_smul_left] at k
    have z : ∀ l, wt A l v * ⟪A l, v⟫ = 0 := fun l => by
      rcases c l with rfl | rfl | rfl
      · rw [wi, zero_mul]
      · rw [wj, zero_mul]
      · rw [pv, mul_zero]
    rw [z, z, z, add_zero, add_zero] at k
    have := inner_self_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left (vol_ne T))
    exact Subtype.ext (sub_eq_zero.mp this)
  compact := by
    refine IsClosed.isCompact ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by unfold ht; fun_prop)
  path := path T
  side i := by
    refine ⟨⟨A (i+1), by simp [T.one]⟩, (mem_tri T).mpr ⟨Pi.single (i+1) 1, fun k => ?_, ?_⟩,
      (ht_zero T).mpr (wt_corner A i).2.1⟩
    · by_cases h : k = i+1
      · subst h; simp
      · simp [h]
    · change A (i+1) = _
      rw [Finset.sum_eq_single (i+1)] <;> simp +contextual
  inner := by
    let x : E3 := ∑ i, (1:ℝ) • A i
    have hx : ∀ i, 0 < ht A i x := fun i => by
      have := ht_comb T (fun _ => 1) i
      have p : 0 < ‖side A i‖ * ht A i x := by
        rw [this, one_mul]; exact abs_pos.mpr (vol_ne T)
      exact pos_of_mul_pos_right p (norm_nonneg _)
    have p : 0 < ‖x‖ := norm_pos_iff.mpr fun h => by
      have := hx 0
      rw [h, ht, inner_zero_right] at this; exact lt_irrefl _ this
    refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, p.ne']⟩, fun i => ?_⟩
    change 0 < ht A i (‖x‖⁻¹ • x)
    rw [ht, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr p) (hx i)
  corner x := by
    by_contra! h
    have := S_norm x
    rw [zero_of T x h, norm_zero] at this
    norm_num at this

/-- Near a point of the great circle of a side there are points on the other side of it. -/
lemma thin (i : Fin 3) (x : S) (hx : ht A i x = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ ball x ε, ht A i (y : S) < 0 := by
  have n1 := nor_one T i
  have xx := sq_one (S_norm x)
  have nx : ⟪nor A i, (x : E3)⟫ = 0 := hx
  have xn : ⟪(x : E3), nor A i⟫ = 0 := by rw [real_inner_comm]; exact hx
  let f : ℝ → E3 := fun t => cos t • (x : E3) - sin t • nor A i
  have cf : Continuous f := by fun_prop
  have f0 : f 0 = x := by simp [f]
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ ball (x : E3) ε :=
    nhdsWithin_le_nhds (cf.continuousAt.preimage_mem_nhds (by rw [f0]; exact ball_mem_nhds _ hε))
  obtain ⟨t, ht1, ht2⟩ := (near.and (Ioo_mem_nhdsGT pi_pos)).exists
  have u : ⟪f t, f t⟫ = 1 := by
    simp only [f, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, n1, xx, nx, xn]
    linear_combination sin_sq_add_cos_sq t
  have u1 : ‖f t‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at u
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp u
  refine ⟨⟨f t, by simp [u1]⟩, ht1, ?_⟩
  change ⟪nor A i, f t⟫ < 0
  simp only [f, inner_sub_right, real_inner_smul_right, nx, n1]
  linarith [sin_pos_of_mem_Ioo ht2]

/-- Poincaré's theorem on the unit sphere. The corners are `A 0`, `A 1`, `A 2`, the side `i` lies on
the great circle through the two other corners, and the angle at `A k` is `π / N k`. -/
theorem poincare (N : Fin 3 → ℕ) (hN : ∀ k, 2 ≤ N k)
    (ang : ∀ k, angle (A k) (A (k+1)) (A (k+2)) = π / N k) :
    Tiles (tri A) (fun i => onS (mir A i))
      (fun i => {x : S | (x : E3) ∈ Submodule.span ℝ {A (i+1), A (i+2)}}) (cox N hN) := by
  have : LocallyPathConnectedSpace S := by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have sc : SimplyConnectedSpace S := TauCeti.simplyConnectedSpace_sphere_euclideanSpace_add_three 0
  have R := (data T N hN ang).tiles (thin T)
  have e1 : (data T N hN ang).tri = tri A := by ext x; exact mem_tri T
  have e2 : (fun i => {x | (data T N hN ang).φ i x = 0}) =
      fun i => {x : S | (x : E3) ∈ Submodule.span ℝ {A (i+1), A (i+2)}} := by
    funext i; ext x; exact mem_span T
  rw [e1, e2] at R
  exact R

end Arche.Lessons.GeoPlane.PoincareSphere
