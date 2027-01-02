import Arche.Lessons.Next.N10Roads.SharedC
import Arche.Lessons.GeoPlane.SphereArea
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Certificate for `geo.roads.summits.proof`. The area is Mathlib's surface measure on the unit
sphere of `ℝ³`. -/

namespace Arche.Lessons.Next.N10Roads.Summits
open Set Real MeasureTheory Metric SharedC
open scoped RealInnerProductSpace Pointwise
noncomputable section

/-- The unit sphere. -/
abbrev S := sphere (0 : E3) 1

/-- The area on the unit sphere. -/
def area : Measure S := (volume : Measure E3).toSphere

instance : IsFiniteMeasure area := by unfold area; infer_instance

lemma area_pos : 0 < area.real univ := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  rw [Measure.measure_univ_pos]
  exact Measure.toSphere_ne_zero _

/-! ### The great circles -/

/-- The directions perpendicular to `a` have the area `0`. -/
lemma circle_null {a : E3} (ha : a ≠ 0) : area {e : S | ⟪a, (e : E3)⟫ = 0} = 0 :=
  GeoPlane.SphereArea.circle_null ha

/-! ### Step 1: the lunes -/

/-- The two lunes on which `⟨a,e⟩` and `⟨b,e⟩` have different signs. -/
def lunes (a b : E3) : Set S := {e | ⟪a, (e : E3)⟫ * ⟪b, (e : E3)⟫ < 0}

lemma lunes_meas (a b : E3) : MeasurableSet (lunes a b) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- A turn of the sphere keeps the area of the lunes. -/
lemma lunes_turn (g : E3 ≃ₗᵢ[ℝ] E3) (a b : E3) : area (lunes (g a) (g b)) = area (lunes a b) := by
  have : lunes (g a) (g b) = GeoPlane.PoincareSphere.onS g '' lunes a b := by
    ext e
    constructor
    · intro h
      refine ⟨(GeoPlane.PoincareSphere.onS g).symm e, ?_, IsometryEquiv.apply_symm_apply _ _⟩
      obtain ⟨x, rfl⟩ := (GeoPlane.PoincareSphere.onS g).surjective e
      rw [IsometryEquiv.symm_apply_apply]
      have h : ⟪g a, g (x : E3)⟫ * ⟪g b, g (x : E3)⟫ < 0 := h
      rwa [g.inner_map_map, g.inner_map_map] at h
    · rintro ⟨x, h, rfl⟩
      change ⟪g a, g (x : E3)⟫ * ⟪g b, g (x : E3)⟫ < 0
      rw [g.inner_map_map, g.inner_map_map]; exact h
  rw [this]
  exact GeoPlane.SphereArea.keeps_onS g _ (lunes_meas a b)

/-- The angles `t` of one full turn for which `cos t` and `cos (t+α)` have different signs form two
intervals of the length `α`. -/
lemma arcs {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) :
    (∫ t in (-(3*π/2))..(-(3*π/2) + 2*π), if cos t * cos (t+α) < 0 then (1:ℝ) else 0) = 2*α := by
  have e : EqOn (fun t => if cos t * cos (t+α) < 0 then (1:ℝ) else 0)
      ((Ioo (-(π/2)-α) (-(π/2)) ∪ Ioo (π/2-α) (π/2)).indicator 1)
      (Ioo (-(3*π/2)) (-(3*π/2) + 2*π)) := by
    rintro t ⟨a, b⟩
    dsimp only
    have key : cos t * cos (t+α) < 0 ↔ t ∈ Ioo (-(π/2)-α) (-(π/2)) ∪ Ioo (π/2-α) (π/2) := by
      rcases lt_trichotomy t (-(π/2)) with h | h | h
      · have c : cos t < 0 := by
          rw [← cos_add_two_pi]; exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
        rw [mul_neg_iff]
        constructor
        · rintro (⟨k, -⟩ | ⟨-, k⟩)
          · linarith
          · left; refine ⟨?_, h⟩
            by_contra! l
            have := cos_nonpos_of_pi_div_two_le_of_le (x := t+α+2*π) (by linarith) (by linarith)
            rw [cos_add_two_pi] at this; linarith
        · rintro (⟨k, -⟩ | ⟨k, -⟩)
          · exact Or.inr ⟨c, cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
          · linarith
      · subst h
        simp; intro; linarith
      · have c : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [mul_neg_iff]
        constructor
        · rintro (⟨-, k⟩ | ⟨k, -⟩)
          · right; refine ⟨?_, by linarith⟩
            by_contra! l
            have := cos_nonneg_of_mem_Icc (x := t+α) ⟨by linarith, by linarith⟩
            linarith
          · linarith
        · rintro (⟨-, k⟩ | ⟨k, -⟩)
          · linarith
          · exact Or.inl ⟨c, cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)⟩
    by_cases k : cos t * cos (t+α) < 0
    · rw [ite_eq_left k, indicator_of_mem (key.mp k)]; rfl
    · rw [ite_eq_right k, indicator_of_notMem (fun m => k (key.mpr m))]
  have m : MeasurableSet (Ioo (-(π/2)-α) (-(π/2)) ∪ Ioo (π/2-α) (π/2)) :=
    measurableSet_Ioo.union measurableSet_Ioo
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo e, integral_indicator_one m,
    measureReal_restrict_apply m, inter_eq_left.mpr,
    measureReal_union (by rw [Set.disjoint_left]; rintro x ⟨-, h⟩ ⟨h', -⟩; linarith) measurableSet_Ioo,
    Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
  · ring
  · rintro x (⟨h, h'⟩ | ⟨h, h'⟩) <;> constructor <;> linarith

/-- The same count for `X cos θ + Y sin θ` in place of `cos θ`. -/
lemma arcs_shift {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ π) {X Y : ℝ} (h : ¬ (X = 0 ∧ Y = 0)) :
    (∫ θ in (0:ℝ)..(2*π), if (X * cos θ + Y * sin θ) * (X * cos (θ+α) + Y * sin (θ+α)) < 0
      then (1:ℝ) else 0) = 2*α := by
  let z : ℂ := ⟨X, Y⟩
  have hz : z ≠ 0 := fun k => h ⟨congrArg Complex.re k, congrArg Complex.im k⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hX : X = ‖z‖ * cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hY : Y = ‖z‖ * sin z.arg := (Complex.norm_mul_sin_arg z).symm
  let g : ℝ → ℝ := fun t => if cos t * cos (t+α) < 0 then (1:ℝ) else 0
  have e : (fun θ => if (X * cos θ + Y * sin θ) * (X * cos (θ+α) + Y * sin (θ+α)) < 0
      then (1:ℝ) else 0) = fun θ => g (θ - z.arg) := by
    funext θ
    have k : ∀ s, X * cos s + Y * sin s = ‖z‖ * cos (s - z.arg) := by
      intro s; rw [cos_sub]; nth_rw 1 [hX, hY]; ring
    simp only [g, k]
    congr 1
    rw [show ‖z‖ * cos (θ - z.arg) * (‖z‖ * cos (θ+α-z.arg)) =
      ‖z‖^2 * (cos (θ - z.arg) * cos (θ - z.arg + α)) by
        rw [show θ+α-z.arg = θ - z.arg + α by ring]; ring]
    exact propext (by rw [mul_neg_iff]; constructor
                      · rintro (h | h); exacts [h.2, absurd h.1 (not_lt.mpr (sq_nonneg _))]
                      · exact fun h => Or.inl ⟨by positivity, h⟩)
  have per : Function.Periodic g (2*π) := by
    intro t
    simp only [g]
    rw [cos_add_two_pi, show t+2*π+α = t+α+2*π by ring, cos_add_two_pi]
  rw [e, intervalIntegral.integral_comp_sub_right g, ← arcs h0 h1,
    ← per.intervalIntegral_add_eq (0 - z.arg)]
  congr 1; ring

/-- For unit vectors `u`, `v` there is an orthonormal basis with `u` as the first vector and with `v`
in the plane of the first two. -/
lemma frame {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ E3,
    b 0 = u ∧ v = cos (InnerProductGeometry.angle u v) • b 0 +
      sin (InnerProductGeometry.angle u v) • b 1 := by
  set α := InnerProductGeometry.angle u v with hα
  have c : ⟪u, v⟫ = cos α := by
    have := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
    rw [hu, hv] at this; linarith
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have sq := sin_sq_add_cos_sq α
  have ww : ⟪v - cos α • u, v - cos α • u⟫ = sin α ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, uu, vv, real_inner_comm, c]
    linear_combination -sq
  by_cases hs : sin α = 0
  · obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E3)
      (ι := Fin 3) (by simp) (v := fun _ => u) (s := {0}) (by
        constructor
        · intro i; exact hu
        · intro i j h; exact absurd (Subsingleton.elim i j) h)
    have b0 : b 0 = u := hb 0 rfl
    refine ⟨b, b0, ?_⟩
    rw [hs, zero_smul, add_zero, b0]
    rw [hs] at ww
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (ww.trans (by norm_num)))
  · let w := (sin α)⁻¹ • (v - cos α • u)
    have wu : ⟪u, w⟫ = 0 := by
      simp only [w]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, uu, c]; ring
    have w1 : ‖w‖ = 1 := by
      have : ⟪w, w⟫ = 1 := by
        simp only [w]
        rw [real_inner_smul_right, real_inner_smul_left, ww]; field_simp
      rw [real_inner_self_eq_norm_sq] at this
      nlinarith [norm_nonneg w]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E3)
      (ι := Fin 3) (by simp) (v := ![u, w, 0]) (s := {0, 1}) (by
        constructor
        · rintro ⟨i, rfl | rfl⟩
          · exact hu
          · exact w1
        · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ h
          · exact absurd rfl h
          · exact wu
          · exact (real_inner_comm _ _).trans wu
          · exact absurd rfl h)
    have b0 : b 0 = u := hb 0 (by simp)
    have b1 : b 1 = w := hb 1 (by simp)
    refine ⟨b, b0, ?_⟩
    rw [b0, b1]
    simp only [w]
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]; abel

/-- The direction in the plane of the first two vectors with the angle `θ`. -/
def dir (b : OrthonormalBasis (Fin 3) ℝ E3) (θ : ℝ) : E3 := cos θ • b 0 + sin θ • b 1

/-- The turn by `θ` in the plane of the first two vectors. -/
lemma spin (b : OrthonormalBasis (Fin 3) ℝ E3) (θ : ℝ) :
    ∃ g : E3 ≃ₗᵢ[ℝ] E3, ∀ α, g (dir b α) = dir b (θ + α) := by
  have o := b.orthonormal
  have n : ∀ i, ⟪b i, b i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, o.1 i]; norm_num
  have z : ∀ {i j}, i ≠ j → ⟪b i, b j⟫ = 0 := fun h => o.2 h
  have sq := sin_sq_add_cos_sq θ
  have e : ∀ x y x' y' : ℝ, ⟪x • b 0 + y • b 1, x' • b 0 + y' • b 1⟫ = x*x' + y*y' := by
    intro x y x' y'
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, n, z (show (0:Fin 3) ≠ 1 by decide),
      z (show (1:Fin 3) ≠ 0 by decide)]
    ring
  have e2 : ∀ x y : ℝ, ⟪x • b 0 + y • b 1, b 2⟫ = 0 := by
    intro x y
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      z (show (0:Fin 3) ≠ 2 by decide), z (show (1:Fin 3) ≠ 2 by decide)]
    ring
  let f : Fin 3 → E3 := ![cos θ • b 0 + sin θ • b 1, -sin θ • b 0 + cos θ • b 1, b 2]
  have of : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact (e _ _ _ _).trans (by simp; linarith)
    · exact (e _ _ _ _).trans (by simp; ring)
    · exact e2 _ _
    · exact (e _ _ _ _).trans (by simp; ring)
    · exact (e _ _ _ _).trans (by simp; linarith)
    · exact e2 _ _
    · exact (real_inner_comm _ _).trans (e2 _ _)
    · exact (real_inner_comm _ _).trans (e2 _ _)
    · exact n 2
  obtain ⟨c, hc⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E3)
    (ι := Fin 3) (by simp) (v := f) (s := univ) (of.comp _ Subtype.val_injective)
  refine ⟨b.equiv c (Equiv.refl _), fun α => ?_⟩
  simp only [dir, map_add, map_smul, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hc _ (mem_univ _)]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, cos_add, sin_add]
  module

/-- Step 1. The two lunes with the angle `α` between `u` and `v` have the share `α/π`: every turn in
the plane of `u` and `v` keeps their area, and a point off the axis lies in the turned lunes for the
share `2α/2π` of all turns. -/
lemma lunes_unit {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    area.real (lunes u v) = InnerProductGeometry.angle u v / π * area.real univ := by
  obtain ⟨b, b0, hb⟩ := frame hu hv
  set α := InnerProductGeometry.angle u v
  have h0 : 0 ≤ α := InnerProductGeometry.angle_nonneg _ _
  have h1 : α ≤ π := InnerProductGeometry.angle_le_pi _ _
  have eu : u = dir b 0 := by simp [dir, b0]
  have ev : v = dir b α := hb
  let T : Set (ℝ × S) := {q | ⟪dir b q.1, (q.2 : E3)⟫ * ⟪dir b (q.1+α), (q.2 : E3)⟫ < 0}
  have hT : MeasurableSet T := by
    refine (isOpen_lt ?_ continuous_const).measurableSet
    unfold dir; fun_prop
  let F : ℝ → S → ℝ := fun θ e => T.indicator 1 (θ, e)
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  have fin : Integrable (Function.uncurry F) (ν.prod area) :=
    (integrable_const (1:ℝ)).indicator hT
  have swap := integral_integral_swap fin
  have left : ∀ θ, ∫ e, F θ e ∂area = area.real (lunes u v) := by
    intro θ
    obtain ⟨g, hg⟩ := spin b θ
    have : (F θ) = (lunes (g u) (g v)).indicator 1 := by
      rw [eu, ev, hg, hg, add_zero]; rfl
    rw [this, integral_indicator_one (lunes_meas _ _), measureReal_def, lunes_turn]; rfl
  have right : ∀ᵐ e ∂area, ∫ θ, F θ e ∂ν = 2*α := by
    have nz : b 0 ≠ 0 := by intro k; have := b.orthonormal.1 0; rw [k, norm_zero] at this; norm_num at this
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (circle_null nz)] with e he
    have he : ¬ ⟪b 0, (e : E3)⟫ = 0 := he
    rw [← arcs_shift h0 h1 (X := ⟪b 0, (e : E3)⟫) (Y := ⟪b 1, (e : E3)⟫) (fun k => he k.1),
      intervalIntegral.integral_of_le (by positivity)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have k : ∀ s, ⟪dir b s, (e : E3)⟫ = ⟪b 0, (e : E3)⟫ * cos s + ⟪b 1, (e : E3)⟫ * sin s := by
      intro s; rw [dir, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    simp only [F, T, indicator, ← k]
    rfl
  simp only [left] at swap
  rw [integral_congr_ae right, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    show ν.real univ = 2*π by simp [ν, measureReal_def, pi_pos.le]] at swap
  field_simp
  linarith

/-- Step 1 for sides of any length. -/
lemma lunes_area {a b : E3} (ha : a ≠ 0) (hb : b ≠ 0) :
    area.real (lunes a b) = InnerProductGeometry.angle a b / π * area.real univ := by
  have na := norm_pos_iff.mpr ha
  have nb := norm_pos_iff.mpr hb
  have pa := inv_pos.mpr na
  have pb := inv_pos.mpr nb
  have := lunes_unit (u := ‖a‖⁻¹ • a) (v := ‖b‖⁻¹ • b) (by simp [norm_smul, na.ne'])
    (by simp [norm_smul, nb.ne'])
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ pa,
    InnerProductGeometry.angle_smul_right_of_pos _ _ pb] at this
  rw [← this]
  congr 1
  ext e
  change ⟪a, (e : E3)⟫ * ⟪b, (e : E3)⟫ < 0 ↔ ⟪‖a‖⁻¹ • a, (e : E3)⟫ * ⟪‖b‖⁻¹ • b, (e : E3)⟫ < 0
  rw [real_inner_smul_left, real_inner_smul_left]
  have := mul_pos pa pb
  rw [show ‖a‖⁻¹ * ⟪a, (e : E3)⟫ * (‖b‖⁻¹ * ⟪b, (e : E3)⟫) =
    ‖a‖⁻¹ * ‖b‖⁻¹ * (⟪a, (e : E3)⟫ * ⟪b, (e : E3)⟫) by ring,
    mul_neg_iff (a := ‖a‖⁻¹ * ‖b‖⁻¹)]
  constructor
  · exact fun h => Or.inl ⟨this, h⟩
  · rintro (h | h); exacts [h.2, absurd h.1 this.not_gt]

/-! ### Step 2: the mean -/

variable {n : ℕ} [NeZero n]

/-- `p i` is lower in the direction `e` than both neighbours. -/
def Low (p : ZMod n → E3) (e : E3) (i : ZMod n) : Prop :=
  ⟪p i, e⟫ < ⟪p (i-1), e⟫ ∧ ⟪p i, e⟫ < ⟪p (i+1), e⟫

open Classical in
/-- Round the polygon the height rises and falls in turn: there are as many summits as lowest corners,
and together they are the corners whose lunes contain `e`. -/
lemma rise_fall (p : ZMod n → E3) {e : S} (he : Generic p e) :
    Nat.card {i // Low p e i} = mu p e ∧
    ∑ i, (lunes (p i - p (i-1)) (p (i+1) - p i)).indicator (1 : S → ℝ) e = 2 * mu p e := by
  let r : ZMod n → ℝ := fun i => if ⟪p i, (e : E3)⟫ < ⟪p (i+1), (e : E3)⟫ then 1 else 0
  have ne : ∀ i, ⟪p i, (e : E3)⟫ ≠ ⟪p (i+1), (e : E3)⟫ := fun i k => he i (by
    rw [inner_sub_left, k, sub_self])
  have nb : ∀ i, ⟪p (i-1), (e : E3)⟫ ≠ ⟪p i, (e : E3)⟫ := fun i => by simpa using ne (i-1)
  have a : ∀ i, (if Summit p e i then (1:ℝ) else 0) - (if Low p e i then 1 else 0) = r (i-1) - r i := by
    intro i
    simp only [r, Summit, Low, sub_add_cancel]
    rcases lt_or_gt_of_ne (ne i) with h | h <;> rcases lt_or_gt_of_ne (nb i) with k | k <;>
      simp [h, k, h.not_gt, k.not_gt]
  have b : ∀ i, (lunes (p i - p (i-1)) (p (i+1) - p i)).indicator (1 : S → ℝ) e =
      (if Summit p e i then (1:ℝ) else 0) + (if Low p e i then 1 else 0) := by
    intro i
    have m : e ∈ lunes (p i - p (i-1)) (p (i+1) - p i) ↔
        (⟪p i, (e : E3)⟫ - ⟪p (i-1), (e : E3)⟫) * (⟪p (i+1), (e : E3)⟫ - ⟪p i, (e : E3)⟫) < 0 := by
      rw [← inner_sub_left, ← inner_sub_left]; rfl
    simp only [indicator, m, mul_neg_iff, sub_pos, sub_neg, Summit, Low, Pi.one_apply]
    rcases lt_or_gt_of_ne (ne i) with h | h <;> rcases lt_or_gt_of_ne (nb i) with k | k <;>
      simp [h, k, h.not_gt, k.not_gt]
  have shift : ∑ i, r (i-1) = ∑ i, r i := (Equiv.subRight (1 : ZMod n)).sum_comp r
  have zero : ∑ i, ((if Summit p e i then (1:ℝ) else 0) - (if Low p e i then 1 else 0)) = 0 := by
    simp only [a, Finset.sum_sub_distrib, shift, sub_self]
  have c1 : ∑ i, (if Summit p e i then (1:ℝ) else 0) = mu p e := by
    rw [mu, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  have c2 : ∑ i, (if Low p e i then (1:ℝ) else 0) = Nat.card {i // Low p e i} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rw [Finset.sum_sub_distrib, c1, c2] at zero
  refine ⟨by exact_mod_cast (sub_eq_zero.mp zero).symm, ?_⟩
  simp only [b, Finset.sum_add_distrib, c1, c2]
  linarith

/-- The directions perpendicular to a side have the area `0`. -/
lemma generic_ae (p : ZMod n → E3) (ne : ∀ i, p (i+1) ≠ p i) : ∀ᵐ e : S ∂area, Generic p e :=
  ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp (circle_null (sub_ne_zero.mpr (ne i)))

/-- A highest corner exists, and its neighbours are lower. -/
lemma one_le (p : ZMod n → E3) {e : E3} (he : Generic p e) : 1 ≤ mu p e := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪p i, e⟫
  have : Summit p e i := by
    refine ⟨lt_of_le_of_ne (hi _) fun k => he (i-1) ?_, lt_of_le_of_ne (hi _) fun k => he i ?_⟩
    · rw [sub_add_cancel, inner_sub_left, k, sub_self]
    · rw [inner_sub_left, k, sub_self]
  have : Nonempty {i // Summit p e i} := ⟨⟨i, this⟩⟩
  exact Nat.card_pos

/-- geo.roads.summits.proof. The corners are `p i`, `i ∈ ZMod n`, and neighbours are different. -/
theorem summits (p : ZMod n → E3) (ne : ∀ i, p (i+1) ≠ p i) :
    (∀ i, turn p i ∈ Icc 0 π) ∧
    area {e | ¬ Generic p e} = 0 ∧
    Integrable (fun e : S => (mu p e : ℝ)) area ∧
    (⨍ e : S, (mu p e : ℝ) ∂area) = K p / (2*π) ∧
    2*π ≤ K p ∧
    (K p < 4*π → 0 < area {e | Generic p e ∧ mu p e = 1}) := by
  have gen := generic_ae p ne
  have hA := area_pos
  -- Step 2.
  let f : S → ℝ := fun e =>
    2⁻¹ * ∑ i, (lunes (p i - p (i-1)) (p (i+1) - p i)).indicator (1 : S → ℝ) e
  have eq : f =ᵐ[area] fun e : S => (mu p e : ℝ) := by
    filter_upwards [gen] with e he
    simp only [f, (rise_fall p he).2]; ring
  have part : ∀ i, Integrable ((lunes (p i - p (i-1)) (p (i+1) - p i)).indicator (1 : S → ℝ)) area :=
    fun i => (integrable_const (1:ℝ)).indicator (lunes_meas _ _)
  have int : Integrable (fun e : S => (mu p e : ℝ)) area :=
    ((integrable_finsetSum _ fun i _ => part i).const_mul _).congr eq
  have mean : ∫ e : S, (mu p e : ℝ) ∂area = K p / (2*π) * area.real univ := by
    rw [← integral_congr_ae eq, integral_const_mul, integral_finsetSum _ fun i _ => part i]
    have : ∀ i, ∫ e, (lunes (p i - p (i-1)) (p (i+1) - p i)).indicator (1 : S → ℝ) e ∂area =
        turn p i / π * area.real univ := by
      intro i
      rw [integral_indicator_one (lunes_meas _ _), lunes_area _ (sub_ne_zero.mpr (ne i))]; · rfl
      have := sub_ne_zero.mpr (ne (i-1))
      rwa [sub_add_cancel] at this
    simp only [this]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    unfold K; field_simp
  -- Step 3.
  have least : ∀ c : ℝ, (∀ᵐ e : S ∂area, c ≤ mu p e) → 2*π*c ≤ K p := by
    intro c hc
    have := integral_mono_ae (integrable_const c) int hc
    rw [mean, integral_const, smul_eq_mul, mul_comm] at this
    have := le_of_mul_le_mul_right this hA
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨fun i => ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩,
    gen, int, ?_, ?_, fun hK => ?_⟩
  · rw [average_eq, mean, smul_eq_mul]; field_simp
  · have := least 1 (by filter_upwards [gen] with e he; exact_mod_cast one_le p he)
    linarith
  · by_contra! z
    have z := measure_eq_zero_iff_ae_notMem.mp (le_antisymm z bot_le)
    have := least 2 (by
      filter_upwards [gen, z] with e he k
      have h1 := one_le p he
      have h2 : mu p e ≠ 1 := fun h => k ⟨he, h⟩
      have : 2 ≤ mu p e := by omega
      exact_mod_cast this)
    linarith

end
end Arche.Lessons.Next.N10Roads.Summits

