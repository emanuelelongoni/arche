import Arche.Lessons.GeoPlane.PoincareSphere
import Arche.Lessons.GeoPlane.Corner
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The area of a triangle on the unit sphere with the angles `π/m` (Girard's formula). -/

noncomputable section
namespace Arche.Lessons.GeoPlane.SphereArea
open Set Metric Topology Real Reflect SphereTriangle PoincareSphere MeasureTheory
open scoped RealInnerProductSpace ENNReal Pointwise

/-- The area on the unit sphere. -/
def μ : Measure S := (volume : Measure E3).toSphere

lemma total : μ univ = ENNReal.ofReal (4 * π) := by
  rw [μ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three, finrank_euclideanSpace_fin,
    ENNReal.ofReal_one, one_pow, one_mul, show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- An isometry keeps the area. -/
def Keeps (g : S ≃ᵢ S) : Prop := ∀ A, MeasurableSet A → μ (g '' A) = μ A

lemma meas_image (g : S ≃ᵢ S) {A : Set S} (h : MeasurableSet A) : MeasurableSet (g '' A) :=
  g.toHomeomorph.measurableEmbedding.measurableSet_image.mpr h

lemma keeps_onS (g : E3 ≃ₗᵢ[ℝ] E3) : Keeps (onS g) := by
  intro A hA
  rw [μ, Measure.toSphere_apply' _ hA, Measure.toSphere_apply' _ (meas_image _ hA)]
  congr 1
  have : Ioo (0:ℝ) 1 • (Subtype.val '' (onS g '' A)) = g.symm ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
    rw [← g.image_eq_preimage_symm]
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨r • (y : E3), ⟨r, hr, y, ⟨y, hy, rfl⟩, rfl⟩, map_smul g r (y : E3)⟩
    · rintro ⟨_, ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨r, hr, g (y : E3), ⟨onS g y, ⟨y, hy, rfl⟩, rfl⟩, (map_smul g r (y : E3)).symm⟩
  rw [this]
  exact g.symm.measurePreserving.measure_preimage_equiv (f := g.symm.toMeasurableEquiv) _

lemma keeps_closure {s : Set (S ≃ᵢ S)} (h : ∀ g ∈ s, Keeps g) {g : S ≃ᵢ S} (hg : g ∈ Subgroup.closure s) :
    Keeps g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro A _; exact congrArg μ (image_id A)
  | mul g k _ _ hg hk =>
    intro A hA
    rw [show (g * k : S ≃ᵢ S) '' A = g '' (k '' A) from image_comp g k A, hg _ (meas_image k hA), hk A hA]
  | inv g _ hg =>
    intro A hA
    rw [← hg _ (meas_image _ hA), ← image_comp]
    congr 1
    rw [show (g ∘ (g⁻¹ : S ≃ᵢ S) : S → S) = id from funext g.apply_symm_apply, image_id]

/-- A great circle has the area `0`. -/
lemma circle_null {n : E3} (hn : n ≠ 0) : μ {x : S | ⟪n, (x : E3)⟫ = 0} = 0 := by
  have m : MeasurableSet {x : S | ⟪n, (x : E3)⟫ = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [μ, Measure.toSphere_apply' _ m]
  refine mul_eq_zero_of_right _ (measure_mono_null (t := ((ℝ ∙ n)ᗮ : Submodule ℝ E3)) ?_ ?_)
  · rintro _ ⟨r, -, _, ⟨y, hy, rfl⟩, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy)
  · refine Measure.addHaar_submodule _ _ fun h => hn ?_
    have : n ∈ (ℝ ∙ n)ᗮ := h ▸ Submodule.mem_top
    exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp this)

/-- Pieces with the same area that cover the sphere and have only a set of area `0` in common. -/
lemma pieces {ι : Type*} [Countable ι] (P : ι → Set S) (hm : ∀ i, MeasurableSet (P i))
    (cover : ⋃ i, P i = univ) (disj : ∀ i j, i ≠ j → μ (P i ∩ P j) = 0) {c : ℝ≥0∞} (hc : ∀ i, μ (P i) = c) :
    μ univ = ∑' _ : ι, c := by
  rw [← cover, measure_iUnion₀ (fun i j h => disj i j h) fun i => (hm i).nullMeasurableSet]
  simp only [hc]

variable {A : Fin 3 → E3} (T : Corners A) {N : Fin 3 → ℕ} (hN : ∀ k, 2 ≤ N k)
  (ang : ∀ k, angle (A k) (A (k+1)) (A (k+2)) = π / N k)
include T

lemma side_null (i : Fin 3) : μ {x : S | ht A i x = 0} = 0 :=
  circle_null fun h => by have := nor_one T i; rw [h, inner_zero_left] at this; norm_num at this

omit T in
lemma ht_cont (i : Fin 3) : Continuous fun x : S => ht A i x := by unfold ht; fun_prop

omit T in
/-- The lune between the half planes of the sides `i` and `j`. -/
def lune (A : Fin 3 → E3) (i j : Fin 3) : Set S := {x | 0 ≤ ht A i x ∧ 0 ≤ ht A j x}

omit T in
lemma lune_meas (i j : Fin 3) : MeasurableSet (lune A i j) :=
  ((isClosed_le continuous_const (ht_cont i)).inter (isClosed_le continuous_const (ht_cont j))).measurableSet

include hN ang

/-- Step 1 of Girard's formula. The `2m` images of the lune with the angle `π/m` under the group
that belongs to the corner fill the sphere, so its area is `4π/2m`. -/
lemma lune_area {i j : Fin 3} (h : i ≠ j) :
    2 * (N (third i j) : ℝ≥0∞) * μ (lune A i j) = μ univ := by
  let D := data T N hN ang
  have cx : cox N hN i j = N (third i j) := cox_apply h
  have P := D.pair h
  have inj := D.word_inj h
  have gm := D.word_mem i j
  rw [← cx]
  let g := D.word i j
  have kp : ∀ q, Keeps (g q) := fun q => keeps_closure (by
    rintro x (rfl | rfl)
    · exact keeps_onS _
    · exact keeps_onS _) (gm q)
  have r := pieces (fun q => g q '' lune A i j) (fun q => meas_image _ (lune_meas i j)) (by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨u, hu, h1, h2⟩ := P.reach x
      obtain ⟨k, hk, w⟩ := P.words (inv_mem hu)
      have back : u⁻¹ (u x) = x := u.symm_apply_apply x
      rcases w with w | w
      · exact mem_iUnion.mpr ⟨(⟨k, hk⟩, false), u x, ⟨h1, h2⟩, by
          change ((D.s j * D.s i)^k) (u x) = x
          rw [← w]; exact back⟩
      · exact mem_iUnion.mpr ⟨(⟨k, hk⟩, true), u x, ⟨h1, h2⟩, by
          change ((D.s j * D.s i)^k * D.s i) (u x) = x
          rw [← w]; exact back⟩)
    (fun q q' ne => by
      have z : μ ({x : S | ht A i x = 0} ∪ {x : S | ht A j x = 0}) = 0 :=
        measure_union_null (side_null T i) (side_null T j)
      have cl : ∀ i, MeasurableSet {x : S | ht A i x = 0} := fun i =>
        (isClosed_eq (ht_cont i) continuous_const).measurableSet
      rw [← kp q _ ((cl i).union (cl j))] at z
      refine measure_mono_null ?_ z
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      refine ⟨x, ?_, rfl⟩
      have eu : ((g q')⁻¹ * g q) x = y := by
        change (g q').symm (g q x) = y
        rw [← e]; exact (g q').symm_apply_apply y
      have := P.meet (mul_mem (inv_mem (gm q')) (gm q)) (x := x) hx.1 hx.2
        (by change 0 ≤ ht A i (((g q')⁻¹ * g q) x); rw [eu]; exact hy.1)
        (by change 0 ≤ ht A j (((g q')⁻¹ * g q) x); rw [eu]; exact hy.2)
      rcases this with k | k | k | k
      · exact Or.inl k.1
      · exact absurd (inj (inv_mul_eq_one.mp k)).symm ne
      · exact Or.inl k.2
      · exact Or.inr k.2)
    (fun q => kp q _ (lune_meas i j))
  rw [r, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [nsmul_eq_mul]; push_cast; ring

omit hN ang in
lemma tri_eq : tri A = {x : S | ∀ i, 0 ≤ ht A i x} := by ext x; exact (mem_tri T).symm

omit hN ang in
lemma tri_meas : MeasurableSet (tri A) := by
  rw [tri_eq T, ofPred_forall]
  exact MeasurableSet.iInter fun i => (isClosed_le continuous_const (ht_cont i)).measurableSet

omit hN ang in
/-- Step 2 of Girard's formula. A point outside the great circles of the sides lies in all three
double lunes if it lies in the triangle or its opposite, and otherwise in exactly one. -/
lemma count : 2 * (μ (lune A 0 1) + μ (lune A 1 2) + μ (lune A 2 0)) = μ univ + 4 * μ (tri A) := by
  let neg : S ≃ᵢ S := onS (LinearIsometryEquiv.neg ℝ)
  have sg : ∀ i (x : S), ht A i (neg x) = -ht A i x := fun i x => inner_neg_right _ _
  have nn : ∀ x, neg (neg x) = x := fun x => Subtype.ext (neg_neg (x : E3))
  have opp : ∀ B : Set S, neg '' B = {x | neg x ∈ B} := fun B => by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; change neg (neg y) ∈ B; rwa [nn], fun h => ⟨_, h, nn x⟩⟩
  have ml := fun i j => lune_meas (A := A) i j
  have mt := tri_meas T
  have ev : ∀ᵐ x ∂μ, (lune A 0 1).indicator (1 : S → ℝ≥0∞) x + (neg '' lune A 0 1).indicator 1 x +
      ((lune A 1 2).indicator 1 x + (neg '' lune A 1 2).indicator 1 x) +
      ((lune A 2 0).indicator 1 x + (neg '' lune A 2 0).indicator 1 x) =
      1 + (2 * (tri A).indicator 1 x + 2 * (neg '' tri A).indicator 1 x) := by
    have z : ∀ i, ∀ᵐ x ∂μ, ht A i (x : S) ≠ 0 := fun i => by
      rw [ae_iff]; simpa using side_null T i
    filter_upwards [z 0, z 1, z 2] with x h0 h1 h2
    rw [opp, opp, opp, opp, tri_eq T]
    simp only [indicator, lune, mem_ofPred_eq, sg, Fin.forall_fin_succ, Pi.one_apply]
    rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;>
      rcases lt_or_gt_of_ne h2 with c | c <;> simp [a.le, b.le, c.le, not_le.mpr a, not_le.mpr b, not_le.mpr c] <;>
      norm_num
  have I := lintegral_congr_ae ev
  have mi : ∀ {B : Set S}, MeasurableSet B → Measurable (B.indicator (1 : S → ℝ≥0∞)) := fun h =>
    measurable_one.indicator h
  have ni : ∀ {B : Set S}, MeasurableSet B → Measurable ((neg '' B).indicator (1 : S → ℝ≥0∞)) := fun h =>
    mi (meas_image neg h)
  have k := fun B (h : MeasurableSet B) => keeps_onS (LinearIsometryEquiv.neg ℝ) B h
  have one : ∀ {B : Set S}, MeasurableSet B → ∫⁻ x, B.indicator (1 : S → ℝ≥0∞) x ∂μ = μ B := fun h =>
    lintegral_indicator_one h
  have two : ∀ {B : Set S}, MeasurableSet B → ∫⁻ x, (neg '' B).indicator (1 : S → ℝ≥0∞) x ∂μ = μ B := fun h => by
    rw [one (meas_image neg h)]; exact k _ h
  have pair : ∀ {B : Set S}, MeasurableSet B →
      ∫⁻ x, B.indicator (1 : S → ℝ≥0∞) x + (neg '' B).indicator 1 x ∂μ = 2 * μ B := fun h => by
    rw [lintegral_add_left (mi h), one h, two h, two_mul]
  have mp : ∀ {B : Set S}, MeasurableSet B →
      Measurable fun x => B.indicator (1 : S → ℝ≥0∞) x + (neg '' B).indicator 1 x := fun h => (mi h).add (ni h)
  have m2 : Measurable fun x => (lune A 0 1).indicator (1 : S → ℝ≥0∞) x + (neg '' lune A 0 1).indicator 1 x +
      ((lune A 1 2).indicator 1 x + (neg '' lune A 1 2).indicator 1 x) := (mp (ml 0 1)).add (mp (ml 1 2))
  rw [lintegral_add_left m2, lintegral_add_left (mp (ml 0 1)), pair (ml _ _), pair (ml _ _), pair (ml _ _),
    lintegral_add_left measurable_const, lintegral_one, lintegral_add_left ((mi mt).const_mul 2),
    lintegral_const_mul _ (mi mt), lintegral_const_mul _ (ni mt), one mt, two mt] at I
  rw [mul_add, mul_add, I]; ring

/-- Girard's formula for the angles `π/N k`. -/
theorem girard : 0 < π * (1/N 0 + 1/N 1 + 1/N 2 - 1) ∧
    μ (tri A) = ENNReal.ofReal (π * (1/N 0 + 1/N 1 + 1/N 2 - 1)) := by
  have pos : 0 < π * (1/N 0 + 1/N 1 + 1/N 2 - 1) := by
    have := sum_gt (T.triangle 0)
    have a0 := ang 0
    have a1 := ang 1
    have a2 := ang 2
    change π < angle (A 0) (A 1) (A 2) + angle (A 1) (A 2) (A 0) + angle (A 2) (A 0) (A 1) at this
    change angle (A 0) (A 1) (A 2) = _ at a0
    change angle (A 1) (A 2) (A 0) = _ at a1
    change angle (A 2) (A 0) (A 1) = _ at a2
    rw [a0, a1, a2] at this
    have e : π * (1/N 0 + 1/N 1 + 1/N 2 - 1) = π/N 0 + π/N 1 + π/N 2 - π := by ring
    rw [e]; linarith
  refine ⟨pos, ?_⟩
  have fin : ∀ B : Set S, μ B ≠ ∞ := fun B => ne_top_of_le_ne_top (by rw [total]; exact ENNReal.ofReal_ne_top)
    (measure_mono (subset_univ B))
  have R : (μ univ).toReal = 4*π := by rw [total, ENNReal.toReal_ofReal (by positivity)]
  have L : ∀ i j (h : i ≠ j), (μ (lune A i j)).toReal = 2*π/N (third i j) := fun i j h => by
    have := congrArg ENNReal.toReal (lune_area T hN ang h)
    rw [R, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at this
    have n0 : (N (third i j) : ℝ) ≠ 0 := by have := hN (third i j); positivity
    rw [eq_div_iff n0]; linarith
  have c := congrArg ENNReal.toReal (count T)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fin _, fin _⟩) (fin _),
    ENNReal.toReal_add (fin _) (fin _), ENNReal.toReal_add (fin _) (ENNReal.mul_ne_top (by simp) (fin _)),
    ENNReal.toReal_mul, R, L 0 1 (by decide), L 1 2 (by decide), L 2 0 (by decide),
    show third 0 1 = 2 from rfl, show third 1 2 = 0 from rfl, show third 2 0 = 1 from rfl,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat] at c
  rw [← ENNReal.ofReal_toReal (fin (tri A))]
  congr 1
  linear_combination -c/4

end Arche.Lessons.GeoPlane.SphereArea
