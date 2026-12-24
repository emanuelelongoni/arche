import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# The lines of the plane and their measure (`geo.integral.lines`)

The plane is `EuclideanSpace ℝ (Fin 2)`. A line is a set of the form `{a + t v}` with `v ≠ 0`.
`mk θ p` is the line of all `x` with `⟪x, u θ⟫ = p`. A set of lines is measurable if the set of
its pairs `(θ, p)` in `[0, π) × ℝ` is a Borel set, and `μ` is the area of this set of pairs.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Arche.Lessons.IntegralGeometry.Lines

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit vector `(cos θ, sin θ)`. -/
def u (θ : ℝ) : Plane := !₂[cos θ, sin θ]

@[simp] lemma u_zero (θ : ℝ) : u θ 0 = cos θ := rfl
@[simp] lemma u_one (θ : ℝ) : u θ 1 = sin θ := rfl

lemma inner_eq (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma inner_u (x : Plane) (θ : ℝ) : ⟪x, u θ⟫ = x 0 * cos θ + x 1 * sin θ := by
  simp [inner_eq]

lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

lemma norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

@[simp] lemma norm_u (θ : ℝ) : ‖u θ‖ = 1 := by
  have h := norm_sq (u θ)
  simp only [u_zero, u_one, cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (u θ)]

lemma u_add_pi (θ : ℝ) : u (θ + π) = -u θ := by
  apply plane_ext <;> simp [cos_add_pi, sin_add_pi]

lemma u_add_two_pi (θ : ℝ) : u (θ + 2 * π) = u θ := by
  apply plane_ext <;> simp

lemma continuous_u : Continuous u := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_cos
  · exact continuous_sin

/-- Every vector is a multiple `r ≥ 0` of a unit vector `u φ`. -/
lemma exists_polar (x : Plane) : ∃ φ : ℝ, x = ‖x‖ • u φ := by
  refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
  have hn : ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖x‖ := by
    have h1 := Complex.sq_norm (⟨x 0, x 1⟩ : ℂ)
    rw [Complex.normSq_mk] at h1
    have h2 := norm_sq x
    have := norm_nonneg x
    have := norm_nonneg (⟨x 0, x 1⟩ : ℂ)
    exact (sq_eq_sq₀ (by assumption) (by assumption)).1 (by rw [h1, h2]; ring)
  apply plane_ext
  · have := Complex.norm_mul_cos_arg (⟨x 0, x 1⟩ : ℂ)
    simpa [hn] using this.symm
  · have := Complex.norm_mul_sin_arg (⟨x 0, x 1⟩ : ℂ)
    simpa [hn] using this.symm

/-! ### Lines -/

/-- A line of the plane: the set of all `a + t v`, where `v ≠ 0`. -/
def IsLine (l : Set Plane) : Prop :=
  ∃ a v : Plane, v ≠ 0 ∧ l = range fun t : ℝ => a + t • v

/-- The set `ℒ` of all lines of the plane. -/
def Line := {l : Set Plane // IsLine l}

/-- The points `x` with `⟪x, u θ⟫ = p`. -/
def lineSet (θ p : ℝ) : Set Plane := {x | ⟪x, u θ⟫ = p}

@[simp] lemma mem_lineSet {θ p : ℝ} {x : Plane} : x ∈ lineSet θ p ↔ ⟪x, u θ⟫ = p := Iff.rfl

lemma lineSet_eq_range (θ p : ℝ) :
    lineSet θ p = range fun t : ℝ => p • u θ + t • u (θ + π / 2) := by
  ext x
  simp only [mem_lineSet, mem_range]
  have h := sin_sq_add_cos_sq θ
  constructor
  · intro hx
    rw [inner_u] at hx
    refine ⟨-x 0 * sin θ + x 1 * cos θ, ?_⟩
    apply plane_ext
    · simp [cos_add_pi_div_two, ← hx]; linear_combination x 0 * h
    · simp [sin_add_pi_div_two, ← hx]; linear_combination x 1 * h
  · rintro ⟨t, rfl⟩
    rw [inner_u]
    simp [cos_add_pi_div_two, sin_add_pi_div_two]
    linear_combination p * h

lemma isLine_lineSet (θ p : ℝ) : IsLine (lineSet θ p) :=
  ⟨p • u θ, u (θ + π / 2), fun h => by simpa [h] using norm_u (θ + π / 2), lineSet_eq_range θ p⟩

/-- The line `ℓ_{θ,p}`. -/
def mk (θ p : ℝ) : Line := ⟨lineSet θ p, isLine_lineSet θ p⟩

/-- The line has a second pair of coordinates. -/
lemma mk_add_pi (θ p : ℝ) : mk (θ + π) (-p) = mk θ p := by
  apply Subtype.ext
  ext x
  simp [mk, u_add_pi]

lemma mk_add_two_pi (θ p : ℝ) : mk (θ + 2 * π) p = mk θ p := by
  apply Subtype.ext
  ext x
  simp [mk, u_add_two_pi]

lemma mk_add_int_mul_two_pi (θ p : ℝ) (n : ℤ) : mk (θ + n * (2 * π)) p = mk θ p := by
  have h : Function.Periodic (fun θ => mk θ p) (2 * π) := fun θ => mk_add_two_pi θ p
  simpa using h.int_mul n θ

lemma exists_mk (l : Line) : ∃ θ p, l = mk θ p := by
  obtain ⟨l, a, v, hv, rfl⟩ := l
  obtain ⟨φ, hφ⟩ := exists_polar v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine ⟨φ - π / 2, ⟪a, u (φ - π / 2)⟫, Subtype.ext ?_⟩
  change _ = lineSet _ _
  have hu : u (φ - π / 2 + π / 2) = u φ := by ring_nf
  have h := sin_sq_add_cos_sq φ
  rw [lineSet_eq_range, hu]
  have key : a = ⟪a, u (φ - π / 2)⟫ • u (φ - π / 2) + ⟪a, u φ⟫ • u φ := by
    apply plane_ext
    · simp [inner_u, cos_sub_pi_div_two, sin_sub_pi_div_two]; linear_combination -(a 0) * h
    · simp [inner_u, cos_sub_pi_div_two, sin_sub_pi_div_two]; linear_combination -(a 1) * h
  generalize ⟪a, u (φ - π / 2)⟫ = α at key ⊢
  generalize ⟪a, u φ⟫ = β at key
  generalize ‖v‖ = n at hφ hn
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨β + t * n, ?_⟩
    simp only
    rw [key, hφ, smul_smul, add_smul]
    abel
  · rintro ⟨t, rfl⟩
    refine ⟨(t - β) / n, ?_⟩
    simp only
    rw [key, hφ, smul_smul, div_mul_cancel₀ _ hn, sub_smul]
    abel

/-- Every line is `ℓ_{θ,p}` for a pair with `0 ≤ θ < π`. -/
lemma exists_mk_mem (l : Line) : ∃ θ ∈ Ico 0 π, ∃ p, l = mk θ p := by
  obtain ⟨θ, p, rfl⟩ := exists_mk l
  have h2 : 0 < 2 * π := by positivity
  set θ' := toIcoMod h2 0 θ with hθ'
  have hm : θ' ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico h2 0 θ
  have he : mk θ p = mk θ' p := by
    have := mk_add_int_mul_two_pi θ' p (toIcoDiv h2 0 θ)
    rw [← this]; congr 1
    have := toIcoMod_add_toIcoDiv_zsmul h2 0 θ
    rw [zsmul_eq_mul] at this
    exact this.symm
  rw [_root_.zero_add] at hm
  rcases lt_or_ge θ' π with h | h
  · exact ⟨θ', ⟨hm.1, h⟩, p, he⟩
  · refine ⟨θ' - π, ⟨by linarith, by linarith [hm.2]⟩, -p, ?_⟩
    have := mk_add_pi (θ' - π) (-p)
    rw [sub_add_cancel, neg_neg] at this
    rw [he, this]

/-- The pair with `0 ≤ θ < π` is unique. -/
lemma mk_injOn {θ θ' p p' : ℝ} (hθ : θ ∈ Ico 0 π) (hθ' : θ' ∈ Ico 0 π)
    (h : mk θ p = mk θ' p') : θ = θ' ∧ p = p' := by
  have hs : lineSet θ p = lineSet θ' p' := congrArg Subtype.val h
  have hmem : ∀ t : ℝ, ⟪p • u θ + t • u (θ + π / 2), u θ'⟫ = p' := fun t => by
    have : p • u θ + t • u (θ + π / 2) ∈ lineSet θ p := by
      rw [lineSet_eq_range]; exact ⟨t, rfl⟩
    rw [hs] at this; exact this
  have h0 := hmem 0
  have h1 := hmem 1
  have hsin : sin (θ' - θ) = 0 := by
    rw [sin_sub]
    simp only [inner_u, PiLp.add_apply, PiLp.smul_apply, u_zero, u_one, smul_eq_mul,
      cos_add_pi_div_two, sin_add_pi_div_two] at h0 h1
    linarith
  have hθe : θ = θ' := by
    have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.2, hθ'.1]) (by linarith [hθ.1, hθ'.2])).1
      hsin
    linarith
  subst hθe
  refine ⟨rfl, ?_⟩
  have : ⟪u θ, u θ⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq]; simp
  simpa [inner_smul_left, this] using h0

/-- Every line is `ℓ_{θ,p}` for exactly one pair with `0 ≤ θ < π`. -/
theorem existsUnique_mk (l : Line) : ∃! q : ℝ × ℝ, q.1 ∈ Ico 0 π ∧ l = mk q.1 q.2 := by
  obtain ⟨θ, hθ, p, rfl⟩ := exists_mk_mem l
  refine ⟨(θ, p), ⟨hθ, rfl⟩, ?_⟩
  rintro ⟨θ', p'⟩ ⟨h', he⟩
  obtain ⟨h1, h2⟩ := mk_injOn hθ h' he
  simp_all

/-! ### Measurable sets of lines and their measure -/

/-- The map from pairs to lines, on all pairs of real numbers. -/
def mkP (q : ℝ × ℝ) : Line := mk q.1 q.2

/-- A set of lines is measurable if its pairs in `[0, π) × ℝ` form a Borel set. -/
instance : MeasurableSpace Line where
  MeasurableSet' S := MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ S}
  measurableSet_empty := by simp
  measurableSet_compl S hS := by
    have : {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ Sᶜ} =
        {q : ℝ × ℝ | q.1 ∈ Ico 0 π} \ {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ S} := by
      ext q; simp only [mem_ofPred_eq, mem_sdiff, mem_compl_iff]; tauto
    rw [this]
    exact (measurable_fst measurableSet_Ico).diff hS
  measurableSet_iUnion S hS := by
    have : {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ ⋃ i, S i} =
        ⋃ i, {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ S i} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iUnion hS

lemma measurableSet_iff {S : Set Line} :
    MeasurableSet S ↔ MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ S} := Iff.rfl

/-- The coordinates of a line depend measurably on it for all pairs, not only for
`0 ≤ θ < π`. -/
lemma measurable_mkP : Measurable mkP := by
  intro S hS
  rw [measurableSet_iff] at hS
  set T := {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ S} with hT
  have h2 : 0 < 2 * π := by positivity
  have hmod (q : ℝ × ℝ) : mkP (toIcoMod h2 0 q.1, q.2) = mkP q := by
    have := mk_add_int_mul_two_pi (toIcoMod h2 0 q.1) q.2 (toIcoDiv h2 0 q.1)
    have h' := toIcoMod_add_toIcoDiv_zsmul h2 0 q.1
    rw [zsmul_eq_mul] at h'
    rw [h'] at this
    exact this.symm
  have hmeas : Measurable fun x : ℝ => toIcoMod h2 0 x := by
    have : (fun x : ℝ => toIcoMod h2 0 x) = fun x => x - ⌊(x - 0) / (2 * π)⌋ * (2 * π) := by
      ext x
      have := toIcoMod_add_toIcoDiv_zsmul h2 0 x
      rw [zsmul_eq_mul, toIcoDiv_eq_floor] at this
      linarith
    rw [this]
    have h1 : Measurable fun x : ℝ => (⌊(x - 0) / (2 * π)⌋ : ℝ) :=
      (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
        (Int.measurable_floor.comp ((measurable_id.sub_const 0).div_const _))
    exact measurable_id.sub (h1.mul_const _)
  have hpre : mkP ⁻¹' S = {q : ℝ × ℝ | (toIcoMod h2 0 q.1, q.2) ∈ T} ∪
      {q : ℝ × ℝ | (toIcoMod h2 0 q.1 - π, -q.2) ∈ T} := by
    ext q
    have hm : toIcoMod h2 0 q.1 ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico h2 0 q.1
    rw [zero_add] at hm
    have h3 : mkP (toIcoMod h2 0 q.1 - π, -q.2) = mkP q := by
      rw [← hmod q]
      have := mk_add_pi (toIcoMod h2 0 q.1 - π) (-q.2)
      simp only [sub_add_cancel, neg_neg] at this
      exact this.symm
    simp only [mem_preimage, hT, mem_union, mem_ofPred_eq, hmod, h3]
    constructor
    · intro hq
      rcases lt_or_ge (toIcoMod h2 0 q.1) π with h | h
      · exact Or.inl ⟨⟨hm.1, h⟩, hq⟩
      · exact Or.inr ⟨⟨by linarith, by linarith [hm.2]⟩, hq⟩
    · rintro (h | h) <;> exact h.2
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact ((hmeas.comp measurable_fst).prodMk measurable_snd) hS
  · exact (((hmeas.comp measurable_fst).sub_const π).prodMk measurable_snd.neg) hS

/-- The measure `μ` on the lines: the area of the set of pairs in `[0, π) × ℝ`. -/
def μ : Measure Line := ((volume.restrict (Ico 0 π)).prod volume).map mkP

/-- `μ S` is the area of the set of the pairs of `S` in `[0, π) × ℝ`. -/
theorem μ_apply {S : Set Line} (hS : MeasurableSet S) :
    μ S = volume {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ S} := by
  have : ((volume : Measure ℝ).restrict (Ico 0 π)).prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict (Ico 0 π ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [μ, Measure.map_apply measurable_mkP hS, this,
    Measure.restrict_apply (measurable_mkP hS)]
  congr 1
  ext q; simp [and_comm]

/-- The integral formula with `0 ≤ θ < π`. -/
theorem lintegral_μ {F : Line → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ l, F l ∂μ = ∫⁻ θ in Ico 0 π, ∫⁻ p, F (mk θ p) := by
  rw [μ, lintegral_map hF measurable_mkP, lintegral_prod (fun q => F (mkP q))
    (hF.comp measurable_mkP).aemeasurable]
  rfl

/-- The integral formula with `0 ≤ θ < 2π`. -/
theorem lintegral_μ_two_pi {F : Line → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ l, F l ∂μ = 2⁻¹ * ∫⁻ θ in Ico 0 (2 * π), ∫⁻ p, F (mk θ p) := by
  have hπ := pi_pos
  have hsplit : Ico 0 (2 * π) = Ico 0 π ∪ Ico π (2 * π) :=
    (Ico_union_Ico_eq_Ico hπ.le (by linarith)).symm
  have h2 : ∫⁻ θ in Ico π (2 * π), ∫⁻ p, F (mk θ p) = ∫⁻ θ in Ico 0 π, ∫⁻ p, F (mk θ p) := by
    have hpre : (fun x : ℝ => x + π) ⁻¹' Ico π (2 * π) = Ico 0 π := by
      ext x; simp only [mem_preimage, mem_Ico]; constructor <;> rintro ⟨h, h'⟩ <;>
        constructor <;> linarith
    rw [← (measurePreserving_add_right volume π).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight π).measurableEmbedding, hpre]
    refine lintegral_congr fun θ => ?_
    rw [← lintegral_neg_eq_self (fun p => F (mk (θ + π) p))]
    simp_rw [mk_add_pi]
  rw [hsplit, lintegral_union measurableSet_Ico
    (Ico_disjoint_Ico_same), h2, ← lintegral_μ hF, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-! ### Motions -/

/-- The rotation around `0` by the angle `ψ`, as a map. -/
def rotFun (ψ : ℝ) (x : Plane) : Plane :=
  !₂[cos ψ * x 0 - sin ψ * x 1, sin ψ * x 0 + cos ψ * x 1]

@[simp] lemma rotFun_zero (ψ : ℝ) (x : Plane) : rotFun ψ x 0 = cos ψ * x 0 - sin ψ * x 1 := rfl
@[simp] lemma rotFun_one (ψ : ℝ) (x : Plane) : rotFun ψ x 1 = sin ψ * x 0 + cos ψ * x 1 := rfl

/-- The rotation around `0` by the angle `ψ`, as a linear isometry. -/
def rot (ψ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := rotFun ψ
  invFun := rotFun (-ψ)
  left_inv x := by
    have h := sin_sq_add_cos_sq ψ
    apply plane_ext
    · simp; linear_combination x 0 * h
    · simp; linear_combination x 1 * h
  right_inv x := by
    have h := sin_sq_add_cos_sq ψ
    apply plane_ext
    · simp; linear_combination x 0 * h
    · simp; linear_combination x 1 * h
  map_add' x y := by apply plane_ext <;> simp <;> ring
  map_smul' c x := by apply plane_ext <;> simp <;> ring
  norm_map' x := by
    have h := sin_sq_add_cos_sq ψ
    have h1 := norm_sq (rotFun ψ x)
    have h2 := norm_sq x
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖rotFun ψ x‖ ^ 2 = _
    rw [h1, h2]
    simp only [rotFun_zero, rotFun_one]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

@[simp] lemma rot_zero (ψ : ℝ) (x : Plane) : rot ψ x 0 = cos ψ * x 0 - sin ψ * x 1 := rfl
@[simp] lemma rot_one (ψ : ℝ) (x : Plane) : rot ψ x 1 = sin ψ * x 0 + cos ψ * x 1 := rfl

lemma rot_u (ψ θ : ℝ) : rot ψ (u θ) = u (θ + ψ) := by
  apply plane_ext
  · simp [cos_add]; ring
  · simp [sin_add]; ring

/-- The motion `x ↦ ρ x + a`, where `ρ` is the rotation by `ψ`. -/
def motion (ψ : ℝ) (a : Plane) (x : Plane) : Plane := rot ψ x + a

end Arche.Lessons.IntegralGeometry.Lines
