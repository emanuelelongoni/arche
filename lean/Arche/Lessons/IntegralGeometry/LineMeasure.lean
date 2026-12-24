import Arche.Lessons.IntegralGeometry.Lines
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# The invariant measure on the lines of the plane (`geo.integral.line-measure`)

A motion `x ↦ ρ x + a` acts on lines by taking images. The measure `μ` is invariant, every
invariant measure that is finite on the lines meeting a disc is a multiple of `μ`, and no
invariant probability measure exists. The angles modulo `2π` are the points of `AddCircle (2π)`.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace Arche.Lessons.IntegralGeometry.LineMeasure

open Lines

/-! ### Step 1: motions in coordinates -/

lemma rot_neg_rot (ψ : ℝ) (x : Plane) : rot (-ψ) (rot ψ x) = x := (rot ψ).symm_apply_apply x

lemma rot_rot_neg (ψ : ℝ) (x : Plane) : rot ψ (rot (-ψ) x) = x := (rot ψ).apply_symm_apply x

/-- The image of `ℓ_{θ,p}` under `x ↦ ρ_ψ x + a` is `ℓ_{θ+ψ, p+⟪a, u(θ+ψ)⟫}`. -/
theorem motion_image_lineSet (ψ : ℝ) (a : Plane) (θ p : ℝ) :
    motion ψ a '' lineSet θ p = lineSet (θ + ψ) (p + ⟪a, u (θ + ψ)⟫) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_lineSet] at hx ⊢
    rw [motion, inner_add_left, ← rot_u, (rot ψ).inner_map_map, hx]
  · intro hy
    rw [mem_lineSet] at hy
    refine ⟨rot (-ψ) (y - a), ?_, by rw [motion, rot_rot_neg, sub_add_cancel]⟩
    rw [mem_lineSet, ← (rot ψ).inner_map_map, rot_rot_neg, rot_u, inner_sub_left, hy]
    ring

/-- A motion maps lines to lines. -/
def act (ψ : ℝ) (a : Plane) (l : Line) : Line :=
  ⟨motion ψ a '' l.1, by
    obtain ⟨θ, p, rfl⟩ := exists_mk l
    exact motion_image_lineSet ψ a θ p ▸ isLine_lineSet _ _⟩

theorem act_mk (ψ : ℝ) (a : Plane) (θ p : ℝ) :
    act ψ a (mk θ p) = mk (θ + ψ) (p + ⟪a, u (θ + ψ)⟫) :=
  Subtype.ext (motion_image_lineSet ψ a θ p)

lemma motion_inv (ψ : ℝ) (a x : Plane) : motion (-ψ) (-rot (-ψ) a) (motion ψ a x) = x := by
  simp only [motion, map_add, rot_neg_rot]; abel

lemma motion_inv' (ψ : ℝ) (a x : Plane) : motion ψ a (motion (-ψ) (-rot (-ψ) a) x) = x := by
  simp only [motion, map_add, map_neg, rot_rot_neg]; abel

lemma act_inv (ψ : ℝ) (a : Plane) (l : Line) : act (-ψ) (-rot (-ψ) a) (act ψ a l) = l := by
  apply Subtype.ext
  change motion _ _ '' (motion _ _ '' l.1) = l.1
  simp [image_image, motion_inv]

lemma act_inv' (ψ : ℝ) (a : Plane) (l : Line) : act ψ a (act (-ψ) (-rot (-ψ) a) l) = l := by
  apply Subtype.ext
  change motion _ _ '' (motion _ _ '' l.1) = l.1
  simp [image_image, motion_inv']

lemma act_image_eq_preimage (ψ : ℝ) (a : Plane) (S : Set Line) :
    act ψ a '' S = act (-ψ) (-rot (-ψ) a) ⁻¹' S :=
  congrFun (image_eq_preimage_of_inverse (act_inv ψ a) (act_inv' ψ a)) S

lemma measurable_of_comp_mkP {β : Type*} [MeasurableSpace β] {f : Line → β}
    (hf : Measurable fun q => f (mkP q)) : Measurable f := by
  intro S hS
  rw [measurableSet_iff]
  exact (measurable_fst measurableSet_Ico).inter (hf hS)

lemma measurable_act (ψ : ℝ) (a : Plane) : Measurable (act ψ a) := by
  apply measurable_of_comp_mkP
  have h : (fun q => act ψ a (mkP q)) =
      fun q : ℝ × ℝ => mkP (q.1 + ψ, q.2 + ⟪a, u (q.1 + ψ)⟫) := by
    ext1 q; exact act_mk ψ a q.1 q.2
  rw [h]
  refine measurable_mkP.comp (Continuous.measurable ?_)
  have := continuous_u
  fun_prop

/-! ### Step 2: part (a) -/

lemma setLIntegral_shift {f : ℝ → ℝ≥0∞} (hf : Function.Periodic f (2 * π)) (ψ : ℝ) :
    ∫⁻ θ in Ico 0 (2 * π), f (θ + ψ) = ∫⁻ θ in Ico 0 (2 * π), f θ := by
  have h2 : 0 < 2 * π := by positivity
  have hpre : (fun x : ℝ => x + ψ) ⁻¹' Ico ψ (ψ + 2 * π) = Ico 0 (2 * π) := by
    ext x; simp only [mem_preimage, mem_Ico]; constructor <;> rintro ⟨h, h'⟩ <;>
      constructor <;> linarith
  rw [← hpre, (measurePreserving_add_right volume ψ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight ψ).measurableEmbedding f, hpre,
    setLIntegral_congr Ico_ae_eq_Ioc, setLIntegral_congr Ico_ae_eq_Ioc]
  have h1 := isAddFundamentalDomain_Ioc h2 ψ
  have h3 := isAddFundamentalDomain_Ioc h2 0
  rw [zero_add] at h3
  refine h1.setLIntegral_eq h3 f ?_
  rintro ⟨g, hg⟩ x
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
  change f (n • (2 * π) + x) = f x
  rw [add_comm]
  exact hf.zsmul n x

theorem lintegral_act {F : Line → ℝ≥0∞} (hF : Measurable F) (ψ : ℝ) (a : Plane) :
    ∫⁻ l, F (act ψ a l) ∂μ = ∫⁻ l, F l ∂μ := by
  rw [lintegral_μ_two_pi (F := fun l => F (act ψ a l)) (hF.comp (measurable_act ψ a)), lintegral_μ_two_pi hF]
  congr 1
  rw [← setLIntegral_shift (f := fun θ => ∫⁻ p, F (mk θ p)) (fun θ => by simp [mk_add_two_pi]) ψ]
  refine lintegral_congr fun θ => ?_
  simp_rw [act_mk]
  exact lintegral_add_right_eq_self (fun p => F (mk (θ + ψ) p)) _

/-- Part (a): `μ` is invariant under all motions. -/
theorem μ_act {S : Set Line} (hS : MeasurableSet S) (ψ : ℝ) (a : Plane) :
    μ (act ψ a '' S) = μ S := by
  rw [act_image_eq_preimage]
  have h := lintegral_act (F := S.indicator 1) (measurable_one.indicator hS) (-ψ) (-rot (-ψ) a)
  have hc : (fun l => S.indicator (1 : Line → ℝ≥0∞) (act (-ψ) (-rot (-ψ) a) l)) =
      (act (-ψ) (-rot (-ψ) a) ⁻¹' S).indicator 1 := rfl
  rw [hc, lintegral_indicator_one hS, lintegral_indicator_one (measurable_act _ _ hS)] at h
  exact h

/-! ### Step 3: rotations split a measure -/

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The angles modulo `2π`. -/
abbrev C := AddCircle (2 * π)

/-- The coordinates with `0 ≤ θ < π`. -/
def coord (l : Line) : ℝ × ℝ := (existsUnique_mk l).choose

lemma coord_mem (l : Line) : (coord l).1 ∈ Ico 0 π := (existsUnique_mk l).choose_spec.1.1
lemma mk_coord (l : Line) : mk (coord l).1 (coord l).2 = l :=
  (existsUnique_mk l).choose_spec.1.2.symm
lemma coord_mk {θ p : ℝ} (hθ : θ ∈ Ico 0 π) : coord (mk θ p) = (θ, p) := by
  obtain ⟨h1, h2⟩ := mk_injOn (coord_mem (mk θ p)) hθ (mk_coord (mk θ p))
  exact Prod.ext h1 h2

lemma measurable_coord : Measurable coord := by
  intro M hM
  rw [measurableSet_iff]
  have : {q : ℝ × ℝ | q.1 ∈ Ico 0 π ∧ mkP q ∈ coord ⁻¹' M} = {q | q.1 ∈ Ico 0 π} ∩ M := by
    ext ⟨θ, p⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mkP]
    refine and_congr_right fun h => ?_
    rw [coord_mk h]
  rw [this]
  exact (measurable_fst measurableSet_Ico).inter hM

/-- The two pairs of a line modulo `2π`. -/
def j₁ (l : Line) : C × ℝ := (((coord l).1 : ℝ), (coord l).2)
def j₂ (l : Line) : C × ℝ := (((coord l).1 + π : ℝ), -(coord l).2)

lemma measurable_j₁ : Measurable j₁ :=
  (AddCircle.measurable_mk'.comp measurable_coord.fst).prodMk measurable_coord.snd
lemma measurable_j₂ : Measurable j₂ :=
  (AddCircle.measurable_mk'.comp (measurable_coord.fst.add_const π)).prodMk measurable_coord.snd.neg

/-- The sum of a function over the two pairs of a line. -/
def pairSum (G : C × ℝ → ℝ≥0∞) (l : Line) : ℝ≥0∞ := G (j₁ l) + G (j₂ l)

lemma coe_add_two_pi (x : ℝ) : ((x + 2 * π : ℝ) : C) = x := AddCircle.coe_add_period _ x

/-- The two pairs can be read off from any pair of coordinates. -/
lemma pairSum_mk (G : C × ℝ → ℝ≥0∞) (θ p : ℝ) :
    pairSum G (mk θ p) = G ((θ : ℝ), p) + G ((θ + π : ℝ), -p) := by
  have h2 : 0 < 2 * π := by positivity
  have key : ∀ θ ∈ Ico 0 (2 * π), pairSum G (mk θ p) = G ((θ : ℝ), p) + G ((θ + π : ℝ), -p) := by
    intro θ hθ
    rcases lt_or_ge θ π with h | h
    · simp [pairSum, j₁, j₂, coord_mk ⟨hθ.1, h⟩]
    · have h1 : mk θ p = mk (θ - π) (-p) := by
        have := mk_add_pi (θ - π) (-p)
        rwa [sub_add_cancel, neg_neg] at this
      have h3 : ((θ - π : ℝ) : C) = ((θ + π : ℝ) : C) := by
        rw [← coe_add_two_pi]; congr 1; ring
      rw [h1, pairSum, j₁, j₂, coord_mk ⟨by linarith, by linarith [hθ.2]⟩]
      simp only [sub_add_cancel, neg_neg, h3]
      exact add_comm _ _
  have hm : toIcoMod h2 0 θ ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico h2 0 θ
  rw [zero_add] at hm
  have h' := toIcoMod_add_toIcoDiv_zsmul h2 0 θ
  have hc : ((toIcoMod h2 0 θ : ℝ) : C) = θ := by
    have h3 : ((toIcoDiv h2 0 θ • (2 * π) : ℝ) : C) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨_, rfl⟩
    conv_rhs => rw [← h', AddCircle.coe_add, h3, add_zero]
  have hmk : mk θ p = mk (toIcoMod h2 0 θ) p := by
    rw [zsmul_eq_mul] at h'
    have := mk_add_int_mul_two_pi (toIcoMod h2 0 θ) p (toIcoDiv h2 0 θ)
    rwa [h'] at this
  have := key _ hm
  rw [hmk, this, AddCircle.coe_add, AddCircle.coe_add, hc]

/-- The measure `ν̃` of the text: half the number of pairs in a set, integrated over the lines. -/
def lift (ν : Measure Line) : Measure (C × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • (ν.map j₁ + ν.map j₂)

lemma lintegral_lift (ν : Measure Line) {G : C × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂(lift ν) = 2⁻¹ * ∫⁻ l, pairSum G l ∂ν := by
  rw [lift, lintegral_smul_measure, lintegral_add_measure, lintegral_map hG measurable_j₁,
    lintegral_map hG measurable_j₂, ← lintegral_add_left (f := fun l => G (j₁ l)) (hG.comp measurable_j₁)]
  rfl

/-- The representative of an angle in `[0, 2π)`. -/
def ang (c : C) : ℝ := ((AddCircle.measurableEquivIco (2 * π) 0) c).1

lemma measurable_ang : Measurable ang :=
  Measurable.subtype_val (AddCircle.measurableEquivIco (2 * π) 0).measurable

lemma ang_coe (θ : ℝ) : ang (θ : C) = toIcoMod (Fact.out : 0 < 2 * π) 0 θ := rfl

attribute [irreducible] ang

/-- The line with an angle in the circle. -/
def mkC (q : C × ℝ) : Line := mkP (ang q.1, q.2)

lemma measurable_mkC : Measurable mkC :=
  measurable_mkP.comp ((measurable_ang.comp measurable_fst).prodMk measurable_snd)

lemma mkC_coe (θ p : ℝ) : mkC ((θ : ℝ), p) = mk θ p := by
  have h2 : 0 < 2 * π := Fact.out
  have h' := toIcoMod_add_toIcoDiv_zsmul h2 0 θ
  rw [zsmul_eq_mul] at h'
  have := mk_add_int_mul_two_pi (toIcoMod h2 0 θ) p (toIcoDiv h2 0 θ)
  rw [h'] at this
  rw [mkC, ang_coe, this]
  rfl

/-- `∫ F dν = ∫ F(ℓ_{θ,p}) dν̃`. -/
lemma lintegral_eq_lift (ν : Measure Line) {F : Line → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ l, F l ∂ν = ∫⁻ q, F (mkC q) ∂(lift ν) := by
  rw [lintegral_lift ν (G := fun q => F (mkC q)) (hF.comp measurable_mkC)]
  have : ∀ l, pairSum (fun q => F (mkC q)) l = 2 * F l := fun l => by
    obtain ⟨θ, p, rfl⟩ := exists_mk l
    rw [pairSum_mk, mkC_coe, mkC_coe, mk_add_pi, two_mul]
  simp_rw [this]
  rw [lintegral_const_mul _ hF, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- `ν` is invariant under all motions. -/
def Invariant (ν : Measure Line) : Prop :=
  ∀ (ψ : ℝ) (a : Plane) (S : Set Line), MeasurableSet S → ν (act ψ a '' S) = ν S

lemma Invariant.map_eq {ν : Measure Line} (hν : Invariant ν) (ψ : ℝ) (a : Plane) :
    ν.map (act ψ a) = ν := by
  ext S hS
  rw [Measure.map_apply (measurable_act ψ a) hS, ← hν ψ a _ (measurable_act ψ a hS),
    image_preimage_eq S fun l => ⟨_, act_inv' ψ a l⟩]

lemma Invariant.lintegral_act {ν : Measure Line} (hν : Invariant ν) (ψ : ℝ) (a : Plane)
    {F : Line → ℝ≥0∞} (hF : Measurable F) : ∫⁻ l, F (act ψ a l) ∂ν = ∫⁻ l, F l ∂ν := by
  conv_rhs => rw [← hν.map_eq ψ a]
  rw [lintegral_map hF (measurable_act ψ a)]

lemma measurable_pairSum {G : C × ℝ → ℝ≥0∞} (hG : Measurable G) : Measurable (pairSum G) :=
  (hG.comp measurable_j₁).add (hG.comp measurable_j₂)

/-- `ν̃` does not change if the angle is shifted modulo `2π`. -/
lemma lift_shift {ν : Measure Line} (hν : Invariant ν) (c : C) {G : C × ℝ → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ q, G (q.1 + c, q.2) ∂(lift ν) = ∫⁻ q, G q ∂(lift ν) := by
  obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hG' : Measurable fun q : C × ℝ => G (q.1 + (ψ : C), q.2) :=
    hG.comp ((measurable_fst.add_const _).prodMk measurable_snd)
  refine (lintegral_lift ν hG').trans ?_
  rw [lintegral_lift ν hG, ← hν.lintegral_act ψ 0 (measurable_pairSum hG)]
  congr 1
  refine lintegral_congr fun l => ?_
  obtain ⟨θ, p, rfl⟩ := exists_mk l
  rw [act_mk, pairSum_mk, pairSum_mk, inner_zero_left, add_zero]
  congr 3
  rw [← AddCircle.coe_add]; congr 1; ring

/-- The cosine on the circle of angles. -/
def cosC : C → ℝ := Real.Angle.cos
lemma continuous_cosC : Continuous cosC := Real.Angle.continuous_cos
lemma cosC_coe (θ : ℝ) : cosC θ = cos θ := Real.Angle.cos_coe θ

/-- The translation by `(s, 0)` does not change `ν̃`. -/
lemma lift_translate {ν : Measure Line} (hν : Invariant ν) (s : ℝ) {G : C × ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ q, G (q.1, q.2 + s * cosC q.1) ∂(lift ν) = ∫⁻ q, G q ∂(lift ν) := by
  have hG' : Measurable fun q : C × ℝ => G (q.1, q.2 + s * cosC q.1) := by
    refine hG.comp (Continuous.measurable ?_)
    have := continuous_cosC
    fun_prop
  refine (lintegral_lift ν hG').trans ?_
  rw [lintegral_lift ν hG, ← hν.lintegral_act 0 !₂[s, 0] (measurable_pairSum hG)]
  congr 1
  refine lintegral_congr fun l => ?_
  obtain ⟨θ, p, rfl⟩ := exists_mk l
  rw [act_mk, pairSum_mk, pairSum_mk, cosC_coe, cosC_coe, inner_u]
  simp [cos_add_pi]
  ring_nf

/-- `ν` is finite on the lines that meet a given disc. -/
def FiniteOnDiscs (ν : Measure Line) : Prop :=
  ∀ (x : Plane) (r : ℝ), ν {l | (l.1 ∩ Metric.closedBall x r).Nonempty} < ∞

lemma mem_disc_of_abs_le {θ p r : ℝ} (h : |p| ≤ r) :
    ((mk θ p).1 ∩ Metric.closedBall 0 r).Nonempty := by
  refine ⟨p • u θ, ?_, by simpa [norm_smul] using h⟩
  change ⟪p • u θ, u θ⟫ = p
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; simp

lemma lift_bounded_lt_top {ν : Measure Line} (hν : FiniteOnDiscs ν) (r : ℝ) :
    lift ν (univ ×ˢ Icc (-r) r) < ∞ := by
  have hm : MeasurableSet ((univ : Set C) ×ˢ Icc (-r) r) := MeasurableSet.univ.prod measurableSet_Icc
  have hle : ∀ j : Line → C × ℝ, (j = j₁ ∨ j = j₂) → j ⁻¹' (univ ×ˢ Icc (-r) r) ⊆
      {l | (l.1 ∩ Metric.closedBall 0 r).Nonempty} := by
    intro j hj l hl
    have : |(coord l).2| ≤ r := by
      rcases hj with rfl | rfl
      · exact abs_le.2 hl.2
      · have h := abs_le.2 hl.2
        simpa [j₂] using h
    have := mem_disc_of_abs_le (θ := (coord l).1) this
    rwa [mk_coord] at this
  rw [lift, _root_.smul_apply, _root_.add_apply, Measure.map_apply measurable_j₁ hm,
    Measure.map_apply measurable_j₂ hm]
  refine ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact (measure_mono (hle _ (Or.inl rfl))).trans_lt (hν 0 r)
  · exact (measure_mono (hle _ (Or.inr rfl))).trans_lt (hν 0 r)

/-- The factor `λ`. -/
def lam (ν : Measure Line) : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (lift ν).map Prod.snd

lemma isFiniteMeasureOnCompacts_lam {ν : Measure Line} (hν : FiniteOnDiscs ν) :
    IsFiniteMeasureOnCompacts (lam ν) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  have hsub : K ⊆ Icc (-r) r := fun x hx => abs_le.1 (hr x hx)
  refine (measure_mono hsub).trans_lt ?_
  rw [lam, _root_.smul_apply, Measure.map_apply measurable_snd measurableSet_Icc]
  refine ENNReal.mul_lt_top (by simp [pi_pos]) ?_
  have : Prod.snd ⁻¹' Icc (-r) r = (univ : Set C) ×ˢ Icc (-r) r := by ext; simp
  rw [this]
  exact lift_bounded_lt_top hν r

/-- For bounded `B` the measure `A ↦ ν̃ (A × B)` is `λ(B)` times the length. -/
lemma lift_prod_of_bounded {ν : Measure Line} (hν : Invariant ν) (hf : FiniteOnDiscs ν)
    {B : Set ℝ} (hB : MeasurableSet B) {r : ℝ} (hBr : B ⊆ Icc (-r) r) {A : Set C}
    (hA : MeasurableSet A) : lift ν (A ×ˢ B) = volume A * lam ν B := by
  set κ : Measure C := ((lift ν).restrict (univ ×ˢ B)).map Prod.fst with hκ
  have hUB : MeasurableSet ((univ : Set C) ×ˢ B) := MeasurableSet.univ.prod hB
  have happ : ∀ A : Set C, MeasurableSet A → κ A = lift ν (A ×ˢ B) := fun A hA => by
    rw [hκ, Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
    congr 1
    ext q; simp
  have hfin : IsFiniteMeasure κ := ⟨by
    rw [happ _ MeasurableSet.univ]
    exact (measure_mono (prod_mono_right hBr)).trans_lt (lift_bounded_lt_top hf r)⟩
  have hinv : κ.IsAddLeftInvariant := ⟨fun c => by
    ext S hS
    have hS' : MeasurableSet ((fun x => c + x) ⁻¹' S) := measurable_const_add c hS
    rw [Measure.map_apply (measurable_const_add c) hS, happ _ hS', happ _ hS,
      ← lintegral_indicator_one (hS'.prod hB), ← lintegral_indicator_one (hS.prod hB),
      ← lift_shift hν c (measurable_one.indicator (hS.prod hB))]
    refine lintegral_congr fun q => ?_
    have hq : q ∈ ((fun x => c + x) ⁻¹' S) ×ˢ B ↔ (q.1 + c, q.2) ∈ S ×ˢ B := by
      rw [mem_prod, mem_prod, mem_preimage, add_comm c]
    by_cases h : q ∈ ((fun x => c + x) ⁻¹' S) ×ˢ B
    · rw [indicator_of_mem h, indicator_of_mem (hq.1 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (hq.not.1 h)]⟩
  have hc := Measure.isAddLeftInvariant_eq_smul κ (volume : Measure C)
  set c := Measure.addHaarScalarFactor κ (volume : Measure C)
  have hp : ENNReal.ofReal (2 * π) ≠ 0 := by simp [pi_pos]
  have huniv : κ univ = c * ENNReal.ofReal (2 * π) := by
    conv_lhs => rw [hc]
    rw [_root_.smul_apply, AddCircle.measure_univ]; rfl
  have hlam : lam ν B = c := by
    rw [lam, _root_.smul_apply, Measure.map_apply measurable_snd hB]
    have : Prod.snd ⁻¹' B = (univ : Set C) ×ˢ B := by ext; simp
    rw [this, ← happ _ MeasurableSet.univ, huniv, smul_eq_mul, mul_comm (c : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top, one_mul]
  rw [← happ A hA, hlam]
  conv_lhs => rw [hc]
  rw [_root_.smul_apply]; exact mul_comm _ _

/-- Step 3: `ν̃` is the product of the length and `λ`. -/
theorem lift_eq_prod {ν : Measure Line} (hν : Invariant ν) (hf : FiniteOnDiscs ν) :
    lift ν = (volume : Measure C).prod (lam ν) := by
  have := isFiniteMeasureOnCompacts_lam hf
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have hBU : B = ⋃ n : ℕ, B ∩ Icc (-(n : ℝ)) n := by
    rw [← inter_iUnion]
    refine (inter_eq_left.2 fun x _ => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩
  have hmono : Monotone fun n : ℕ => B ∩ Icc (-(n : ℝ)) n := fun m n hmn => by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact inter_subset_inter_right _ (Icc_subset_Icc (by linarith) this)
  have h1 : lift ν (A ×ˢ B) = ⨆ n : ℕ, lift ν (A ×ˢ (B ∩ Icc (-(n : ℝ)) n)) := by
    conv_lhs => rw [hBU, prod_iUnion]
    exact Monotone.measure_iUnion fun m n hmn => prod_mono_right (hmono hmn)
  have h2 : lam ν B = ⨆ n : ℕ, lam ν (B ∩ Icc (-(n : ℝ)) n) := by
    conv_lhs => rw [hBU]
    exact hmono.measure_iUnion
  rw [h1, h2, ENNReal.mul_iSup]
  exact iSup_congr fun n =>
    lift_prod_of_bounded hν hf (hB.inter measurableSet_Icc) inter_subset_right hA

/-! ### Step 4: the second factor -/

lemma continuous_integral_shift (lam : Measure ℝ) [IsFiniteMeasureOnCompacts lam]
    (g : CompactlySupportedContinuousMap ℝ ℝ≥0) : Continuous fun x => ∫ p, (g (p + x) : ℝ) ∂lam := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨R, hR⟩ := g.hasCompactSupport.isBounded.exists_norm_le
  set s := Icc (-(R + |x₀| + 1)) (R + |x₀| + 1)
  have hc : Continuous fun x => ∫ p in s, (g (p + x) : ℝ) ∂lam :=
    continuous_parametric_integral_of_continuous (f := fun x p => (g (p + x) : ℝ))
      (by have := g.continuous; fun_prop) isCompact_Icc
  refine hc.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  by_contra hne
  have hmem : p + x ∈ tsupport g := subset_tsupport _ (by simpa using hne)
  have h1 := hR _ hmem
  rw [Real.norm_eq_abs] at h1
  rw [Metric.mem_ball, Real.dist_eq] at hx
  apply hp
  have h3 := abs_le.1 h1
  have h4 := abs_lt.1 hx
  have h5 := abs_le.1 (le_refl |x₀|)
  constructor <;> linarith

lemma lam_invariant {ν : Measure Line} (hν : Invariant ν) (hf : FiniteOnDiscs ν) :
    (lam ν).IsAddLeftInvariant := by
  have := isFiniteMeasureOnCompacts_lam hf
  refine ⟨fun s => ?_⟩
  have : IsFiniteMeasureOnCompacts ((lam ν).map (s + ·)) :=
    ⟨fun K hK => by
      rw [Measure.map_apply (measurable_const_add s) hK.measurableSet]
      exact ((Homeomorph.addLeft s).isCompact_preimage.2 hK).measure_lt_top⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun g => ?_
  have hgm : Measurable g := g.continuous.measurable
  set Φ : ℝ → ℝ := fun x => ∫ p, (g (p + x) : ℝ) ∂(lam ν) with hΦ
  have hΦc : Continuous Φ := continuous_integral_shift _ g
  have hint : ∀ x, ENNReal.ofReal (Φ x) = ∫⁻ p, (g (p + x) : ℝ≥0∞) ∂(lam ν) := fun x => by
    have hi : Integrable (fun p => (g (p + x) : ℝ)) (lam ν) := by
      refine Continuous.integrable_of_hasCompactSupport (by have := g.continuous; fun_prop) ?_
      exact (g.hasCompactSupport.comp_homeomorph (Homeomorph.addRight x)).comp_left
        (g := ((↑) : ℝ≥0 → ℝ)) rfl
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun p => (g _).2)]
    simp
  have hae : (fun c : C => ENNReal.ofReal (Φ (s * cosC c))) =ᵐ[volume]
      fun _ => ENNReal.ofReal (Φ 0) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ?_ measurable_const ?_
    · have := continuous_cosC
      exact (ENNReal.continuous_ofReal.comp (hΦc.comp (by fun_prop))).measurable
    · intro A hA _
      have hG : Measurable fun q : C × ℝ => A.indicator 1 q.1 * (g q.2 : ℝ≥0∞) :=
        ((measurable_one.indicator hA).comp measurable_fst).mul
          (hgm.comp measurable_snd).coe_nnreal_ennreal
      have h := lift_translate hν s hG
      have hG' : Measurable fun q : C × ℝ =>
          A.indicator 1 q.1 * (g (q.2 + s * cosC q.1) : ℝ≥0∞) := by
        have hm : Measurable fun q : C × ℝ => (q.1, q.2 + s * cosC q.1) := by
          refine Continuous.measurable ?_
          have := continuous_cosC
          fun_prop
        exact hG.comp hm
      simp only at h
      rw [lift_eq_prod hν hf, lintegral_prod _ hG.aemeasurable,
        lintegral_prod _ hG'.aemeasurable] at h
      have e1 : ∀ (c : C) (x : ℝ), ∫⁻ p, A.indicator 1 c * (g (p + x) : ℝ≥0∞) ∂(lam ν) =
          A.indicator (fun _ => ENNReal.ofReal (Φ x)) c := fun c x => by
        rw [lintegral_const_mul _ (by fun_prop), hint]
        by_cases hc : c ∈ A <;> simp [hc]
      have e2 : ∀ c : C, ∫⁻ p, A.indicator 1 c * (g p : ℝ≥0∞) ∂(lam ν) =
          A.indicator (fun _ => ENNReal.ofReal (Φ 0)) c := fun c => by
        simpa using e1 c 0
      simp_rw [e1, e2] at h
      rw [← lintegral_indicator hA, ← lintegral_indicator hA]
      exact h
  have hall : (fun c : C => ENNReal.ofReal (Φ (s * cosC c))) = fun _ => ENNReal.ofReal (Φ 0) := by
    refine Continuous.ae_eq_iff_eq volume ?_ continuous_const |>.1 hae
    have := continuous_cosC
    exact ENNReal.continuous_ofReal.comp (hΦc.comp (by fun_prop))
  have h0 := congrFun hall ((0 : ℝ) : C)
  have hnn : ∀ x, 0 ≤ Φ x := fun x => integral_nonneg fun p => (g _).2
  rw [cosC_coe, cos_zero, mul_one, ENNReal.ofReal_eq_ofReal_iff (hnn _) (hnn _)] at h0
  rw [integral_map (measurable_const_add s).aemeasurable (by have := g.continuous; fun_prop)]
  simpa [hΦ, add_comm] using h0

/-- Part (b): every invariant measure that is finite on the lines meeting a disc is a multiple
of `μ`. -/
theorem eq_smul_μ {ν : Measure Line} (hν : Invariant ν) (hf : FiniteOnDiscs ν) :
    ∃ c : ℝ≥0, ν = c • μ := by
  have := isFiniteMeasureOnCompacts_lam hf
  have := lam_invariant hν hf
  have hl := Measure.isAddLeftInvariant_eq_smul (lam ν) (volume : Measure ℝ)
  set k := Measure.addHaarScalarFactor (lam ν) (volume : Measure ℝ)
  refine ⟨2 * k, ?_⟩
  ext S hS
  have hF : Measurable (S.indicator (1 : Line → ℝ≥0∞)) := measurable_one.indicator hS
  have h1 : ν S = ∫⁻ c : C, k * ∫⁻ p, S.indicator 1 (mkC (c, p)) := by
    rw [← lintegral_indicator_one hS, lintegral_eq_lift ν hF, lift_eq_prod hν hf,
      lintegral_prod (fun q => S.indicator (1 : Line → ℝ≥0∞) (mkC q))
      (hF.comp measurable_mkC).aemeasurable, hl]
    simp_rw [lintegral_smul_measure]
    rfl
  have h2 := AddCircle.lintegral_preimage (2 * π) 0
    fun c : C => k * ∫⁻ p, S.indicator (1 : Line → ℝ≥0∞) (mkC (c, p))
  simp_rw [mkC_coe] at h2
  have h3 : Measurable fun θ => ∫⁻ p, S.indicator (1 : Line → ℝ≥0∞) (mk θ p) :=
    Measurable.lintegral_prod_right' (f := fun q => S.indicator (1 : Line → ℝ≥0∞) (mkP q))
      (hF.comp measurable_mkP)
  rw [h1, ← h2, _root_.smul_apply, ← lintegral_indicator_one hS, lintegral_μ_two_pi hF, zero_add,
    ← setLIntegral_congr Ico_ae_eq_Ioc, lintegral_const_mul _ h3, ENNReal.smul_def, smul_eq_mul,
    ← mul_assoc, ENNReal.coe_mul, mul_comm (((2 : ℝ≥0) : ℝ≥0∞)), mul_assoc (k : ℝ≥0∞)]
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 from rfl, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- The measure of all lines is infinite. -/
lemma μ_univ : μ univ = ∞ := by
  rw [μ, Measure.map_apply measurable_mkP MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod]
  simp [pi_pos, ENNReal.mul_top]

/-- Part (c): no probability measure on the lines is invariant under all motions. -/
theorem no_invariant_probability : ¬ ∃ ν : Measure Line, IsProbabilityMeasure ν ∧ Invariant ν := by
  rintro ⟨ν, hp, hν⟩
  obtain ⟨c, hc⟩ := eq_smul_μ hν fun _ _ => measure_lt_top ν _
  have h1 : ν univ = 1 := measure_univ
  rw [hc, _root_.smul_apply, μ_univ] at h1
  rcases eq_or_ne c 0 with rfl | h0
  · simp at h1
  · have : c • (∞ : ℝ≥0∞) = ∞ := ENNReal.mul_top (by simpa using h0)
    simp [this] at h1

/-- `geo.integral.line-measure.proof`: parts (a), (b) and (c). -/
theorem line_measure :
    Invariant μ ∧
    (∀ ν : Measure Line, Invariant ν → FiniteOnDiscs ν → ∃ c : ℝ≥0, ν = c • μ) ∧
    ¬ ∃ ν : Measure Line, IsProbabilityMeasure ν ∧ Invariant ν :=
  ⟨fun ψ a _ hS => μ_act hS ψ a, fun _ => eq_smul_μ, no_invariant_probability⟩

end Arche.Lessons.IntegralGeometry.LineMeasure

