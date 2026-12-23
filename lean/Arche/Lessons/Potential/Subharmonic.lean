import Mathlib
import Arche.Lessons.Pde.MeanValue
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Arche.Lessons.Potential.Subharmonic
open Arche.Lessons.Pde.MeanValue

/-! The atom ana.potential.subharmonic, with values in `EReal`.

The integral of a function with values in `EReal` is the integral of its positive part minus the
integral of its negative part, both as Lebesgue integrals in `[0,∞]`. For a function that is bounded
from above and a finite measure the first number is finite. So the difference is a real number
(`eint_real`: the ordinary integral) or `⊥`. The averages over balls and spheres are the integrals
for the normalised measures `nb x r` and `ns n`. -/

section Integral
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {v w : α → EReal} {f : α → ℝ} {M c : ℝ}

/-- Positive part minus negative part. -/
def eint (μ : Measure α) (v : α → EReal) : EReal :=
  ((∫⁻ x, (v x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-v x).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- For an integrable real function this is the ordinary integral. -/
lemma eint_real (hf : Integrable f μ) :
    eint μ (fun x => (f x : EReal)) = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  have p : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤ := hf.lintegral_lt_top.ne
  have q : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,EReal.coe_sub]
  unfold eint
  simp only [← EReal.coe_neg,EReal.real_coe_toENNReal]
  rw [EReal.coe_toReal_ennreal_aux p,EReal.coe_toReal_ennreal_aux q]
where
  EReal.coe_toReal_ennreal_aux {a : ℝ≥0∞} (h : a ≠ ⊤) : ((a.toReal : ℝ) : EReal) = (a : EReal) :=
    EReal.coe_ennreal_toReal h

lemma eint_congr (h : v =ᵐ[μ] w) : eint μ v = eint μ w := by
  unfold eint
  rw [lintegral_congr_ae (h.mono fun x e => congrArg EReal.toENNReal e),
    lintegral_congr_ae (h.mono fun x e => congrArg (fun a : EReal => (-a).toENNReal) e)]

lemma eint_mono (h : ∀ᵐ x ∂μ, v x ≤ w x) : eint μ v ≤ eint μ w :=
  EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae
    (h.mono fun _ e => EReal.toENNReal_le_toENNReal e)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae
    (h.mono fun _ e => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr e))))

lemma split {a : EReal} (h : a ≤ M) : ((M:EReal) - a).toENNReal + a.toENNReal + ENNReal.ofReal (-M)
    = (-a).toENNReal + ENNReal.ofReal M := by
  induction a with
  | bot => simp
  | top => simp at h
  | coe a =>
    have h : a ≤ M := by exact_mod_cast h
    rw [← EReal.coe_sub,← EReal.coe_neg]
    simp only [EReal.real_coe_toENNReal]
    rcases le_total 0 a with s|s <;> rcases le_total 0 M with t|t
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr t),ENNReal.ofReal_of_nonpos (neg_nonpos.mpr s),
        ← ENNReal.ofReal_add (sub_nonneg.mpr h) s]
      simp
    · have : a = 0 := by linarith
      have : M = 0 := by linarith
      simp [*]
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr t),ENNReal.ofReal_of_nonpos s,
        ← ENNReal.ofReal_add (neg_nonneg.mpr s) t]
      simp only [add_zero]
      congr 1
      ring
    · rw [ENNReal.ofReal_of_nonpos t,ENNReal.ofReal_of_nonpos s,add_zero,add_zero,
        ← ENNReal.ofReal_add (sub_nonneg.mpr h) (neg_nonneg.mpr t)]
      congr 1
      ring

variable [IsProbabilityMeasure μ]

/-- For a probability measure and `v ≤ M` the integral is `M` minus the integral of `M - v ≥ 0`. -/
lemma eint_eq (hm : AEMeasurable v μ) (h : ∀ᵐ x ∂μ, v x ≤ M) :
    eint μ v = (M : EReal) - ((∫⁻ x, ((M:EReal) - v x).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  have mv : AEMeasurable (fun x => (v x).toENNReal) μ := measurable_ereal_toENNReal.comp_aemeasurable hm
  have mw : AEMeasurable (fun x => (-v x).toENNReal) μ :=
    measurable_ereal_toENNReal.comp_aemeasurable hm.neg
  have e := lintegral_congr_ae (h.mono fun x hx => split hx)
  rw [lintegral_add_right _ measurable_const,lintegral_add_right' _ mv,
    lintegral_add_right _ measurable_const] at e
  simp only [lintegral_const,measure_univ,mul_one] at e
  have p : ∫⁻ x, (v x).toENNReal ∂μ ≠ ⊤ := by
    refine ((lintegral_mono_ae (h.mono fun x hx => EReal.toENNReal_le_toENNReal hx)).trans_lt ?_).ne
    simp
  unfold eint
  generalize ∫⁻ x, (v x).toENNReal ∂μ = P at *
  generalize ∫⁻ x, (-v x).toENNReal ∂μ = N at *
  generalize ∫⁻ x, ((M:EReal) - v x).toENNReal ∂μ = L at *
  lift P to NNReal using p
  by_cases hN : N = ⊤
  · have hL : L = ⊤ := by
      by_contra hL
      rw [hN,top_add] at e
      exact (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hL,ENNReal.coe_ne_top⟩,
        ENNReal.ofReal_ne_top⟩) e
    simp [hN,hL]
  have hL : L ≠ ⊤ := by
    intro hL
    rw [hL,top_add,top_add] at e
    exact (ENNReal.add_ne_top.mpr ⟨hN,ENNReal.ofReal_ne_top⟩) e.symm
  lift N to NNReal using hN
  lift L to NNReal using hL
  have r := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_ofReal',ENNReal.toReal_ofReal'] at r
  simp only [ENNReal.coe_toReal] at r
  have m : max M 0 - max (-M) 0 = M := by
    rcases le_total 0 M with t|t <;> simp [t]
  change (((P:ℝ):EReal) - ((N:ℝ):EReal)) = (M:EReal) - ((L:ℝ):EReal)
  rw [← EReal.coe_sub,← EReal.coe_sub]
  congr 1
  linarith

lemma le_eint_iff (hm : AEMeasurable v μ) (h : ∀ᵐ x ∂μ, v x ≤ M) (hc : c ≤ M) :
    (c : EReal) ≤ eint μ v ↔ ∫⁻ x, ((M:EReal) - v x).toENNReal ∂μ ≤ ENNReal.ofReal (M-c) := by
  rw [eint_eq hm h]
  generalize ∫⁻ x, ((M:EReal) - v x).toENNReal ∂μ = L
  by_cases hL : L = ⊤
  · simp [hL]
  lift L to NNReal using hL
  change (c:EReal) ≤ (M:EReal) - ((L:ℝ):EReal) ↔ _
  rw [← EReal.coe_sub,EReal.coe_le_coe_iff,← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hc)]
  constructor <;> intro <;> linarith

/-- If the integral is not `⊥`, the function is integrable and the integral is the ordinary one. -/
lemma of_ne_bot (hm : AEMeasurable v μ) (h : ∀ᵐ x ∂μ, v x ≤ M) (hb : eint μ v ≠ ⊥) :
    Integrable (fun x => (v x).toReal) μ ∧ (∀ᵐ x ∂μ, v x ≠ ⊥) ∧
    eint μ v = ((∫ x, (v x).toReal ∂μ : ℝ) : EReal) := by
  have mg : AEMeasurable (fun x => ((M:EReal) - v x).toENNReal) μ :=
    measurable_ereal_toENNReal.comp_aemeasurable (aemeasurable_const.sub hm)
  have fin : ∫⁻ x, ((M:EReal) - v x).toENNReal ∂μ ≠ ⊤ := by
    intro e
    rw [eint_eq hm h,e] at hb
    simp at hb
  have nb : ∀ᵐ x ∂μ, v x ≠ ⊥ := by
    filter_upwards [ae_lt_top' mg fin] with x hx e
    simp [e] at hx
  have hr : ∀ᵐ x ∂μ, v x = ((v x).toReal : EReal) := by
    filter_upwards [nb,h] with x a b
    exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) b) a).symm
  have i : Integrable (fun x => M - (v x).toReal) μ := by
    have j := integrable_toReal_of_lintegral_ne_top mg fin
    refine j.congr ?_
    filter_upwards [hr,h] with x a b
    rw [a] at b ⊢
    have b : (v x).toReal ≤ M := by exact_mod_cast b
    rw [← EReal.coe_sub,EReal.real_coe_toENNReal,ENNReal.toReal_ofReal (sub_nonneg.mpr b)]
    simp
  have k : Integrable (fun x => (v x).toReal) μ := by
    refine ((integrable_const M).sub i).congr (ae_of_all _ fun x => ?_)
    simp
  exact ⟨k,nb,(eint_congr hr).trans (eint_real k)⟩

omit [IsProbabilityMeasure μ] in
lemma eint_ofReal (hr : ∀ᵐ x ∂μ, v x ≠ ⊥ ∧ v x ≠ ⊤) (hi : Integrable (fun x => (v x).toReal) μ) :
    eint μ v = ((∫ x, (v x).toReal ∂μ : ℝ) : EReal) :=
  (eint_congr (hr.mono fun _ h => (EReal.coe_toReal h.2 h.1).symm)).trans (eint_real hi)

end Integral

variable {n : ℕ}

/-- The uniform probability measure on the ball. -/
def nb (x : E n) (r : ℝ) : Measure (E n) := (volume (ball x r))⁻¹ • volume.restrict (ball x r)
/-- The uniform probability measure on the unit sphere. -/
def ns (n : ℕ) : Measure (S n) := (σ n univ)⁻¹ • σ n

lemma nbProb (x : E n) {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (nb x r) := ⟨by
  simp only [nb,smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne⟩

instance nsProb [Nonempty (Fin n)] : IsProbabilityMeasure (ns n) := ⟨by
  simp only [ns,smul_apply,smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  rw [Measure.toSphere_apply_univ]
  have hn : (n:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fin.pos_iff_nonempty.mpr inferInstance : 0 < n).ne'
  simpa [hn] using (measure_ball_pos (volume : Measure (E n)) 0 one_pos).ne'⟩

/-- `M_v(x,r)`, the average over the ball. -/
def ballAvg (v : E n → EReal) (x : E n) (r : ℝ) : EReal := eint (nb x r) v
/-- `m_v(x,r)`, the average over the sphere. -/
def sphAvg (v : E n → EReal) (x : E n) (r : ℝ) : EReal :=
  eint (ns n) (fun θ => v (x + r • θ.val))

lemma ae_nb {x : E n} {r : ℝ} {p : E n → Prop} (h : ∀ᵐ y ∂volume.restrict (ball x r), p y) :
    ∀ᵐ y ∂nb x r, p y := Measure.ae_smul_measure h _

lemma ballAvg_real {f : E n → ℝ} {x : E n} {r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (ball x r)) :
    ballAvg (fun y => (f y : EReal)) x r = ((⨍ y in ball x r, f y : ℝ) : EReal) := by
  have i : Integrable f (nb x r) := hf.smul_measure
    (ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ hr).ne')
  unfold ballAvg
  rw [eint_real i,average]
  simp [nb]

lemma sphAvg_real {f : E n → ℝ} {x : E n} {r : ℝ}
    (hf : Integrable (fun θ : S n => f (x + r • θ.val)) (σ n)) (hn : σ n univ ≠ 0) :
    sphAvg (fun y => (f y : EReal)) x r = ((⨍ θ : S n, f (x + r • θ.val) ∂σ n : ℝ) : EReal) := by
  have i : Integrable (fun θ : S n => f (x + r • θ.val)) (ns n) := hf.smul_measure
    (ENNReal.inv_ne_top.mpr hn)
  unfold sphAvg
  rw [eint_real i,average,ns]

/-- The atom ana.potential.subharmonic. The function may be given on the whole space; all
conditions concern the open set `U`. It never takes the value `⊤` in `U`, it is upper
semicontinuous on `U`, and each point lies below the averages over all small balls. -/
def Sub (U : Set (E n)) (v : E n → EReal) : Prop :=
  (∀ x ∈ U, v x ≠ ⊤) ∧ UpperSemicontinuousOn v U ∧
  ∀ x ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ closedBall x ρ ⊆ U ∧ ∀ r, 0 < r → r < ρ → v x ≤ ballAvg v x r

/-- Superharmonic functions. -/
def Super (U : Set (E n)) (w : E n → EReal) : Prop := Sub U (fun x => - w x)

variable {U V : Set (E n)} {v : E n → EReal}

lemma Sub.mono (h : Sub U v) (op : IsOpen V) (s : V ⊆ U) : Sub V v := by
  refine ⟨fun x hx => h.1 x (s hx),h.2.1.mono s,fun x hx => ?_⟩
  obtain ⟨ρ,p,_,a⟩ := h.2.2 x (s hx)
  obtain ⟨δ,pd,b⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  exact ⟨min ρ δ,lt_min p pd,(closedBall_subset_closedBall (min_le_right _ _)).trans b,
    fun r hr hs => a r hr (hs.trans_le (min_le_left _ _))⟩

lemma ballAvg_congr {w : E n → EReal} {x : E n} {r : ℝ} (h : EqOn v w (ball x r)) :
    ballAvg v x r = ballAvg w x r :=
  eint_congr (ae_nb ((ae_restrict_mem measurableSet_ball).mono fun _ hy => h hy))

lemma Sub.congr {w : E n → EReal} (h : Sub U v) (e : EqOn v w U) : Sub U w := by
  refine ⟨fun x hx => e hx ▸ h.1 x hx,fun x hx => ?_,fun x hx => ?_⟩
  · intro y hy
    rw [← e hx] at hy
    filter_upwards [h.2.1 x hx y hy,self_mem_nhdsWithin] with z a b
    rwa [← e b]
  obtain ⟨ρ,p,s,a⟩ := h.2.2 x hx
  refine ⟨ρ,p,s,fun r hr hs => ?_⟩
  rw [← e hx,← ballAvg_congr (e.mono ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall hs.le)).trans s))]
  exact a r hr hs

/-- The definition is local. -/
lemma Sub.of_local (h : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ Sub W v) : Sub U v := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩ <;> obtain ⟨W,o,m,s,a⟩ := h x hx
  · exact a.1 x m
  · intro y hy
    have q := a.2.1 x m y hy
    rw [o.nhdsWithin_eq m] at q
    exact mem_nhdsWithin_of_mem_nhds q
  obtain ⟨ρ,p,b,c⟩ := a.2.2 x m
  exact ⟨ρ,p,b.trans s,c⟩

lemma uscMeas (op : MeasurableSet U) (h : UpperSemicontinuousOn v U) :
    AEMeasurable v (volume.restrict U) :=
  aemeasurable_restrict_of_measurable_subtype op
    (upperSemicontinuous_restrict_iff.mpr h).measurable

/-- On a compact set a semicontinuous function without the value `⊤` has a real upper bound. -/
lemma upperBound {K : Set (E n)} (hK : IsCompact K) (h : UpperSemicontinuousOn v K)
    (ht : ∀ x ∈ K, v x ≠ ⊤) : ∃ M : ℝ, ∀ x ∈ K, v x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl|ne
  · exact ⟨0,by simp⟩
  obtain ⟨p,hp,m⟩ := h.exists_isMaxOn ne hK
  exact ⟨(v p).toReal,fun x hx => (m hx).trans (EReal.le_coe_toReal (ht p hp))⟩

lemma volBall (x : E n) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r^n * volume.real (ball (0 : E n) 1) := by
  simpa using fixedScale (fun _ : E n => (1:ℝ)) x hr

lemma nbInt (f : E n → ℝ) (x : E n) (r : ℝ) :
    ∫ y, f y ∂nb x r = (volume.real (ball x r))⁻¹ * ∫ y in ball x r, f y := by
  simp [nb,integral_smul_measure,Measure.real]

lemma nbIntegrable {f : E n → ℝ} {x : E n} {r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (ball x r)) :
    Integrable f (nb x r) :=
  hf.smul_measure (ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ hr).ne')

/-- The mean value property of harmonic functions for the normalised measure. -/
lemma nbHarm [Nonempty (Fin n)] (op : IsOpen U) {h : E n → ℝ} (hh : Harm U h) {x : E n} {r : ℝ}
    (hr : 0 < r) (s : closedBall x r ⊆ U) : ∫ y, h y ∂nb x r = h x := by
  have b : volume.real (ball (0 : E n) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne).ne'
  rw [nbInt,(means op hh hr s).1,volBall x hr]
  field_simp

/-- For a real function that is integrable over small balls the definition uses ordinary means. -/
lemma subReal {f : E n → ℝ} (cf : ContinuousOn f U) :
    Sub U (fun x => (f x : EReal)) ↔ ∀ x ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ closedBall x ρ ⊆ U ∧
      ∀ r, 0 < r → r < ρ → f x ≤ ∫ y, f y ∂nb x r := by
  have usc : UpperSemicontinuousOn (fun x => (f x : EReal)) U :=
    (continuous_coe_real_ereal.comp_continuousOn cf).upperSemicontinuousOn
  have key {x : E n} {ρ r : ℝ} (s : closedBall x ρ ⊆ U) (hr : 0 < r) (hs : r < ρ) :
      (f x : EReal) ≤ ballAvg (fun x => (f x : EReal)) x r ↔ f x ≤ ∫ y, f y ∂nb x r := by
    have i : IntegrableOn f (ball x r) := ((cf.mono ((closedBall_subset_closedBall hs.le).trans
      s)).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    rw [ballAvg,eint_real (nbIntegrable hr i),EReal.coe_le_coe_iff]
  constructor
  · intro h x hx
    obtain ⟨ρ,p,s,a⟩ := h.2.2 x hx
    exact ⟨ρ,p,s,fun r hr hs => (key s hr hs).mp (a r hr hs)⟩
  · refine fun h => ⟨fun _ _ => EReal.coe_ne_top _,usc,fun x hx => ?_⟩
    obtain ⟨ρ,p,s,a⟩ := h x hx
    exact ⟨ρ,p,s,fun r hr hs => (key s hr hs).mpr (a r hr hs)⟩

end Arche.Lessons.Potential.Subharmonic
