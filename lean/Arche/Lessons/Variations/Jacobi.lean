import Mathlib
import Arche.Lessons.Variations.JacobiSystem
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Jacobi
open Arche.Lessons.Variations.JacobiSystem

variable {a b : ℝ} {P R u du w dw η : ℝ → ℝ}

/-- Continuous, and continuously differentiable on each closed piece of a finite partition. -/
def Piecewise (a b : ℝ) (η : ℝ → ℝ) : Prop :=
  ContinuousOn η (Icc a b) ∧ ∃ (n : ℕ) (τ : ℕ → ℝ), τ 0 = a ∧ τ n = b ∧
    ∀ i < n, τ i ≤ τ (i + 1) ∧ ContDiffOn ℝ 1 η (Icc (τ i) (τ (i + 1)))

/-- The second variation. -/
def Q (P R : ℝ → ℝ) (a b : ℝ) (η : ℝ → ℝ) :=
  ∫ t in a..b, (P t * deriv η t ^ 2 + R t * η t ^ 2)

/-! ### Piecewise differentiable functions -/

lemma piece {p q : ℝ} (h : p ≤ q) (d : ContDiffOn ℝ 1 η (Icc p q)) :
    (∀ t ∈ Ioo p q, HasDerivAt η (deriv η t) t) ∧
    IntervalIntegrable (deriv η) volume p q ∧
    IntervalIntegrable (fun t => deriv η t ^ 2) volume p q := by
  rcases h.eq_or_lt with rfl | lt
  · simp
  have c := d.continuousOn_derivWithin (uniqueDiffOn_Icc lt) le_rfl
  have e : EqOn (derivWithin η (Icc p q)) (deriv η) (uIoo p q) := by
    rw [uIoo_of_lt lt]
    exact fun t ht => derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  refine ⟨fun t ht => ?_, (c.intervalIntegrable_of_Icc h).congr_uIoo e,
    ((c.pow 2).intervalIntegrable_of_Icc h).congr_uIoo fun t ht => by
      change derivWithin η (Icc p q) t ^ 2 = _; rw [e ht]⟩
  exact ((d.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
    (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

lemma pieces (h : Piecewise a b η) :
    (∃ S : Set ℝ, S.Countable ∧ ∀ t ∈ Ioo a b \ S, HasDerivAt η (deriv η t) t) ∧
    IntervalIntegrable (deriv η) volume a b ∧
    IntervalIntegrable (fun t => deriv η t ^ 2) volume a b := by
  obtain ⟨_, n, τ, rfl, rfl, H⟩ := h
  have locate : ∀ m ≤ n, ∀ t, τ 0 ≤ t → t ≤ τ m →
      t ∈ range τ ∨ ∃ i < n, t ∈ Ioo (τ i) (τ (i + 1)) := by
    intro m
    induction m with
    | zero => exact fun _ t h k => Or.inl ⟨0, le_antisymm h k⟩
    | succ m ih =>
      intro hm t h k
      rcases le_or_gt t (τ m) with l | l
      · exact ih (by omega) t h l
      rcases k.eq_or_lt with e | r
      · exact Or.inl ⟨m + 1, e.symm⟩
      · exact Or.inr ⟨m, by omega, l, r⟩
  refine ⟨⟨range τ, countable_range τ, fun t ht => ?_⟩,
    IntervalIntegrable.trans_iterate fun i hi => (piece (H i hi).1 (H i hi).2).2.1,
    IntervalIntegrable.trans_iterate fun i hi => (piece (H i hi).1 (H i hi).2).2.2⟩
  obtain ⟨i, hi, hti⟩ := (locate n le_rfl t ht.1.1.le ht.1.2.le).resolve_left ht.2
  exact (piece (H i hi).1 (H i hi).2).1 t hti

/-! ### Step 1 -/

/-- For small ε the solution with w(a) = ε, w'(a) = 1 is positive. -/
lemma positive (ab : a < b) (cP : ContinuousOn P (Icc a b)) (cR : ContinuousOn R (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 < P t) (hu : Solves P R a b u du) (ua : u a = 0) (da : du a = 1)
    (free : ∀ t ∈ Ioc a b, u t ≠ 0) :
    ∃ w dw, Solves P R a b w dw ∧ ∀ t ∈ Icc a b, 0 < w t := by
  have ha := left_mem_Icc.mpr ab.le
  -- u' > 1/2 on [a,d]
  obtain ⟨d', ad', hd'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (by
    rw [← nhdsWithin_Icc_eq_nhdsGE ab]
    exact (hu.cdu cP pos a ha).eventually (lt_mem_nhds (by rw [da]; norm_num : 1 / 2 < du a)))
  let d := min d' b
  have ad : a < d := lt_min ad' ab
  have db : d ≤ b := min_le_right _ _
  have sub : Icc a d ⊆ Icc a b := Icc_subset_Icc le_rfl db
  have du_pos (t) (ht : t ∈ Icc a d) : 1 / 2 < du t := hd' ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have increasing {f df : ℝ → ℝ} (hf : Solves P R a b f df) (h : ∀ t ∈ Icc a d, 0 < df t) :
      MonotoneOn f (Icc a d) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := df) (convex_Icc a d) (hf.cu.mono sub)
      (fun t ht => (hf t (sub (interior_subset ht))).1.mono (interior_subset.trans sub))
      fun t ht => (h t (interior_subset ht)).le
  have ud : 0 < u d := lt_of_le_of_ne (by
    rw [← ua]
    exact increasing hu (fun t ht => by linarith [du_pos t ht]) (left_mem_Icc.mpr ad.le)
      (right_mem_Icc.mpr ad.le) ad.le) (free d ⟨ad, db⟩).symm
  -- u > 0 on the rest
  have u_pos (t) (ht : t ∈ Icc d b) : 0 < u t := by
    by_contra! neg
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' ht.1
      (hu.cu.mono (Icc_subset_Icc ad.le ht.2)) (show (0 : ℝ) ∈ Icc (u t) (u d) from ⟨neg, ud.le⟩)
    exact free s ⟨ad.trans_le hs.1, hs.2.trans ht.2⟩ e
  obtain ⟨m, hm, m_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr db)
    (hu.cu.mono (Icc_subset_Icc ad.le le_rfl))
  obtain ⟨c, hc, c_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) cP
  obtain ⟨L, near⟩ := close cP cR pos
  let K := Real.exp (|L| * (b - a))
  have K0 : 0 < K := Real.exp_pos _
  let r := min (u m) (P c / 2)
  have r0 : 0 < r := lt_min (u_pos m hm) (half_pos (pos c hc))
  let ε := r / (2 * K)
  have ε0 : 0 < ε := by positivity
  obtain ⟨w, dw, hw, wa, dwa⟩ := exists_solution ab.le cP cR pos ε 1
  have dist (t) (ht : t ∈ Icc a b) : |w t - u t| < r ∧ |P t * dw t - P t * du t| < r := by
    have h := near u du w dw hu hw t ht
    have start : ‖(ε, (0 : ℝ))‖ = ε := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg ε), Real.norm_eq_abs, abs_of_pos ε0]
    rw [wa, ua, dwa, da, sub_zero, sub_self, start, Prod.norm_mk, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    have e : Real.exp (L * (t - a)) ≤ K := Real.exp_le_exp.mpr (by
      have : 0 ≤ t - a := sub_nonneg.mpr ht.1
      calc L * (t - a) ≤ |L| * (t - a) := mul_le_mul_of_nonneg_right (le_abs_self L) this
        _ ≤ |L| * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (abs_nonneg L))
    have lt : ε * Real.exp (L * (t - a)) < r := by
      refine (mul_le_mul_of_nonneg_left e ε0.le).trans_lt ?_
      have : ε * K = r / 2 := by unfold ε; field_simp
      linarith
    exact ⟨(le_max_left _ _).trans_lt (h.trans_lt lt), (le_max_right _ _).trans_lt (h.trans_lt lt)⟩
  refine ⟨w, dw, hw, fun t ht => ?_⟩
  rcases le_total t d with l | l
  · have dw_pos (s) (hs : s ∈ Icc a d) : 0 < dw s := by
      have p := pos s (sub hs)
      have h := (abs_lt.mp (dist s (sub hs)).2).1
      have h1 : r ≤ P s / 2 := (min_le_right _ _).trans (by
        have : P c ≤ P s := c_min (sub hs)
        linarith)
      have h2 := mul_lt_mul_of_pos_left (du_pos s hs) p
      exact pos_of_mul_pos_right (show 0 < P s * dw s by linarith) p.le
    have := increasing hw dw_pos (left_mem_Icc.mpr ad.le) ⟨ht.1, l⟩ ht.1
    linarith
  · have h := (abs_lt.mp (dist t ht).1).1
    have h1 : u m ≤ u t := m_min ⟨l, ht.2⟩
    have h2 : r ≤ u m := min_le_left _ _
    linarith

/-- The completed square, and what follows if there is a positive solution. -/
lemma square (ab : a < b) (cP : ContinuousOn P (Icc a b)) (cR : ContinuousOn R (Icc a b))
    (pos : ∀ t ∈ Icc a b, 0 < P t) (hw : Solves P R a b w dw) (w0 : ∀ t ∈ Icc a b, 0 < w t)
    (hη : Piecewise a b η) (ηa : η a = 0) (ηb : η b = 0) :
    Q P R a b η = (∫ t in a..b, P t * (deriv η t - dw t / w t * η t) ^ 2) ∧
    0 ≤ Q P R a b η ∧ (Q P R a b η = 0 → ∀ t ∈ Icc a b, η t = 0) := by
  obtain ⟨⟨S, cS, dη⟩, i1, i2⟩ := pieces hη
  have cη := hη.1
  have cw := hw.cu
  have cdw := hw.cdu cP pos
  have cq : ContinuousOn (fun t => dw t / w t) (Icc a b) := cdw.div cw fun t ht => (w0 t ht).ne'
  have uI : uIcc a b = Icc a b := uIcc_of_le ab.le
  let e := fun t => deriv η t - dw t / w t * η t
  let G := fun t => P t * dw t / w t * η t ^ 2
  let g := fun t => P t * deriv η t ^ 2 + R t * η t ^ 2 - P t * e t ^ 2
  have iQ : IntervalIntegrable (fun t => P t * deriv η t ^ 2 + R t * η t ^ 2) volume a b :=
    (i2.continuousOn_mul (by rwa [uI])).add
      ((cR.mul (cη.pow 2)).intervalIntegrable_of_Icc ab.le)
  have ie : IntervalIntegrable (fun t => P t * e t ^ 2) volume a b := by
    have h : IntervalIntegrable (fun t => P t * deriv η t ^ 2 +
        ((-2 * P t * (dw t / w t) * η t) * deriv η t + P t * (dw t / w t * η t) ^ 2)) volume a b :=
      (i2.continuousOn_mul (by rwa [uI])).add ((i1.continuousOn_mul (by
        rw [uI]; exact ((continuousOn_const.mul cP).mul cq).mul cη)).add
        ((cP.mul ((cq.mul cη).pow 2)).intervalIntegrable_of_Icc ab.le))
    exact h.congr fun t _ => by simp only [e]; ring
  have deriv_G (t) (ht : t ∈ Ioo a b \ S) : HasDerivAt G (g t) t := by
    have hI := Ioo_subset_Icc_self ht.1
    have n : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1.1 ht.1.2
    have wt := (w0 t hI).ne'
    refine ((((hw t hI).2.hasDerivAt n).div ((hw t hI).1.hasDerivAt n) wt).mul
      ((dη t ht).pow 2)).congr_deriv ?_
    simp only [g, e, Pi.pow_apply, Pi.div_apply]
    field_simp
    push_cast
    ring
  have boundary : ∫ t in a..b, g t = 0 := by
    rw [MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le G g ab.le cS
      (((cP.mul cdw).div cw fun t ht => (w0 t ht).ne').mul (cη.pow 2)) deriv_G (iQ.sub ie)]
    simp [G, ηa, ηb]
  have eq : Q P R a b η = ∫ t in a..b, P t * e t ^ 2 := by
    have := intervalIntegral.integral_sub iQ ie
    change ∫ t in a..b, g t = _ at this
    rw [boundary] at this
    exact (sub_eq_zero.mp this.symm)
  have nn (t) (ht : t ∈ Icc a b) : 0 ≤ P t * e t ^ 2 := mul_nonneg (pos t ht).le (sq_nonneg _)
  refine ⟨eq, by rw [eq]; exact intervalIntegral.integral_nonneg ab.le nn, fun zero t ht => ?_⟩
  rw [eq, intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ab.le
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => nn t (Ioc_subset_Icc_self ht)))
    ie] at zero
  -- η' = (w'/w) η almost everywhere, so η/w is constant
  have zero' : ∀ᵐ s, s ∈ Ioc a b → e s / w s = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp zero] with s hs hI
    have := hs hI
    have p := (pos s (Ioc_subset_Icc_self hI)).ne'
    simp only [Pi.zero_apply, mul_eq_zero, p, false_or, pow_eq_zero_iff two_ne_zero] at this
    rw [this, zero_div]
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have z : (fun s => e s / w s) =ᵐ[volume.restrict (uIoc a t)] fun _ => 0 := by
    rw [uIoc_of_le ht.1]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (zero'.mono fun s hs hI =>
      hs ⟨hI.1, hI.2.trans ht.2⟩)
  have ftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun s => η s / w s)
    (fun s => e s / w s) ht.1 cS ((cη.div cw fun t ht => (w0 t ht).ne').mono sub) (by
      intro s hs
      have hI : s ∈ Ioo a b := ⟨hs.1.1, hs.1.2.trans_le ht.2⟩
      have ws := (w0 s (Ioo_subset_Icc_self hI)).ne'
      refine ((dη s ⟨hI, hs.2⟩).div ((hw s (Ioo_subset_Icc_self hI)).1.hasDerivAt
        (Icc_mem_nhds hI.1 hI.2)) ws).congr_deriv ?_
      simp only [e]
      field_simp)
    ((intervalIntegrable_congr_ae z).mpr intervalIntegrable_const)
  rw [intervalIntegral.integral_congr_ae_restrict z, intervalIntegral.integral_const, smul_zero,
    ηa, zero_div, sub_zero] at ftc
  exact (div_eq_zero_iff.mp ftc.symm).resolve_right (w0 t ht).ne'

/-! ### Step 2 -/

/-- The solution cut off at a conjugate point. -/
lemma cutOff (cP : ContinuousOn P (Icc a b)) (pos : ∀ t ∈ Icc a b, 0 < P t)
    (cR : ContinuousOn R (Icc a b)) (hu : Solves P R a b u du) (ua : u a = 0) (da : du a = 1)
    {c : ℝ} (hc : c ∈ Ioc a b) (uc : u c = 0) :
    ∃ η, Piecewise a b η ∧ η a = 0 ∧ η b = 0 ∧ (∃ t ∈ Icc a b, η t ≠ 0) ∧ Q P R a b η = 0 := by
  let η := fun t => if t ≤ c then u t else 0
  have sub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
  have e1 : EqOn η u (Icc a c) := fun t ht => ite_eq_left ht.2
  have e2 : EqOn η (fun _ => 0) (Icc c b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | l
    · exact (ite_eq_left le_rfl).trans uc
    · exact ite_eq_right l.not_ge
  have cdu := hu.cdu cP pos
  have smooth : ContDiffOn ℝ 1 u (Icc a c) := by
    have h : ContDiffOn ℝ (0 + 1) u (Icc a c) := by
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hc.1)]
      refine ⟨fun t ht => ((hu t (sub ht)).1.mono sub).differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_zero.mpr ((cdu.mono sub).congr fun t ht =>
        ((hu t (sub ht)).1.mono sub).derivWithin (uniqueDiffOn_Icc hc.1 t ht))
    simpa using h
  have ηb : η b = 0 := e2 (right_mem_Icc.mpr hc.2)
  have ηa : η a = 0 := (e1 (left_mem_Icc.mpr hc.1.le)).trans ua
  refine ⟨η, ⟨?_, 2, fun i => if i = 0 then a else if i = 1 then c else b, by simp, by simp, ?_⟩,
    ηa, ηb, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hc.1.le hc.2]
    exact ((hu.cu.mono sub).congr e1).union_of_isClosed (continuousOn_const.congr e2)
      isClosed_Icc isClosed_Icc
  · intro i hi
    interval_cases i
    · simpa using ⟨hc.1.le, smooth.congr e1⟩
    · simpa using ⟨hc.2, (contDiffOn_const (c := (0 : ℝ))).congr e2⟩
  · -- u'(a) = 1, so η is not zero
    by_contra! all
    have h : HasDerivWithinAt u 0 (Icc a c) a :=
      (hasDerivWithinAt_const a (Icc a c) (0 : ℝ)).congr
        (fun t ht => (e1 ht).symm.trans (all t (sub ht))) ua
    have ha := left_mem_Icc.mpr hc.1.le
    have := (uniqueDiffOn_Icc hc.1 a ha).eq_deriv _ ((hu a (sub ha)).1.mono sub) h
    linarith
  · let g := fun t => P t * du t ^ 2 + R t * u t ^ 2
    have cg : ContinuousOn g (Icc a c) :=
      ((cP.mul (cdu.pow 2)).add (cR.mul (hu.cu.pow 2))).mono sub
    have c1 : EqOn g (fun t => P t * deriv η t ^ 2 + R t * η t ^ 2) (uIoo a c) := by
      rw [uIoo_of_lt hc.1]
      intro t ht
      have hI := sub (Ioo_subset_Icc_self ht)
      have d : HasDerivAt η (du t) t :=
        ((hu t hI).1.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hc.2))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) e1)
      simp only [g, d.deriv, e1 (Ioo_subset_Icc_self ht)]
    have c2 : EqOn (fun _ => (0 : ℝ)) (fun t => P t * deriv η t ^ 2 + R t * η t ^ 2)
        (uIoo c b) := by
      rw [uIoo_of_le hc.2]
      intro t ht
      have d : HasDerivAt η 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) e2)
      simp [d.deriv, e2 (Ioo_subset_Icc_self ht)]
    have ig := cg.intervalIntegrable_of_Icc (μ := volume) hc.1.le
    have ftc := integral_eq_sub_of_hasDerivAt_of_le (f := fun t => P t * du t * u t) (f' := g)
      hc.1.le (((cP.mul cdu).mul hu.cu).mono sub) (by
        intro t ht
        have hI := sub (Ioo_subset_Icc_self ht)
        have n : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le hc.2)
        refine (((hu t hI).2.hasDerivAt n).mul ((hu t hI).1.hasDerivAt n)).congr_deriv ?_
        simp only [g]
        ring) ig
    unfold Q
    rw [← intervalIntegral.integral_add_adjacent_intervals (ig.congr_uIoo c1)
      (intervalIntegrable_const.congr_uIoo c2), ← intervalIntegral.integral_congr_uIoo c1,
      ← intervalIntegral.integral_congr_uIoo c2, ftc, uc, ua]
    simp

/-- ana.variations.jacobi.proof. The solution u exists and is unique, and Q is positive on all
η ≠ 0 with zero ends if and only if u has no zero in (a,b]. -/
theorem jacobi (ab : a < b) (hP : ContDiffOn ℝ 1 P (Icc a b)) (pos : ∀ t ∈ Icc a b, 0 < P t)
    (cR : ContinuousOn R (Icc a b)) :
    (∃ u du, Solves P R a b u du ∧ u a = 0 ∧ du a = 1) ∧
    (∀ u du w dw, Solves P R a b u du → u a = 0 → du a = 1 →
      Solves P R a b w dw → w a = 0 → dw a = 1 → EqOn w u (Icc a b)) ∧
    ∀ u du, Solves P R a b u du → u a = 0 → du a = 1 →
      ((∀ η, Piecewise a b η → η a = 0 → η b = 0 → (∃ t ∈ Icc a b, η t ≠ 0) →
        0 < Q P R a b η) ↔ ¬ ∃ c ∈ Ioc a b, u c = 0) := by
  have cP := hP.continuousOn
  refine ⟨exists_solution ab.le cP cR pos 0 1, ?_, ?_⟩
  · intro u du w dw hu ua da hw wa dwa t ht
    obtain ⟨L, near⟩ := close cP cR pos
    have h := near u du w dw hu hw t ht
    rw [wa, ua, da, dwa, sub_self, sub_self, Prod.mk_zero_zero, norm_zero, zero_mul] at h
    exact sub_eq_zero.mp (congrArg Prod.fst (norm_le_zero_iff.mp h))
  · intro u du hu ua da
    constructor
    · rintro H ⟨c, hc, uc⟩
      obtain ⟨η, h1, h2, h3, h4, h5⟩ := cutOff cP pos cR hu ua da hc uc
      exact (H η h1 h2 h3 h4).ne' h5
    · intro free η h1 h2 h3 ⟨t, ht, ne⟩
      push Not at free
      obtain ⟨w, dw, hw, w0⟩ := positive ab cP cR pos hu ua da free
      obtain ⟨_, nn, zero⟩ := square ab cP cR pos hw w0 h1 h2 h3
      exact nn.lt_of_ne fun e => ne (zero e.symm t ht)

end Arche.Lessons.Variations.Jacobi
