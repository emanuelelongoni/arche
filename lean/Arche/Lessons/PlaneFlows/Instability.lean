import Arche.Lessons.PlaneFlows.Linear
import Arche.Lessons.PlaneFlows.Lyapunov
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

namespace Arche.Lessons.PlaneFlows.Instability
open Set Filter Topology Metric
open Arche.Lessons.PlaneFlows.Linear
noncomputable section

/-! Step 1. The coordinates. -/

lemma ne_zero_of_det {e f : Plane} (e0 : e ≠ 0) (h : e 0 * f 1 - f 0 * e 1 = 0) :
    ∃ k : ℝ, f = k • e := by
  by_cases h0 : e 0 = 0
  · have h1 : e 1 ≠ 0 := fun h1 => e0 (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨f 1 / e 1, ?_⟩
    have : f 0 = 0 := by
      rw [h0] at h; simpa [h1] using h
    ext i; fin_cases i <;> simp [h0, this, h1]
  · refine ⟨f 0 / e 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp; field_simp; linarith

/-- The matrix of `A` in the basis `e, f`. -/
lemma ofBasis {A : Mat} {e f : Plane} (d : e 0 * f 1 - f 0 * e 1 ≠ 0) {a b c d' : ℝ}
    (he : act A e = a • e + c • f) (hf : act A f = b • e + d' • f) :
    ∃ S : Mat, IsUnit S.det ∧ S⁻¹ * A * S = !![a, b; c, d'] := by
  let S : Mat := !![e 0, f 0; e 1, f 1]
  have uS : IsUnit S.det := isUnit_iff_ne_zero.2 (by simpa [S, Matrix.det_fin_two] using d)
  refine ⟨S, uS, ?_⟩
  have : A * S = S * !![a, b; c, d'] := by
    have e0 := congrFun (congrArg WithLp.ofLp he) 0
    have e1 := congrFun (congrArg WithLp.ofLp he) 1
    have f0 := congrFun (congrArg WithLp.ofLp hf) 0
    have f1 := congrFun (congrArg WithLp.ofLp hf) 1
    simp [act_apply] at e0 e1 f0 f1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uS, Matrix.one_mul]

/-- The two shapes that the matrix can take. -/
def Shape (B : Mat) : Prop :=
  (∃ c > 0, ∀ z : Plane, c * ‖z‖ ^ 2 ≤ inner ℝ z (act B z)) ∨
  ∃ l m : ℝ, 0 < l ∧ m ≤ 0 ∧ B = !![l, 0; 0, m]

lemma norm_sq (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma inner_eq (z w : Plane) : inner ℝ z w = z 0 * w 0 + z 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma step1 (A : Mat) {z : ℂ} (hz : z ^ 2 - A.trace * z + A.det = 0) (pos : 0 < z.re) :
    ∃ S : Mat, IsUnit S.det ∧ Shape (S⁻¹ * A * S) := by
  have re := congrArg Complex.re hz
  have im := congrArg Complex.im hz
  simp [sq] at re im
  by_cases h : z.im = 0
  · -- a positive real eigenvalue
    rw [h] at re
    obtain ⟨r, hr⟩ : ∃ r, r = z.re := ⟨_, rfl⟩
    rw [← hr] at re pos
    have other : (A.trace - r) ^ 2 - A.trace * (A.trace - r) + A.det = 0 := by nlinarith
    -- for different eigenvalues
    have two (l m : ℝ) (lm : m < l) (l0 : 0 < l) (hl : l ^ 2 - A.trace * l + A.det = 0)
        (hm : m ^ 2 - A.trace * m + A.det = 0) : ∃ S : Mat, IsUnit S.det ∧ Shape (S⁻¹ * A * S) := by
      obtain ⟨e, e0, he⟩ := eigenvector A hl
      obtain ⟨f, f0, hf⟩ := eigenvector A hm
      have d : e 0 * f 1 - f 0 * e 1 ≠ 0 := fun d => by
        obtain ⟨k, rfl⟩ := ne_zero_of_det e0 d
        rw [map_smul, he, smul_comm] at hf
        have : (l - m) • k • e = 0 := by rw [sub_smul, hf, sub_self]
        exact f0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 lm.ne'))
      obtain ⟨S, uS, hS⟩ := ofBasis (A := A) d (a := l) (c := 0) (b := 0) (d' := m)
        (by simpa using he) (by simpa using hf)
      refine ⟨S, uS, ?_⟩
      rw [hS]
      rcases le_or_gt m 0 with m0 | m0
      · exact Or.inr ⟨l, m, l0, m0, rfl⟩
      · refine Or.inl ⟨m, m0, fun z => ?_⟩
        rw [norm_sq, inner_eq]
        simp [act_apply]
        nlinarith [mul_nonneg (sub_pos.2 lm).le (sq_nonneg (z 0))]
    rcases lt_trichotomy r (A.trace - r) with c | c | c
    · exact two _ _ c (pos.trans c) other (by linarith)
    · -- one eigenvalue
      let B : Plane → Plane := fun v => act A v - r • v
      have T : A.trace = 2 * r := by linarith
      have D : A.det = r ^ 2 := by rw [T] at re; linarith
      have BB (v) : act A (B v) = r • B v := by
        rw [Matrix.trace_fin_two] at T
        rw [Matrix.det_fin_two] at D
        have T1 : A 1 1 = 2 * r - A 0 0 := by linarith
        rw [T1] at D
        ext i
        fin_cases i
        · simp [B, act_apply, T1]; linear_combination -(v 0) * D
        · simp [B, act_apply, T1]; linear_combination -(v 1) * D
      by_cases h0 : ∀ w, B w = 0
      · refine ⟨1, by simp, Or.inl ⟨r, pos, fun z => ?_⟩⟩
        have : act A z = r • z := sub_eq_zero.1 (h0 z)
        rw [inv_one, one_mul, mul_one, this, inner_smul_right, real_inner_self_eq_norm_sq]
      · push Not at h0
        obtain ⟨w, hw⟩ := h0
        have e0 : r⁻¹ • B w ≠ 0 := smul_ne_zero (inv_ne_zero pos.ne') hw
        have he : act A (r⁻¹ • B w) = r • r⁻¹ • B w := by rw [map_smul, BB, smul_comm]
        have hw' : act A w = r • r⁻¹ • B w + r • w := by
          rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul]; simp [B]
        have d : (r⁻¹ • B w) 0 * w 1 - w 0 * (r⁻¹ • B w) 1 ≠ 0 := fun d => by
          obtain ⟨k, hk⟩ := ne_zero_of_det e0 d
          apply hw
          change act A w - r • w = 0
          rw [hk, map_smul, he, smul_comm, sub_self]
        obtain ⟨S, uS, hS⟩ := ofBasis (A := A) d (a := r) (c := 0) (b := r) (d' := r)
          (by simpa using he) hw'
        refine ⟨S, uS, Or.inl ⟨r / 2, by positivity, fun z => ?_⟩⟩
        rw [hS, norm_sq, inner_eq]
        simp [act_apply]
        nlinarith [mul_nonneg pos.le (sq_nonneg (z 0 + z 1))]
    · exact two _ _ c pos (by linarith) other
  · -- the eigenvalues are not real
    have T : A.trace = 2 * z.re := by
      have : z.im * (2 * z.re - A.trace) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left h]
    have lt : A.trace ^ 2 < 4 * A.det := by
      rw [T] at re ⊢
      have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith
    obtain ⟨S, uS, hS, -⟩ := Linear.step3 A lt
    refine ⟨S, uS, Or.inl ⟨A.trace / 2, by linarith, fun z => ?_⟩⟩
    rw [hS, norm_sq, inner_eq]
    simp [act_apply]
    apply le_of_eq; ring

/-- A quantity that starts positive and satisfies `q' ≥ κ q` as long as it is positive grows
exponentially. -/
lemma grow {q q' : ℝ → ℝ} {T κ : ℝ}
    (d : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (q' t) (Icc 0 T) t)
    (h : ∀ t ∈ Icc 0 T, 0 < q t → κ * q t ≤ q' t) (h0 : 0 < q 0) :
    ∀ t ∈ Icc 0 T, Real.exp (κ * t) * q 0 ≤ q t := by
  have cq : ContinuousOn q (Icc 0 T) := fun t ht => (d t ht).continuousWithinAt
  -- the growth on a part where `q` is positive
  have key (s) (hs : s ∈ Icc 0 T) (p : ∀ t ∈ Ico 0 s, 0 < q t) :
      Real.exp (κ * s) * q 0 ≤ q s := by
    have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
    have dd (t) (ht : t ∈ Ioo 0 s) : HasDerivAt (fun t => Real.exp (-(κ * t)) * q t)
        (Real.exp (-(κ * t)) * -(κ * 1) * q t + Real.exp (-(κ * t)) * q' t) t :=
      (((hasDerivAt_id t).const_mul κ).neg.exp).mul ((d t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2)))
    have mono : MonotoneOn (fun t => Real.exp (-(κ * t)) * q t) (Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        ((Continuous.continuousOn (by fun_prop)).mul (cq.mono sub))
        (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Icc] at ht
      · exact (dd t ht).differentiableAt.differentiableWithinAt
      · rw [(dd t ht).deriv]
        have := h t (sub (Ioo_subset_Icc_self ht)) (p t ⟨ht.1.le, ht.2⟩)
        have := mul_le_mul_of_nonneg_left this (Real.exp_pos (-(κ * t))).le
        nlinarith
    have m := mono (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at m
    calc _ ≤ Real.exp (κ * s) * (Real.exp (-(κ * s)) * q s) := by gcongr
      _ = q s := by rw [← mul_assoc, ← Real.exp_add]; simp
  have posq : ∀ t ∈ Icc 0 T, 0 < q t := by
    by_contra! c
    obtain ⟨t, ht, hqt⟩ := c
    have cS : IsCompact (Icc 0 T ∩ q ⁻¹' Iic 0) :=
      isCompact_Icc.of_isClosed_subset (cq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        inter_subset_left
    obtain ⟨s, ⟨hs, qs⟩, least⟩ := cS.exists_isLeast ⟨t, ht, hqt⟩
    have := key s hs fun u hu => by
      by_contra! c
      exact hu.2.not_ge (least ⟨⟨hu.1, hu.2.le.trans hs.2⟩, c⟩)
    have e := mul_pos (Real.exp_pos (κ * s)) h0
    exact absurd qs (not_le.2 (e.trans_le this))
  exact fun t ht => key t ht fun s hs => posq s ⟨hs.1, hs.2.le.trans ht.2⟩

/-- The remainder `g(z) = C (f(y) - A y)` in the new coordinates `z = C y` is small. -/
lemma remainder {f : Plane → Plane} {U : Set Plane} (hU : IsOpen U) (h0 : (0:Plane) ∈ U)
    (f0 : f 0 = 0) {A S : Mat} (hA : HasFDerivAt f (act A) 0) (uS : IsUnit S.det) {η : ℝ}
    (hη : 0 < η) :
    ∃ ρ > 0, (∀ y, ‖act S⁻¹ y‖ ≤ ρ → y ∈ U) ∧
      ∀ y, ‖act S⁻¹ y‖ ≤ ρ → ‖act S⁻¹ (f y - act A y)‖ ≤ η * ‖act S⁻¹ y‖ := by
  have back (y) : ‖y‖ ≤ ‖act S‖ * ‖act S⁻¹ y‖ := by
    have := (act S).le_opNorm (act S⁻¹ y)
    rwa [act_mul, Matrix.mul_nonsing_inv _ uS, act_one] at this
  let k := η / (‖act S⁻¹‖ * ‖act S‖ + 1)
  have k0 : 0 < k := by positivity
  have o := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hA).def k0
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 (o.and (hU.mem_nhds h0))
  have near (y : Plane) (hy : ‖act S⁻¹ y‖ ≤ δ / (‖act S‖ + 1)) : ‖y‖ < δ := by
    rw [le_div_iff₀ (by positivity)] at hy
    by_contra! c
    have := back y
    have n := norm_nonneg (act S⁻¹ y)
    have : ‖act S⁻¹ y‖ ≤ 0 := by linarith
    have : ‖act S⁻¹ y‖ = 0 := le_antisymm this n
    have := back y
    simp_all
    linarith
  refine ⟨δ / (‖act S‖ + 1), by positivity, fun y hy => (hδ (by simpa using near y hy)).2,
    fun y hy => ?_⟩
  have a := (hδ (y := y) (by simpa using near y hy)).1
  rw [zero_add, f0, sub_zero] at a
  calc _ ≤ ‖act S⁻¹‖ * (k * (‖act S‖ * ‖act S⁻¹ y‖)) :=
        ((act S⁻¹).le_opNorm _).trans (by gcongr; exact a.trans (by gcongr; exact back y))
    _ = (‖act S⁻¹‖ * ‖act S‖) * k * ‖act S⁻¹ y‖ := by ring
    _ ≤ η * ‖act S⁻¹ y‖ := by
        gcongr
        simp only [k]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- If the quadratic form `u² + σ v²` grows at an exponential rate as long as the solution stays
in the disc `|z| ≤ ρ`, then a solution on which it starts positive reaches the circle
`|z| = ρ`. -/
lemma escape {f : Plane → Plane} {U : Set Plane} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {S : Mat} (uS : IsUnit S.det) {ρ σ κ : ℝ} (κ0 : 0 < κ) (hσ : σ ≤ 1)
    (hρ : ∀ y, ‖act S⁻¹ y‖ ≤ ρ → y ∈ U)
    (h : ∀ y, ‖act S⁻¹ y‖ ≤ ρ → 0 < (act S⁻¹ y) 0 ^ 2 + σ * (act S⁻¹ y) 1 ^ 2 →
      κ * ((act S⁻¹ y) 0 ^ 2 + σ * (act S⁻¹ y) 1 ^ 2) ≤
        2 * ((act S⁻¹ y) 0 * (act S⁻¹ (f y)) 0 + σ * ((act S⁻¹ y) 1 * (act S⁻¹ (f y)) 1)))
    {y : Plane} (hy : ‖act S⁻¹ y‖ < ρ)
    (hq : 0 < (act S⁻¹ y) 0 ^ 2 + σ * (act S⁻¹ y) 1 ^ 2) :
    ∃ (x : ℝ → Plane) (T : ℝ), 0 < T ∧ IsSol f U x (Icc 0 T) ∧ x 0 = y ∧ ‖act S⁻¹ (x T)‖ = ρ := by
  have SS (v) : act S (act S⁻¹ v) = v := by rw [act_mul, Matrix.mul_nonsing_inv _ uS, act_one]
  have SS' (v) : act S⁻¹ (act S v) = v := by rw [act_mul, Matrix.nonsing_inv_mul _ uS, act_one]
  let K := act S '' closedBall 0 ρ
  have memK (v) : v ∈ K ↔ ‖act S⁻¹ v‖ ≤ ρ := by
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [SS']; simpa using hw
    · exact fun hv => ⟨act S⁻¹ v, by simpa using hv, SS v⟩
  have hK : IsCompact K := (isCompact_closedBall _ _).image (act S).continuous
  obtain ⟨M⟩ := exists_model hU hf hK fun v hv => hρ v ((memK v).1 hv)
  let x := fun t => M.φ t y
  let N := fun t => ‖act S⁻¹ (x t)‖
  have cN : Continuous N := ((act S⁻¹).continuous.comp (M.cont_time y)).norm
  have x0 : x 0 = y := M.zero y
  let Q := fun v : Plane => (act S⁻¹ v) 0 ^ 2 + σ * (act S⁻¹ v) 1 ^ 2
  -- as long as the solution stays in the disc the form is large
  have large (T : ℝ) (hT : 0 ≤ T) (hN : ∀ t ∈ Icc 0 T, N t ≤ ρ) :
      IsSol f U x (Icc 0 T) ∧ Real.exp (κ * T) * Q y ≤ ρ ^ 2 := by
    have sol : IsSol f U x (Icc 0 T) := M.isSol fun t ht => M.sub ((memK _).2 (hN t ht))
    refine ⟨sol, ?_⟩
    have d (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun t => Q (x t))
        (2 * ((act S⁻¹ (x t)) 0 * (act S⁻¹ (f (x t))) 0 +
          σ * ((act S⁻¹ (x t)) 1 * (act S⁻¹ (f (x t))) 1))) (Icc 0 T) t := by
      have dz := (act S⁻¹).hasFDerivAt.comp_hasDerivWithinAt t (sol t ht).2
      have dc (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t dz
      refine (((dc 0).pow 2).add (((dc 1).pow 2).const_mul σ)).congr_deriv ?_
      simp; ring
    have g := grow d (fun t ht hp => h _ (hN t ht) hp) (by rw [x0]; exact hq) T ⟨hT, le_rfl⟩
    rw [x0] at g
    refine g.trans ?_
    have a := hN T ⟨hT, le_rfl⟩
    have b := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [norm_sq] at b
    simp only [Q]
    nlinarith [sq_nonneg ((act S⁻¹ (x T)) 1)]
  have ex : ∃ t, 0 ≤ t ∧ ρ ≤ N t := by
    by_contra! c
    have q0 : 0 < Q y := hq
    have : Tendsto (fun t => Real.exp (κ * t) * Q y) atTop atTop :=
      (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos κ0).2 tendsto_id)).atTop_mul_const q0
    obtain ⟨t, ht, ht0⟩ := ((this.eventually_gt_atTop (ρ ^ 2)).and (eventually_ge_atTop 0)).exists
    exact ht.not_ge (large t ht0 fun s hs => (c s hs.1).le).2
  let B := {t | 0 ≤ t ∧ ρ ≤ N t}
  have cB : IsClosed B := isClosed_Ici.inter (isClosed_le continuous_const cN)
  have bB : BddBelow B := ⟨0, fun t ht => ht.1⟩
  have hT : sInf B ∈ B := cB.csInf_mem ex bB
  have before (t) (h0 : 0 ≤ t) (hl : t < sInf B) : N t < ρ := by
    by_contra! c; exact (csInf_le bB ⟨h0, c⟩).not_gt hl
  have T0 : 0 < sInf B := by
    refine hT.1.lt_of_ne fun e => ?_
    have := hT.2
    rw [← e] at this
    simp only [N, x0] at this
    exact this.not_gt hy
  have eq : N (sInf B) = ρ := by
    refine le_antisymm ?_ hT.2
    refine le_of_tendsto (cN.continuousAt.tendsto.mono_left 
      (nhdsWithin_le_nhds (s := Iio (sInf B)))) ?_
    filter_upwards [Ioo_mem_nhdsLT T0] with t ht using (before t ht.1.le ht.2).le
  refine ⟨x, sInf B, T0, (large _ T0.le fun t ht => ?_).1, x0, eq⟩
  rcases ht.2.lt_or_eq with l | l
  · exact (before t ht.1 l).le
  · rw [l, eq]

lemma abs_form_le (z g : Plane) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    |z 0 * g 0 + σ * (z 1 * g 1)| ≤ ‖z‖ * ‖g‖ := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ ‖z‖ * ‖g‖), ← sq_le_sq, mul_pow, norm_sq, norm_sq]
  have : (z 0 ^ 2 + z 1 ^ 2) * (g 0 ^ 2 + g 1 ^ 2) - (z 0 * g 0 + σ * (z 1 * g 1)) ^ 2 =
      (z 0 * g 1 - σ * (z 1 * g 0)) ^ 2 := by
    linear_combination -(z 1 ^ 2 * g 0 ^ 2 + z 1 ^ 2 * g 1 ^ 2) * hσ
  linarith [sq_nonneg (z 0 * g 1 - σ * (z 1 * g 0))]

/-- Steps 2 and 3. There is a disc in the new coordinates whose boundary is reached by solutions
that start arbitrarily close to `0`. -/
lemma steps23 {f : Plane → Plane} {U : Set Plane} (hU : IsOpen U) (h0 : (0:Plane) ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (f0 : f 0 = 0) {A S : Mat} (hA : HasFDerivAt f (act A) 0)
    (uS : IsUnit S.det) (shape : Shape (S⁻¹ * A * S)) :
    ∃ ρ > 0, ∀ s, 0 < s → s < ρ → ∃ (x : ℝ → Plane) (T : ℝ), 0 < T ∧ IsSol f U x (Icc 0 T) ∧
      act S⁻¹ (x 0) = !₂[s, 0] ∧ ‖act S⁻¹ (x T)‖ = ρ := by
  have SS' (v) : act S⁻¹ (act S v) = v := by rw [act_mul, Matrix.nonsing_inv_mul _ uS, act_one]
  -- the system in the new coordinates
  have split (y) : act S⁻¹ (f y) = act (S⁻¹ * A * S) (act S⁻¹ y) + act S⁻¹ (f y - act A y) := by
    rw [map_sub, act_mul, act_mul, Matrix.mul_assoc _ S, Matrix.mul_nonsing_inv _ uS,
      Matrix.mul_one]
    abel
  have start (s : ℝ) (hs : 0 < s) : ‖(!₂[s, 0] : Plane)‖ = s := by
    rw [← abs_of_pos hs, ← abs_norm, ← sq_eq_sq_iff_abs_eq_abs, norm_sq]; simp
  rcases shape with ⟨c, c0, hc⟩ | ⟨l, m, l0, m0, hB⟩
  · obtain ⟨ρ, ρ0, hρ, small⟩ := remainder hU h0 f0 hA uS (half_pos c0)
    refine ⟨ρ, ρ0, fun s s0 sρ => ?_⟩
    obtain ⟨x, T, T0, sol, e, hT⟩ := escape hU hf uS (σ := 1) c0 le_rfl hρ (fun y hy _ => by
      set z := act S⁻¹ y with hz
      have a := hc z
      have b := (abs_le.1 (abs_form_le z (act S⁻¹ (f y - act A y)) 1 (by norm_num))).1
      have g := small y hy
      have n := norm_nonneg z
      rw [inner_eq] at a
      rw [split y, ← hz, one_mul, one_mul, ← norm_sq]
      simp only [PiLp.add_apply]
      nlinarith [mul_le_mul_of_nonneg_left g n]) (y := act S !₂[s, 0])
      (by rw [SS', start s s0]; exact sρ) (by rw [SS']; simp; positivity)
    exact ⟨x, T, T0, sol, by rw [e, SS'], hT⟩
  · obtain ⟨ρ, ρ0, hρ, small⟩ := remainder hU h0 f0 hA uS (show 0 < l / 4 by positivity)
    refine ⟨ρ, ρ0, fun s s0 sρ => ?_⟩
    obtain ⟨x, T, T0, sol, e, hT⟩ := escape hU hf uS (σ := -1) l0 (by norm_num) hρ (fun y hy pos => by
      set z := act S⁻¹ y with hz
      have b := (abs_le.1 (abs_form_le z (act S⁻¹ (f y - act A y)) (-1) (by norm_num))).1
      have g := mul_le_mul_of_nonneg_left (small y hy) (norm_nonneg z)
      have n : ‖z‖ ^ 2 ≤ 2 * z 0 ^ 2 := by rw [norm_sq]; linarith
      rw [split y, ← hz, hB]
      rw [← hz] at g
      generalize act S⁻¹ (f y - act A y) = w at b g ⊢
      simp only [PiLp.add_apply, act_apply]
      simp
      have : 0 ≤ l * z 1 ^ 2 := by positivity
      have : 0 ≤ -m * z 1 ^ 2 := mul_nonneg (neg_nonneg.2 m0) (sq_nonneg _)
      have : l * ‖z‖ ^ 2 ≤ l * (2 * z 0 ^ 2) := by gcongr
      nlinarith) (y := act S !₂[s, 0])
      (by rw [SS', start s s0]; exact sρ) (by rw [SS']; simp; positivity)
    exact ⟨x, T, T0, sol, by rw [e, SS'], hT⟩

/-- Arbitrarily close to `0` there are solutions that reach the distance `ρ` from `0` after some
positive time. -/
def Reaches (f : Plane → Plane) (U : Set Plane) (ρ : ℝ) : Prop :=
  ∀ η > 0, ∃ (x : ℝ → Plane) (T : ℝ), 0 < T ∧ IsSol f U x (Icc 0 T) ∧ ‖x 0‖ < η ∧ ‖x T‖ = ρ

lemma Reaches.unstable {f : Plane → Plane} {U : Set Plane} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {ρ : ℝ} (hρ : 0 < ρ) (h : Reaches f U ρ) : ¬Stable f U 0 := by
  rintro ⟨-, st⟩
  obtain ⟨δ, d0, hδ⟩ := st ρ hρ
  obtain ⟨x, T, T0, sol, near, far⟩ := h δ d0
  obtain ⟨z, hz, z0, bound⟩ := hδ (x 0) (sol 0 ⟨le_rfl, T0.le⟩).1 (by simpa using near)
  have e := sol.eqOn hU hf (hz.mono Icc_subset_Ici_self) isPreconnected_Icc ⟨le_rfl, T0.le⟩ z0.symm
    ⟨T0.le, le_rfl⟩
  have := bound T T0.le
  rw [← e, sub_zero, far] at this
  exact this.false

/-- The theorem, with the derivative given by a matrix. -/
lemma reaches {f : Plane → Plane} {U : Set Plane} (hU : IsOpen U) (h0 : (0:Plane) ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (f0 : f 0 = 0) {A : Mat} (hA : HasFDerivAt f (act A) 0) {z : ℂ}
    (hz : z ^ 2 - A.trace * z + A.det = 0) (pos : 0 < z.re) : ∃ ρ > 0, Reaches f U ρ := by
  obtain ⟨S, uS, shape⟩ := step1 A hz pos
  obtain ⟨r, r0, h⟩ := steps23 hU h0 hf f0 hA uS shape
  have SS (v) : act S (act S⁻¹ v) = v := by rw [act_mul, Matrix.mul_nonsing_inv _ uS, act_one]
  refine ⟨r / (‖act S⁻¹‖ + 1), by positivity, fun η η0 => ?_⟩
  set ρ := r / (‖act S⁻¹‖ + 1) with hρ
  have ρ0 : 0 < ρ := by positivity
  let s := min (r / 2) (min η ρ / (2 * (‖act S‖ + 1)))
  have s0 : 0 < s := by positivity
  obtain ⟨x, T, T0, sol, e, hT⟩ := h s s0 ((min_le_left _ _).trans_lt (by linarith))
  have near : ‖x 0‖ < min η ρ := by
    have n : ‖(!₂[s, 0] : Plane)‖ = s := by
      rw [← abs_of_pos s0, ← abs_norm, ← sq_eq_sq_iff_abs_eq_abs, norm_sq]; simp
    have a := (act S).le_opNorm (act S⁻¹ (x 0))
    rw [SS, e, n] at a
    have b : s * (2 * (‖act S‖ + 1)) ≤ min η ρ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have : 0 < min η ρ := by positivity
    nlinarith [norm_nonneg (act S)]
  have far : ρ ≤ ‖x T‖ := by
    have a := (act S⁻¹).le_opNorm (x T)
    rw [hT] at a
    rw [hρ, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (x T)]
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc T0.le sol.continuousOn.norm
    ⟨(near.trans_le (min_le_right _ _)).le, far⟩
  refine ⟨x, t, ht.1.lt_of_ne fun h => ?_, sol.mono (Icc_subset_Icc le_rfl ht.2),
    near.trans_le (min_le_left _ _), et⟩
  rw [← h] at et
  exact (near.trans_le (min_le_right _ _)).ne et

/-- Every linear map of the plane is given by a matrix with the same characteristic
polynomial. -/
lemma matrix_of (L : Plane →L[ℝ] Plane) :
    ∃ A : Mat, act A = L ∧ A.charpoly = (L : Plane →ₗ[ℝ] Plane).charpoly := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine ⟨LinearMap.toMatrix b b L, ?_, LinearMap.charpoly_toMatrix _ _⟩
  ext v : 1
  have : Matrix.toEuclideanLin (LinearMap.toMatrix b b (L : Plane →ₗ[ℝ] Plane)) = L := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  simp only [act, this]; rfl

/-- The field `x' = σ x³`, `y' = -y` of the two examples. -/
def cubic (σ : ℝ) (p : Plane) : Plane := !₂[σ * p 0 ^ 3, -p 1]

lemma cubic_smooth (σ : ℝ) : ContDiffOn ℝ 1 (cubic σ) univ :=
  contDiffOn_pair (contDiff_const.mul ((contDiff_coord 0).pow 3)).contDiffOn
    (contDiff_coord 1).neg.contDiffOn

lemma cubic_deriv (σ : ℝ) : HasFDerivAt (cubic σ) (act !![0, 0; 0, -1]) 0 := by
  have c (i : Fin 2) := hasFDerivAt_coord i 0
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (((c 0).pow 3).const_mul σ).congr_fderiv ?_
    ext v; simp [act_apply]
  · refine (c 1).neg.congr_fderiv ?_
    ext v; simp [act_apply]

/-- For `x' = x³` a solution that starts at `s` reaches `1`. -/
lemma cubic_reaches : Reaches (cubic 1) univ 1 := by
  intro η η0
  let s := min (η / 2) (1 / 2)
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 / 2 := min_le_right _ _
  have sη : s < η := (min_le_left _ _).trans_lt (by linarith)
  let w := fun t => 1 - 2 * s ^ 2 * t
  let T := (1 - s ^ 2) / (2 * s ^ 2)
  have wT : w T = s ^ 2 := by simp only [w, T]; field_simp; ring
  have n (a : ℝ) (h : 0 ≤ a) : ‖(!₂[a, 0] : Plane)‖ = a := by
    rw [← abs_of_nonneg h, ← abs_norm, ← sq_eq_sq_iff_abs_eq_abs, norm_sq]; simp
  refine ⟨fun t => !₂[s / √(w t), 0], T, div_pos (by nlinarith) (by positivity),
    fun t ht => ⟨trivial, ?_⟩, ?_, ?_⟩
  · have w0 : 0 < w t := by
      have : 2 * s ^ 2 * t ≤ 2 * s ^ 2 * T := by gcongr; exact ht.2
      have : w T ≤ w t := by simp only [w]; linarith
      rw [wT] at this
      exact (pow_pos s0 2).trans_le this
    have dw : HasDerivAt w (-(2 * s ^ 2)) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * s ^ 2)).const_sub 1)
    have d := (hasDerivAt_const t s).div (dw.sqrt w0.ne') (Real.sqrt_pos.2 w0).ne'
    have d' : HasDerivAt (fun t => s / √(w t)) ((s / √(w t)) ^ 3) t := by
      refine d.congr_deriv ?_
      have := (Real.sqrt_pos.2 w0).ne'
      field_simp; ring
    refine (hasDerivWithinAt_pair d'.hasDerivWithinAt
      (hasDerivWithinAt_const t _ 0)).congr_deriv ?_
    simp [cubic]
  · simp only []
    rw [n _ (by positivity)]; simpa [w] using sη
  · simp only []
    rw [n _ (by positivity), wT, Real.sqrt_sq s0.le, div_self s0.ne']

/-- For `x' = -x³` the function `x² + y²` decreases strictly. -/
lemma cubic_stable : AsympStable (cubic (-1)) univ 0 := by
  have dV (p : Plane) : HasFDerivAt (fun p : Plane => p 0 ^ 2 + p 1 ^ 2)
      ((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 + (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have c (i : Fin 2) := hasFDerivAt_coord i p
    refine (((c 0).pow 2).add ((c 1).pow 2)).congr_fderiv ?_
    ext v; simp
  have pos (p : Plane) (hp : p ≠ 0) : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rw [← norm_sq]; positivity
  refine Lyapunov.step2 (V := fun p => p 0 ^ 2 + p 1 ^ 2) ⟨isOpen_univ, trivial, cubic_smooth _,
    by ext i; fin_cases i <;> simp [cubic],
    (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).contDiffOn, by simp,
    fun p _ hp => pos p hp⟩ fun p _ hp => ?_
  rw [lie_eq, (dV p).fderiv]
  simp [cubic]
  by_cases h : p 0 = 0
  · have : p 1 ≠ 0 := fun h1 => hp (by ext i; fin_cases i <;> simp [h, h1])
    rw [h]; have := pow_pos (abs_pos.2 this) 2; rw [sq_abs] at this
    nlinarith
  · have := pow_pos (abs_pos.2 h) 4; rw [(by decide : Even 4).pow_abs] at this
    nlinarith [sq_nonneg (p 1)]

/-- ana.plane-flows.instability.proof. If the derivative at the equilibrium `0` has a complex
eigenvalue with a positive real part, then `0` is unstable, and some distance `ρ` is reached by
solutions that start arbitrarily close to `0`. The last part contains the two examples with the same
derivative at `0`. -/
theorem instability :
    (∀ (U : Set Plane) (f : Plane → Plane), IsOpen U → 0 ∈ U → ContDiffOn ℝ 1 f U → f 0 = 0 →
      (∃ z : ℂ, 0 < z.re ∧ (((fderiv ℝ f 0 : Plane →L[ℝ] Plane) :
        Plane →ₗ[ℝ] Plane).charpoly.map (algebraMap ℝ ℂ)).IsRoot z) →
      ¬Stable f U 0 ∧ ∃ ρ > 0, Reaches f U ρ) ∧
    fderiv ℝ (cubic 1) 0 = fderiv ℝ (cubic (-1)) 0 ∧
      ¬Stable (cubic 1) univ 0 ∧ AsympStable (cubic (-1)) univ 0 := by
  refine ⟨fun U f hU h0 hf f0 ⟨z, pos, hz⟩ => ?_,
    by rw [(cubic_deriv _).fderiv, (cubic_deriv _).fderiv],
    cubic_reaches.unstable isOpen_univ (cubic_smooth _) one_pos, cubic_stable⟩
  obtain ⟨A, hA, cA⟩ := matrix_of (fderiv ℝ f 0)
  have d : HasFDerivAt f (act A) 0 := by
    rw [hA]
    exact ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds h0)).hasFDerivAt
  rw [← cA, Matrix.charpoly_fin_two] at hz
  obtain ⟨ρ, ρ0, h⟩ := reaches hU h0 hf f0 d (z := z)
    (by simpa [Polynomial.IsRoot] using hz) pos
  exact ⟨h.unstable hU hf ρ0, ρ, ρ0, h⟩
end
end Arche.Lessons.PlaneFlows.Instability
