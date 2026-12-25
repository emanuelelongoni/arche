import Arche.Lessons.Contractions.Gronwall
import Arche.Lessons.Contractions.Picard
import Arche.Lessons.Contractions.Power

set_option autoImplicit false

/-!
Words and lemmas shared by the certificates of the prose of
`dev.ana.contract.picard.one-future`: laws in proportion, true films, the correction, the bound for
`k` corrections, and one true film for all time.
-/

noncomputable section

namespace Arche.Developments.OneFuture

open Set Filter Topology Function MeasureTheory
open Arche.Lessons.Contractions

/-- The states: `ℝⁿ` with the usual distance. -/
abbrev States (n : ℕ) := EuclideanSpace ℝ (Fin n)

section general

variable {E : Type*} [NormedAddCommGroup E]

/-- The speeds are in proportion to the states, with the number `L`. -/
def Tame (L : ℝ) (F : E → E) : Prop := ∀ p q, ‖F p - F q‖ ≤ L * ‖p - q‖

theorem Tame.lipschitz {L : ℝ} {F : E → E} (h : Tame L F) : LipschitzWith |L|.toNNReal F := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg L)]
  exact (h p q).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))

theorem Tame.continuous {L : ℝ} {F : E → E} (h : Tame L F) : Continuous F := h.lipschitz.continuous

/-- With two different states, the number `L` cannot be negative. -/
theorem Tame.nonneg [Nontrivial E] {L : ℝ} {F : E → E} (h : Tame L F) : 0 ≤ L := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne E
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h p q)) (norm_sub_pos_iff.2 hpq)

theorem Tame.neg {L : ℝ} {F : E → E} (h : Tame L F) : Tame L (fun p => -F p) := fun p q => by
  rw [neg_sub_neg, norm_sub_rev]; exact h p q

variable [NormedSpace ℝ E]

/-- `x` is a true film of the law `F` for the time from `0` to `T`: `x' = F(x)`, one-sided at the
ends. -/
def TrueOn (F : E → E) (T : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t

/-- `x` is a true film of the law `F` for all real times. -/
def TrueFilm (F : E → E) (x : ℝ → E) : Prop := ∀ t, HasDerivAt x (F (x t)) t

theorem TrueOn.continuousOn {F : E → E} {T : ℝ} {x : ℝ → E} (h : TrueOn F T x) :
    ContinuousOn x (Icc 0 T) := fun t ht => (h t ht).continuousWithinAt

theorem TrueOn.mono {F : E → E} {T T' : ℝ} {x : ℝ → E} (h : TrueOn F T x) (hT : T' ≤ T) :
    TrueOn F T' x := fun t ht =>
  (h t ⟨ht.1, ht.2.trans hT⟩).mono (Icc_subset_Icc le_rfl hT)

theorem TrueFilm.trueOn {F : E → E} {x : ℝ → E} (h : TrueFilm F x) (T : ℝ) : TrueOn F T x :=
  fun t _ => (h t).hasDerivWithinAt

/-- A film played backwards from the time `T` obeys the law `-F`. -/
theorem TrueOn.reverse {F : E → E} {T : ℝ} {x : ℝ → E} (h : TrueOn F T x) :
    TrueOn (fun p => -F p) T (fun t => x (T - t)) := by
  intro t ht
  have := (h (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t
    (((hasDerivAt_id' t).const_sub T).hasDerivWithinAt (s := Icc 0 T))
    (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  simpa [comp_def] using this

variable [CompleteSpace E]

/-- A law as a step: the true films from `p` are the continuous solutions of the integral
equation. -/
theorem trueOn_iff {F : E → E} (hF : Continuous F) {T : ℝ} (hT : 0 ≤ T) (p : E) (x : ℝ → E) :
    (TrueOn F T x ∧ x 0 = p) ↔
      ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t = p + ∫ s in (0 : ℝ)..t, F (x s) := by
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨h.continuousOn, fun t ht => ?_⟩
    have := Gronwall.recover (hF.comp_continuousOn h.continuousOn) h ht
    simp only [comp_apply] at this
    rw [this, h0, add_sub_cancel]
  · rintro ⟨cx, h⟩
    exact ⟨fun t ht => ((Gronwall.primitive (hF.comp_continuousOn cx) ht).const_add p).congr h
      (h t ht), by simpa using h 0 (left_mem_Icc.2 hT)⟩

/-- Two true films of one law part at most like `e^(Lt)`. -/
theorem parting {L : ℝ} {F : E → E} (hF : Tame L F) {T : ℝ} {x y : ℝ → E} (hx : TrueOn F T x)
    (hy : TrueOn F T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t - y t‖ ≤ ‖x 0 - y 0‖ * Real.exp (L * t) := by
  simpa using Gronwall.dependence (D := univ) (F := fun z : ℝ × E => F z.2)
    (hF.continuous.comp continuous_snd).continuousOn (fun _ _ p _ q _ => hF p q)
    (mapsTo_univ x _) (mapsTo_univ y _) hx hy ht

/-- At most one true film from a state, for the time from `0` to `T`. -/
theorem trueOn_unique {L : ℝ} {F : E → E} (hF : Tame L F) {T : ℝ} {x y : ℝ → E}
    (hx : TrueOn F T x) (hy : TrueOn F T y) (h0 : x 0 = y 0) : EqOn x y (Icc 0 T) := by
  intro t ht
  have := parting hF hx hy ht
  rw [h0, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The same for the past and the future together. -/
theorem unique_around {L : ℝ} {F : E → E} (hF : Tame L F) {T : ℝ} {x y : ℝ → E}
    (hx : ∀ t ∈ Ioo (-T) T, HasDerivAt x (F (x t)) t)
    (hy : ∀ t ∈ Ioo (-T) T, HasDerivAt y (F (y t)) t) (h0 : x 0 = y 0) {t : ℝ}
    (ht : t ∈ Ioo (-T) T) : x t = y t := by
  rcases le_total 0 t with h | h
  · refine trueOn_unique hF (T := t) (fun s hs => (hx s ⟨?_, ?_⟩).hasDerivWithinAt)
      (fun s hs => (hy s ⟨?_, ?_⟩).hasDerivWithinAt) h0 (right_mem_Icc.2 h) <;>
      linarith [ht.1, ht.2, hs.1, hs.2]
  · have back {z : ℝ → E} (hz : ∀ t ∈ Ioo (-T) T, HasDerivAt z (F (z t)) t) :
        TrueOn (fun p => -F p) (-t) (fun s => z (-s)) := by
      intro s hs
      have := (hz (-s) ⟨by linarith [ht.1, hs.2], by linarith [ht.1, ht.2, hs.1]⟩).scomp s
        (hasDerivAt_neg' s)
      simpa [comp_def] using this.hasDerivWithinAt (s := Icc 0 (-t))
    simpa using trueOn_unique hF.neg (back hx) (back hy) (by simpa using h0)
      (right_mem_Icc.2 (neg_nonneg.2 h))

/-- At most one true film for all time. -/
theorem trueFilm_unique {L : ℝ} {F : E → E} (hF : Tame L F) {x y : ℝ → E}
    (hx : TrueFilm F x) (hy : TrueFilm F y) (h0 : x 0 = y 0) : x = y := by
  funext t
  exact unique_around hF (T := |t| + 1) (fun s _ => hx s) (fun s _ => hy s) h0
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-! ### Corrections -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- If the distance at the time `t` after a step is at most `∫₀ᵗ M · (distance before)`, then after
`k` steps it is at most `(Mt)^k / k!` times the bound `D` for the first distance. -/
theorem iterate_bound {B : Type*} [MetricSpace B] {T M D : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {S : C(Icc 0 T, B) → C(Icc 0 T, B)}
    (step : ∀ x y t, dist (S x t) (S y t) ≤
      ∫ s in (0 : ℝ)..t.val, M * dist (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s)))
    {x y : C(Icc 0 T, B)} (h : ∀ t, dist (x t) (y t) ≤ D) (k : ℕ) (t : Icc 0 T) :
    dist (S^[k] x t) (S^[k] y t) ≤ (M * t) ^ k / k.factorial * D := by
  induction k generalizing t with
  | zero => simpa using h t
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have e := Picard.integratePower 0 t.val M D k
    simp only [sub_zero] at e
    rw [← e]
    refine (step _ _ _).trans (intervalIntegral.integral_mono_on t.2.1 ?_ ?_ fun s hs => ?_)
    · exact (continuous_const.mul (((S^[k] x).continuous.comp continuous_projIcc).dist
        ((S^[k] y).continuous.comp continuous_projIcc))).intervalIntegrable _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · refine mul_le_mul_of_nonneg_left ?_ hM
      rw [projIcc_of_mem hT ⟨hs.1, hs.2.trans t.2.2⟩]
      exact ih ⟨s, hs.1, hs.2.trans t.2.2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- Some number of steps together is a contraction. -/
theorem some_iterate_contracts {B : Type*} [MetricSpace B] {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {S : C(Icc 0 T, B) → C(Icc 0 T, B)}
    (step : ∀ x y t, dist (S x t) (S y t) ≤
      ∫ s in (0 : ℝ)..t.val, M * dist (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s))) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ x y, dist (S^[k] x) (S^[k] y) ≤ q * dist x y := by
  obtain ⟨k, hk, h1⟩ := (((FloorSemiring.tendsto_pow_div_factorial_atTop (M * T)).eventually
    (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)).exists
  refine ⟨k, h1, _, by positivity, hk, fun x y => ?_⟩
  refine (ContinuousMap.dist_le (by positivity)).2 fun t =>
    (iterate_bound hT hM step (fun s => ContinuousMap.dist_apply_le_dist s) k t).trans ?_
  have ht := t.2.1
  have := t.2.2
  gcongr

/-- The correction: run from `p` with the speeds that the law gives for the pictures of `x`. The
film `x` on the time from `0` to `T` is continued by its last picture, so that the integral can be
written; for `t` in `[0,T]` this plays no part (`correct_apply`). -/
def correct {T : ℝ} (hT : 0 ≤ T) {F : E → E} (hF : Continuous F) (p : E) (x : C(Icc 0 T, E)) :
    C(Icc 0 T, E) where
  toFun t := p + ∫ s in (0 : ℝ)..t, F (x (projIcc 0 T hT s))
  continuous_toFun := by
    have c : Continuous fun s => F (x (projIcc 0 T hT s)) :=
      hF.comp (x.continuous.comp continuous_projIcc)
    exact continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b => c.intervalIntegrable a b) 0).comp continuous_subtypeVal)

omit [CompleteSpace E] in
/-- The correction of a film that is given as a function on the line. -/
theorem correct_apply {T : ℝ} (hT : 0 ≤ T) {F : E → E} (hF : Continuous F) (p : E)
    (x : C(Icc 0 T, E)) (z : ℝ → E) (hz : ∀ t : Icc 0 T, z t = x t) (t : Icc 0 T) :
    correct hT hF p x t = p + ∫ s in (0 : ℝ)..t, F (z s) := by
  change p + _ = _
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.2.1] at hs
  have m : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
  simp only [projIcc_of_mem hT m, ← hz ⟨s, m⟩]

omit [CompleteSpace E] in
/-- What one correction does with the distance. -/
theorem correct_step {T L : ℝ} (hT : 0 ≤ T) {F : E → E} (hF : Tame L F) (p : E)
    (x y : C(Icc 0 T, E)) (t : Icc 0 T) :
    dist (correct hT hF.continuous p x t) (correct hT hF.continuous p y t) ≤
      ∫ s in (0 : ℝ)..t.val, L * dist (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s)) := by
  have c (x : C(Icc 0 T, E)) : Continuous fun s => F (x (projIcc 0 T hT s)) :=
    hF.continuous.comp (x.continuous.comp continuous_projIcc)
  change dist (p + _) (p + _) ≤ _
  rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
    ((c x).intervalIntegrable _ _) ((c y).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
    (intervalIntegral.integral_mono_on t.2.1 (((c x).sub (c y)).norm.intervalIntegrable _ _)
      ((continuous_const.mul ((x.continuous.comp continuous_projIcc).dist
        (y.continuous.comp continuous_projIcc))).intervalIntegrable _ _) fun s _ => ?_)
  rw [dist_eq_norm]
  exact hF _ _

/-- A true film from `p` for the time from `0` to `T`: the fixed point of the correction. -/
theorem trueOn_exists {L : ℝ} {F : E → E} (hF : Tame L F) {T : ℝ} (hT : 0 ≤ T) (p : E) :
    ∃ x, TrueOn F T x ∧ x 0 = p := by
  have hF' : Tame |L| F := fun p q =>
    (hF p q).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  obtain ⟨k, hk, q, q0, q1, h⟩ :=
    some_iterate_contracts hT (abs_nonneg L) (correct_step hT hF' p)
  obtain ⟨x, hx, -⟩ := Power.power (correct hT hF'.continuous p) k hk q q0 q1 h
  refine ⟨fun t => x (projIcc 0 T hT t), (trueOn_iff hF.continuous hT p _).2
    ⟨(x.continuous.comp continuous_projIcc).continuousOn, fun t ht => ?_⟩⟩
  have := DFunLike.congr_fun hx ⟨t, ht⟩
  simp only [projIcc_of_mem hT ht]
  exact this.symm

/-- A true film from `p` for the time from `-T` to `T`. Go back with the law `-F`, and from there
forward with the law `F`. -/
theorem exists_around {L : ℝ} {F : E → E} (hF : Tame L F) {T : ℝ} (hT : 0 < T) (p : E) :
    ∃ x : ℝ → E, x 0 = p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt x (F (x t)) t := by
  obtain ⟨v, hv, v0⟩ := trueOn_exists hF.neg hT.le p
  obtain ⟨w, hw, w0⟩ := trueOn_exists hF (T := 2 * T) (by linarith) (v T)
  have r : TrueOn F T fun t => v (T - t) := by simpa using hv.reverse
  have e := trueOn_unique hF (hw.mono (by linarith)) r (by simpa using w0) (right_mem_Icc.2 hT.le)
  refine ⟨fun t => w (t + T), by simpa [v0] using e, fun t ht => ?_⟩
  exact ((hw (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
    (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))).comp_add_const t T

/-- One true film for all time. -/
theorem trueFilm_exists {L : ℝ} {F : E → E} (hF : Tame L F) (p : E) :
    ∃ x, TrueFilm F x ∧ x 0 = p := by
  choose X X0 hX using fun T : {T : ℝ // 0 < T} => exists_around hF T.2 p
  let N (t : ℝ) : {T : ℝ // 0 < T} := ⟨|t| + 1, by positivity⟩
  refine ⟨fun t => X (N t) t, fun t => ?_, X0 _⟩
  have near : (fun s => X (N s) s) =ᶠ[𝓝 t] X (N t) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |t|))] with s hs
    have m {a : ℝ} (ha : |s| < a) : s ∈ Ioo (-a) a := abs_lt.1 ha
    have key {A B : {T : ℝ // 0 < T}} (hA : A.1 ≤ B.1) (hs : |s| < A.1) : X A s = X B s :=
      unique_around hF (hX A) (fun u hu => hX B u ⟨by linarith [hu.1], hu.2.trans_le hA⟩)
        ((X0 A).trans (X0 B).symm) (m hs)
    rcases le_total (N s).1 (N t).1 with h | h
    · exact key h (lt_add_one |s|)
    · exact (key h hs).symm
  have := hX (N t) t (abs_lt.1 (lt_add_one |t|))
  exact this.congr_of_eventuallyEq near

end general

/-! ### Place and speed -/

/-- The pair (place, speed) as a point of the plane. -/
def pair (x v : ℝ) : States 2 := !₂[x, v]

/-- The law of the spring: `(x, v)' = (v, -x)`. -/
def spring (z : States 2) : States 2 := pair (z 1) (-z 0)

theorem spring_pair (x v : ℝ) : spring (pair x v) = pair v (-x) := by simp [spring, pair]

theorem pair_inj {x v x' v' : ℝ} (h : pair x v = pair x' v') : x = x' ∧ v = v' :=
  ⟨by simpa [pair] using congrArg (· 0) h, by simpa [pair] using congrArg (· 1) h⟩

theorem norm_pair (x v : ℝ) : ‖pair x v‖ = √(x ^ 2 + v ^ 2) := by
  simp [EuclideanSpace.norm_eq, pair, Fin.sum_univ_two]

theorem hasDerivAt_pair {x v : ℝ → ℝ} {x' v' t : ℝ} (hx : HasDerivAt x x' t)
    (hv : HasDerivAt v v' t) : HasDerivAt (fun s => pair (x s) (v s)) (pair x' v') t := by
  have h : HasDerivAt (fun s => ![x s, v s]) ![x', v'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hx
    · simpa using hv
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h)

/-- The law of the spring keeps all distances. -/
theorem spring_isometry (p q : States 2) : ‖spring p - spring q‖ = ‖p - q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [spring, pair, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp
  ring

theorem spring_tame : Tame 1 spring := fun p q => by rw [spring_isometry, one_mul]

end Arche.Developments.OneFuture
