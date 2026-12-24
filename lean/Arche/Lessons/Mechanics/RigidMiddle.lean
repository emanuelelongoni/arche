import Arche.Lessons.Mechanics.RigidStability
import Arche.Lessons.Mechanics.Tanh
import Mathlib.Tactic

/-!
The rotation of a rigid body about its middle axis is not stable: on the level of this axis there
is a curve that leads from one side to the other. The last theorem collects all parts.
-/

open Set Filter Topology Real

namespace Arche.Lessons.Mechanics.RigidMiddle

open Vectors Global Rigid RigidStability

variable {I : Fin 3 → ℝ} {m : ℝ}

/-- `κ = √(a/b)` with `a = 1/I₁ - 1/I₂` and `b = 1/I₂ - 1/I₃`. -/
noncomputable def kappa (I : Fin 3 → ℝ) : ℝ := √((1 / I 0 - 1 / I 1) / (1 / I 1 - 1 / I 2))

lemma kappa_pos (h : Moments I) : 0 < kappa I := sqrt_pos.mpr (div_pos h.diff.1 h.diff.2.1)

lemma kappa_sq (h : Moments I) : kappa I ^ 2 * (1 / I 1 - 1 / I 2) = 1 / I 0 - 1 / I 1 := by
  rw [kappa, sq_sqrt (div_pos h.diff.1 h.diff.2.1).le, div_mul_cancel₀ _ h.diff.2.1.ne']

/-- The start near `P` with `|M| = m` and `M₃ = -κ M₁`. -/
noncomputable def start (κ m s : ℝ) : E3 :=
  WithLp.toLp 2 ![s, √(m ^ 2 - (1 + κ ^ 2) * s ^ 2), -κ * s]

lemma start_tendsto (κ : ℝ) (hm : 0 < m) : Tendsto (start κ m) (𝓝 0) (𝓝 (onAxis 1 m)) := by
  have c : Continuous (start κ m) := by
    unfold start
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have e : start κ m 0 = onAxis 1 m := by
    apply ext3 <;> simp [start, onAxis, sqrt_sq hm.le]
  rw [← e]
  exact c.tendsto 0

section
variable {M : ℝ → E3} (h : Moments I) (hM : ∀ t, HasDerivAt M (field I (M t)) t)
include hM

lemma solves : Solves I univ M := fun t _ => (hM t).hasDerivWithinAt

/-- `|M|` is constant. -/
lemma sphere (t : ℝ) : M t 0 ^ 2 + M t 1 ^ 2 + M t 2 ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 := by
  have := norm_const (σ := 1) (I := I) ordConnected_univ
    (fun t _ => by simpa using (hM t).hasDerivWithinAt (s := univ)) t (mem_univ t) 0 (mem_univ 0)
  rwa [norm_sq, norm_sq] at this

include h

/-- `E - |M|²/(2I₂) = ½(aM₁² - bM₃²)` is zero at the start, so it is always zero. -/
lemma level (h0 : M 0 2 = -kappa I * M 0 0) (t : ℝ) : M t 2 ^ 2 = kappa I ^ 2 * M t 0 ^ 2 := by
  have N := sphere hM t
  have E := energy_const ordConnected_univ (solves hM) t (mem_univ t) 0 (mem_univ 0)
  simp only [energy, Fin.sum_univ_three] at E
  have k := kappa_sq h
  have b := h.diff.2.1
  refine mul_left_cancel₀ b.ne' ?_
  rw [h0] at E N
  linear_combination -2 * E + 1 / I 1 * N - (M t 0 ^ 2 - M 0 0 ^ 2) * k

/-- The solution never reaches `M₁ = 0`: there it would be constant. -/
lemma never_zero (h0 : M 0 2 = -kappa I * M 0 0) (s0 : M 0 0 ≠ 0) (t : ℝ) : M t 0 ≠ 0 := by
  intro z0
  have z2 : M t 2 = 0 := by
    have := level h hM h0 t
    rw [z0] at this
    simpa using this
  have rest : field I (M t) = 0 := (field_eq_zero h _).mpr ⟨1, on_axis (by
    simp [Fin.forall_fin_succ, z0, z2])⟩
  have shift : ∀ s, HasDerivAt (fun s => M (s + t)) (field I (M (s + t))) s := fun s =>
    HasDerivAt.comp_add_const s t (hM (s + t))
  have still : ∀ s : ℝ, HasDerivAt (fun _ => M t) (field I (M t)) s := fun s => by
    rw [rest]
    exact hasDerivAt_const s _
  have := congrFun (unique_global (field_contDiff I) shift still (by simp)) (-t)
  simp only [neg_add_cancel] at this
  rw [← this] at s0
  exact s0 z0

/-- `M₃ = -κM₁ ≠ 0` for all `t`. -/
lemma branch (h0 : M 0 2 = -kappa I * M 0 0) (s0 : 0 < M 0 0) (t : ℝ) :
    0 < M t 0 ∧ M t 2 = -kappa I * M t 0 := by
  have k := kappa_pos h
  have c : ∀ i, ContinuousOn (fun t => M t i) univ := fun i t _ =>
    (hasDerivWithinAt_coord.mp (solves hM t (mem_univ t)) i).continuousWithinAt
  have p : ∀ t, 0 < M t 0 := fun t => keeps_sign ordConnected_univ (c 0)
    (fun t _ => never_zero h hM h0 s0.ne' t) (mem_univ 0) s0 t (mem_univ t)
  have q : 0 < -M t 2 := by
    refine keeps_sign ordConnected_univ (c 2).neg (fun t _ e => ?_) (mem_univ 0) ?_ t (mem_univ t)
    · have := level h hM h0 t
      rw [show M t 2 = 0 from neg_eq_zero.mp e] at this
      have : 0 < kappa I ^ 2 * M t 0 ^ 2 := mul_pos (pow_pos k 2) (pow_pos (p t) 2)
      linarith
    · change 0 < -M 0 2
      rw [h0]
      nlinarith
  refine ⟨p t, ?_⟩
  have e : (-M t 2) ^ 2 = (kappa I * M t 0) ^ 2 := by
    rw [neg_sq, level h hM h0 t, mul_pow]
  have := (sq_eq_sq₀ q.le (mul_pos k (p t)).le).mp e
  linarith

/-- `γ = (a + b)κ/(1 + κ²)`. -/
noncomputable def gamma (I : Fin 3 → ℝ) : ℝ :=
  (1 / I 0 - 1 / I 2) * kappa I / (1 + kappa I ^ 2)

/-- `M₂' = -γ(m² - M₂²)`, so `M₂(t) = -m tanh(γm(t - t₀))`. -/
lemma second (hm : 0 < m) (h0 : M 0 2 = -kappa I * M 0 0) (s0 : 0 < M 0 0)
    (r : M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 = m ^ 2) :
    ∃ t₀, ∀ t, M t 1 = -m * tanh (gamma I * m * (t - t₀)) ∧
      (1 + kappa I ^ 2) * M t 0 ^ 2 = m ^ 2 - M t 1 ^ 2 := by
  have k := kappa_pos h
  have hγ : 0 < gamma I := by
    have := h.diff.2.2
    unfold gamma
    positivity
  have S : ∀ t, (1 + kappa I ^ 2) * M t 0 ^ 2 = m ^ 2 - M t 1 ^ 2 := fun t => by
    linear_combination sphere hM t + r - level h hM h0 t
  have less : ∀ t, 0 < m ^ 2 - M t 1 ^ 2 := fun t => by
    have := (branch h hM h0 s0 t).1
    rw [← S]
    positivity
  have mem : ∀ t, M t 1 / m ∈ Ioo (-1) 1 := fun t => by
    have := abs_lt_of_sq_lt_sq' (by linarith [less t] : M t 1 ^ 2 < m ^ 2) hm.le
    rw [mem_Ioo, lt_div_iff₀ hm, div_lt_iff₀ hm]
    constructor <;> linarith [this.1, this.2]
  have d : ∀ t, HasDerivAt (fun s => M s 1) (-gamma I * (m ^ 2 - M t 1 ^ 2)) t := fun t => by
    have := (hasDerivWithinAt_coord.mp (solves hM t (mem_univ t)) 1).hasDerivAt univ_mem
    refine this.congr_deriv ?_
    rw [(field_apply I (M t)).2.1, (branch h hM h0 s0 t).2, ← S, gamma]
    field_simp
  have g : ∀ t, HasDerivAt (fun s => artanh (M s 1 / m) + gamma I * m * s) 0 t := fun t => by
    have := ((Tanh.hasDerivAt_artanh (mem t)).comp t ((d t).div_const m)).add
      ((hasDerivAt_id' t).const_mul (gamma I * m))
    refine this.congr_deriv ?_
    have l := (less t).ne'
    have : 1 - (M t 1 / m) ^ 2 = (m ^ 2 - M t 1 ^ 2) / m ^ 2 := by field_simp
    rw [this]
    field_simp
    ring
  refine ⟨artanh (M 0 1 / m) / (gamma I * m), fun t => ⟨?_, S t⟩⟩
  have := constant ordConnected_univ (fun t _ => (g t).hasDerivWithinAt) t (mem_univ t) 0
    (mem_univ 0)
  have e : artanh (M t 1 / m) =
      -(gamma I * m * (t - artanh (M 0 1 / m) / (gamma I * m))) := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
    simp only [mul_zero, add_zero] at this
    linarith
  have e' := tanh_artanh (mem t)
  rw [e, tanh_neg] at e'
  field_simp at e' ⊢
  linarith

/-- `M(t) → -P`. -/
lemma limit (hm : 0 < m) (h0 : M 0 2 = -kappa I * M 0 0) (s0 : 0 < M 0 0)
    (r : M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 = m ^ 2) : Tendsto M atTop (𝓝 (-onAxis 1 m)) := by
  obtain ⟨t₀, H⟩ := second h hM hm h0 s0 r
  have hγ : 0 < gamma I := by
    have := h.diff.2.2
    have := kappa_pos h
    unfold gamma
    positivity
  have l1 : Tendsto (fun t => M t 1) atTop (𝓝 (-m)) := by
    have inner : Tendsto (fun t => gamma I * m * (t - t₀)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop (by positivity)
    have := (Tanh.tendsto_atTop.comp inner).const_mul (-m)
    rw [mul_one] at this
    exact this.congr fun t => (H t).1.symm
  have l0 : Tendsto (fun t => M t 0) atTop (𝓝 0) := by
    have sq : Tendsto (fun t => √((m ^ 2 - M t 1 ^ 2) / (1 + kappa I ^ 2))) atTop (𝓝 0) := by
      have := ((l1.pow 2).const_sub (m ^ 2)).div_const (1 + kappa I ^ 2)
      rw [neg_sq, sub_self, zero_div] at this
      simpa [Function.comp_def] using (continuous_sqrt.tendsto 0).comp this
    refine sq.congr fun t => ?_
    rw [← (H t).2, mul_div_cancel_left₀ _ (by positivity), sqrt_sq (branch h hM h0 s0 t).1.le]
  have l2 : Tendsto (fun t => M t 2) atTop (𝓝 0) := by
    have := l0.const_mul (-kappa I)
    rw [mul_zero] at this
    exact this.congr fun t => (branch h hM h0 s0 t).2.symm
  have all : Tendsto (fun t => (M t).ofLp) atTop (𝓝 (-onAxis 1 m).ofLp) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [onAxis] using l0
    · simpa [onAxis] using l1
    · simpa [onAxis] using l2
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp all

end

/-- The case `m > 0`. -/
lemma middle_pos (h : Moments I) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ → E3, (∀ t, HasDerivAt M (field I (M t)) t) ∧ ‖M 0 - onAxis 1 m‖ < δ ∧
      Tendsto M atTop (𝓝 (-onAxis 1 m)) := by
  have near := (start_tendsto (kappa I) hm).eventually (Metric.ball_mem_nhds _ hδ)
  have room : ∀ᶠ s : ℝ in 𝓝 0, (1 + kappa I ^ 2) * s ^ 2 < m ^ 2 := by
    have c : Continuous fun s : ℝ => (1 + kappa I ^ 2) * s ^ 2 := by fun_prop
    refine (c.tendsto 0).eventually_lt_const ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := (((near.and room).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨M, M0, hM⟩ := exists_solution I (start (kappa I) m s)
  refine ⟨M, hM, by rw [M0, ← dist_eq_norm]; exact hs1, limit h hM hm ?_ ?_ ?_⟩
  · simp [M0, start]
  · simpa [M0, start] using hs
  · rw [M0]
    simp only [start, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [sq_sqrt (by linarith)]
    ring

/-- The map `(M₁, M₂, M₃) ↦ (-M₁, -M₂, M₃)`. -/
noncomputable def turn (P : E3) : E3 := WithLp.toLp 2 ![-P 0, -P 1, P 2]

/-- It sends solutions to solutions. -/
lemma turn_solves {M : ℝ → E3} (hM : ∀ t, HasDerivAt M (field I (M t)) t) (t : ℝ) :
    HasDerivAt (fun s => turn (M s)) (field I (turn (M t))) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_coord]
  have d := hasDerivWithinAt_coord.mp ((hM t).hasDerivWithinAt (s := univ))
  obtain ⟨e0, e1, e2⟩ := field_apply I (M t)
  obtain ⟨f0, f1, f2⟩ := field_apply I (turn (M t))
  intro i
  fin_cases i
  · refine HasDerivWithinAt.congr_deriv (d 0).neg ?_
    change _ = field I (turn (M t)) 0
    rw [f0, e0]
    simp [turn]
  · refine HasDerivWithinAt.congr_deriv (d 1).neg ?_
    change _ = field I (turn (M t)) 1
    rw [f1, e1]
    simp [turn]
  · refine HasDerivWithinAt.congr_deriv (d 2) ?_
    change _ = field I (turn (M t)) 2
    rw [f2, e2]
    simp [turn]

/-- Part (c). -/
lemma middle (h : Moments I) (hm : m ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ → E3, (∀ t, HasDerivAt M (field I (M t)) t) ∧ ‖M 0 - onAxis 1 m‖ < δ ∧
      Tendsto M atTop (𝓝 (-onAxis 1 m)) := by
  rcases hm.lt_or_gt with hm | hm
  · obtain ⟨M, hM, near, lim⟩ := middle_pos h (neg_pos.mpr hm) hδ
    have t1 : turn (onAxis 1 (-m)) = onAxis 1 m := by apply ext3 <;> simp [turn, onAxis]
    have t2 : turn (-onAxis 1 (-m)) = -onAxis 1 m := by apply ext3 <;> simp [turn, onAxis]
    refine ⟨fun t => turn (M t), turn_solves hM, ?_, ?_⟩
    · have : ‖turn (M 0) - onAxis 1 m‖ ^ 2 = ‖M 0 - onAxis 1 (-m)‖ ^ 2 := by
        rw [← t1, norm_sq, norm_sq]
        simp [turn]
        ring
      rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this]
    · have c : Continuous turn := by
        unfold turn
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      rw [← t2]
      exact (c.tendsto _).comp lim
  · exact middle_pos h hm hδ

/-- geo.mechanics.rigid.proof. The equation `M' = M × N` in components, the existence of solutions
for all times, and the parts (a), (b) and (c); `onAxis k m` is the vector with the component `m`
on the axis `k`. -/
theorem rigid (h : Moments I) :
    ((∀ M : E3, field I M = cross M (WithLp.toLp 2 fun i => M i / I i) ∧
      field I M 0 = (1 / I 2 - 1 / I 1) * M 1 * M 2 ∧
      field I M 1 = (1 / I 0 - 1 / I 2) * M 0 * M 2 ∧
      field I M 2 = (1 / I 1 - 1 / I 0) * M 0 * M 1) ∧
      ∀ P, ∃ M : ℝ → E3, M 0 = P ∧ Solves I univ M) ∧
    -- (a)
    ((∀ (T : Set ℝ) (M : ℝ → E3), T.OrdConnected → Solves I T M → ∀ s ∈ T, ∀ t ∈ T,
      ‖M s‖ ^ 2 = ‖M t‖ ^ 2 ∧
        1 / 2 * ∑ i, M s i ^ 2 / I i = 1 / 2 * ∑ i, M t i ^ 2 / I i) ∧
      ∀ P : E3, Solves I univ (fun _ => P) ↔ ∃ k m, P = onAxis k m) ∧
    -- (b)
    (∀ m : ℝ, m ≠ 0 → ∀ k : Fin 3, k = 0 ∨ k = 2 → ∀ ε > 0, ∃ δ > 0,
      ∀ (T : Set ℝ) (M : ℝ → E3), T.OrdConnected → 0 ∈ T → Solves I T M →
        ‖M 0 - onAxis k m‖ < δ → ∀ t ∈ T, ‖M t - onAxis k m‖ < ε) ∧
    -- (c)
    ∀ m : ℝ, m ≠ 0 → ∀ δ > 0, ∃ M : ℝ → E3, Solves I univ M ∧
      ‖M 0 - onAxis 1 m‖ < δ ∧ Tendsto M atTop (𝓝 (-onAxis 1 m)) := by
  refine ⟨⟨fun M => ⟨rfl, field_apply I M⟩, fun P => ?_⟩, ⟨fun T M hT hM s hs t ht =>
    ⟨norm_const (σ := 1) hT (fun s hs => by simpa using hM s hs) s hs t ht,
      energy_const hT hM s hs t ht⟩, fun P => (constant_solutions h P).trans ?_⟩,
    fun m hm k hk ε hε => stable h hm hk hε, fun m hm δ hδ => ?_⟩
  · obtain ⟨M, M0, hM⟩ := exists_solution I P
    exact ⟨M, M0, fun t _ => (hM t).hasDerivWithinAt⟩
  · refine exists_congr fun k => ⟨fun hk => ⟨P k, ?_⟩, ?_⟩
    · ext j
      by_cases e : j = k
      · simp [onAxis, e]
      · simp [onAxis, e, hk j e]
    · rintro ⟨m, rfl⟩ j hj
      simp [onAxis, hj]
  · obtain ⟨M, hM, near, lim⟩ := middle h hm hδ
    exact ⟨M, fun t _ => (hM t).hasDerivWithinAt, near, lim⟩

end Arche.Lessons.Mechanics.RigidMiddle
