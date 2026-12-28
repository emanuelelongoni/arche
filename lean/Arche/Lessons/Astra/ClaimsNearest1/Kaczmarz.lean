import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Kaczmarz
open scoped RealInnerProductSpace Topology
open Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def step (a : E) (b : ℝ) (x : E) : E :=
  x + ((b - ⟪a,x⟫) / ⟪a,a⟫) • a

lemma hits {a : E} (ha : a ≠ 0) (b : ℝ) (x : E) : ⟪a,step a b x⟫ = b := by
  rw [step, inner_add_right, real_inner_smul_right, div_mul_cancel₀ _
    (real_inner_self_pos.mpr ha).ne']
  ring

theorem closer {a z : E} {b : ℝ} (ha : a ≠ 0) (hz : ⟪a,z⟫ = b) (x : E) :
    ‖z - step a b x‖^2 = ‖z - x‖^2 - ‖step a b x - x‖^2 := by
  let y := step a b x
  have h : ⟪y-x,z-y⟫ = 0 := by
    rw [show y-x = ((b - ⟪a,x⟫) / ⟪a,a⟫) • a by unfold y step; abel, real_inner_smul_left,
      inner_sub_right, hz, hits ha, sub_self, mul_zero]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y-x) (z-y) h
  rw [show y-x+(z-y) = z-x by abel] at e
  change ‖z-y‖^2 = ‖z-x‖^2 - ‖y-x‖^2
  linarith

lemma nearest_step {a z : E} {b : ℝ} (ha : a ≠ 0) (hz : ⟪a,z⟫ = b) (x : E) :
    ‖step a b x - x‖ ≤ ‖z-x‖ ∧ (‖z-x‖ ≤ ‖step a b x - x‖ → z = step a b x) := by
  have e := closer ha hz x
  constructor
  · nlinarith [sq_nonneg ‖z - step a b x‖, norm_nonneg (z-x)]
  · intro h
    have : ‖z-step a b x‖ = 0 := by nlinarith [norm_nonneg (z-x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)

variable {k : ℕ} (hk : 0 < k) (a : Fin k → E) (b : Fin k → ℝ)
  (ha : ∀ i, a i ≠ 0) (x : ℕ → E)

def row (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt t hk⟩

def solves (z : E) := ∀ i, ⟪a i, z⟫ = b i

def cyclic := ∀ t, x (t+1) = step (a (row hk t)) (b (row hk t)) (x t)

variable (hx : cyclic hk a b x)
include ha hx

lemma drop {z : E} (hz : solves a b z) (t : ℕ) :
    ‖z-x (t+1)‖^2 = ‖z-x t‖^2 - ‖x (t+1)-x t‖^2 := by
  rw [hx t]
  exact closer (ha _) (hz _) _

lemma decreases {z : E} (hz : solves a b z) : Antitone (fun t => ‖x t - z‖) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [norm_sub_rev, norm_sub_rev (x t)]
  nlinarith [drop hk a b ha x hx hz t, sq_nonneg ‖x (t+1)-x t‖, norm_nonneg (z-x t)]

lemma vanishes {z : E} (hz : solves a b z) :
    Tendsto (fun t => x (t+1)-x t) atTop (𝓝 0) := by
  have h := tendsto_atTop_ciInf (decreases hk a b ha x hx hz)
    (show BddBelow (Set.range fun t => ‖x t - z‖) from
      ⟨0, by rintro _ ⟨t,rfl⟩; exact norm_nonneg _⟩)
  have h' := h.comp (tendsto_atTop_mono (g := fun n : ℕ => n+1) (fun n => Nat.le_succ n)
    tendsto_id)
  have hl := ((h.pow 2).sub (h'.pow 2)).sqrt
  rw [sub_self, Real.sqrt_zero] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply hl.congr'
  filter_upwards with t
  change Real.sqrt (‖x t-z‖^2 - ‖x (t+1)-z‖^2) = ‖x (t+1)-x t - 0‖
  rw [norm_sub_rev, norm_sub_rev (x (t+1)), drop hk a b ha x hx hz t, sub_sub_cancel,
    Real.sqrt_sq (norm_nonneg _), sub_zero]

lemma nearest_limit {p : E} (hp : solves a b p) (hl : Tendsto x atTop (𝓝 p))
    (z : E) (hz : solves a b z) :
    ‖p-x 0‖ ≤ ‖z-x 0‖ ∧ (‖z-x 0‖ ≤ ‖p-x 0‖ → z = p) := by
  have inv (t : ℕ) : ‖z-x t‖^2 - ‖p-x t‖^2 = ‖z-x 0‖^2 - ‖p-x 0‖^2 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [drop hk a b ha x hx hz, drop hk a b ha x hx hp]
      linarith
  have h := ((tendsto_const_nhds (x := z)).sub hl).norm.pow 2
  have h' := ((tendsto_const_nhds (x := p)).sub hl).norm.pow 2
  have e := tendsto_nhds_unique (h.sub h')
    ((tendsto_const_nhds (x := ‖z-x 0‖^2 - ‖p-x 0‖^2)).congr'
      (Eventually.of_forall fun t => (inv t).symm))
  simp only [sub_self,norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at e
  constructor
  · nlinarith [sq_nonneg ‖z-p‖, norm_nonneg (z-x 0)]
  · intro he
    have : ‖z-p‖ = 0 := by nlinarith [norm_nonneg (z-x 0)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- Extract a limit of round starts. All fixed offsets then have the same limit. -/
theorem kaczmarz [FiniteDimensional ℝ E] (consistent : ∃ z, solves a b z) :
    ∃ p, Tendsto x atTop (𝓝 p) ∧ solves a b p ∧
      ∀ z, solves a b z → ‖p-x 0‖ ≤ ‖z-x 0‖ ∧ (‖z-x 0‖ ≤ ‖p-x 0‖ → z = p) := by
  obtain ⟨z,hz⟩ := consistent
  have hb (n : ℕ) : x (n*k) ∈ Metric.closedBall z ‖x 0-z‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact decreases hk a b ha x hx hz (Nat.zero_le _)
  obtain ⟨p,_,φ,hφ,hp⟩ := (isCompact_closedBall z _).tendsto_subseq hb
  have ht (i : ℕ) : Tendsto (fun t => φ t*k + i) atTop atTop :=
    tendsto_atTop_mono (fun t => (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_add_right _ i))
      hφ.tendsto_atTop
  have shift (i : ℕ) : Tendsto (fun t => x (φ t*k+i)) atTop (𝓝 p) := by
    induction i with
    | zero => exact hp
    | succ i ih =>
      have h := ((vanishes hk a b ha x hx hz).comp (ht i)).add ih
      simpa [Function.comp_def, Nat.add_assoc] using h
  have sol : solves a b p := by
    intro i
    have hrow (t : ℕ) : row hk (φ t*k+i.val) = i := by
      ext
      simp [row, Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
    have hi := (tendsto_const_nhds (x := a i)).inner (𝕜 := ℝ) (shift (i.val + 1))
    apply tendsto_nhds_unique hi
    apply (tendsto_const_nhds (x := b i)).congr'
    filter_upwards with t
    rw [← Nat.add_assoc, hx, hrow, hits (ha i)]
  have lim : Tendsto x atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact (tendsto_iff_tendsto_subseq_of_antitone (decreases hk a b ha x hx sol)
      (ht 0)).mpr (tendsto_iff_norm_sub_tendsto_zero.mp (shift 0))
  exact ⟨p,lim,sol,nearest_limit hk a b ha x hx sol lim⟩

end
end Arche.Lessons.Astra.ClaimsNearest1.Kaczmarz
