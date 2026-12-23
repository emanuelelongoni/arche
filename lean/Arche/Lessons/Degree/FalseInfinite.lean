import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! top.degree.false-infinite.witness. -/

noncomputable section
open Set Metric Topology
open scoped RealInnerProductSpace ENNReal
namespace Arche.Lessons.Degree.FalseInfinite

/-- The space of the square summable real sequences. -/
abbrev H := lp (fun _ : ℕ => ℝ) 2

/-- The sequence `(a, x₁, x₂, …)`. -/
def cons (a : ℝ) (x : H) : H :=
  ⟨fun n => Nat.casesOn n a x, by
    apply memℓp_gen
    have h := (lp.memℓp x).summable (by norm_num)
    rw [← summable_nat_add_iff 1]
    exact h⟩

@[simp] lemma cons_zero (a : ℝ) (x : H) : cons a x 0 = a := rfl
@[simp] lemma cons_succ (a : ℝ) (x : H) (n : ℕ) : cons a x (n+1) = x n := rfl

lemma hasSum_sq (x : H) : HasSum (fun n => x n ^ 2) (‖x‖^2) := by
  have := lp.hasSum_inner (𝕜 := ℝ) x x
  rw [real_inner_self_eq_norm_sq] at this
  simpa [pow_two] using this

lemma norm_cons (a : ℝ) (x : H) : ‖cons a x‖^2 = a^2 + ‖x‖^2 := by
  have h := (hasSum_sq (cons a x))
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [cons_succ, Finset.range_one, Finset.sum_singleton, cons_zero] at h'
  linarith [h'.unique (hasSum_sq x)]

lemma cons_sub (a b : ℝ) (x y : H) : cons a x - cons b y = cons (a-b) (x-y) := by
  ext n
  cases n <;> rfl

/-- Shift, and fill the first place. -/
def T (x : H) : H := cons √(1 - ‖x‖^2) x

/-- The images lie on the border. -/
theorem norm_T {x : H} (hx : ‖x‖ ≤ 1) : ‖T x‖ = 1 := by
  have h : ‖T x‖^2 = 1 := by
    rw [T, norm_cons, Real.sq_sqrt (by nlinarith [norm_nonneg x])]; ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- The formula for the distance of two images. -/
theorem dist_T (x y : H) :
    ‖T x - T y‖^2 = (√(1 - ‖x‖^2) - √(1 - ‖y‖^2))^2 + ‖x - y‖^2 := by
  rw [T, T, cons_sub, norm_cons]

theorem T_continuous : Continuous T := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : Continuous fun y : H => √((√(1 - ‖y‖^2) - √(1 - ‖x‖^2))^2 + ‖y - x‖^2) := by fun_prop
  have := h.tendsto x
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_zero] at this
  refine this.congr fun y => ?_
  rw [← dist_T, Real.sqrt_sq (norm_nonneg _)]

/-- A fixed point in the ball would be a constant sequence that starts with `0`. -/
theorem no_fixed {x : H} (hx : ‖x‖ ≤ 1) : T x ≠ x := by
  intro e
  have n : ‖x‖ = 1 := by rw [← e]; exact norm_T hx
  have z (i : ℕ) : x i = 0 := by
    induction i with
    | zero => rw [← e, T, cons_zero, n]; simp
    | succ i ih => rw [← e, T, cons_succ, ih]
  have : x = 0 := by ext i; exact z i
  rw [this, norm_zero] at n
  exact zero_ne_one n

/-- The unit vectors. -/
def e (i : ℕ) : H := lp.single 2 i 1

lemma norm_e (i : ℕ) : ‖e i‖ = 1 := by simp [e, lp.norm_single]

/-- Each unit vector goes to the next one. -/
theorem T_e (i : ℕ) : T (e i) = e (i+1) := by
  ext n
  cases n with
  | zero => simp [T, e, lp.single_apply]
  | succ n => simp [T, e, lp.single_apply, Pi.single_apply]

/-- The images of the unit vectors have the distance `√2` from each other. -/
theorem far {i j : ℕ} (h : i ≠ j) : ‖T (e i) - T (e j)‖ = √2 := by
  have o : ⟪e (i+1), e (j+1)⟫ = 0 := by
    simp [e, lp.inner_single_left, lp.single_apply, h]
  rw [T_e, T_e, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_e, norm_e, o]
  norm_num

/-- So the values lie in no compact set. -/
theorem not_compact : ¬ ∃ K : Set H, IsCompact K ∧ MapsTo T (closedBall 0 1) K := by
  rintro ⟨K,cK,m⟩
  obtain ⟨a,_,φ,mono,lim⟩ := cK.tendsto_subseq (x := fun i => T (e i))
    fun i => m (by simp [norm_e])
  have c := lim.cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp c 1 one_pos
  have := hN N le_rfl (N+1) (Nat.le_succ N)
  rw [dist_eq_norm] at this
  change ‖T (e (φ N)) - T (e (φ (N+1)))‖ < 1 at this
  rw [far (mono (Nat.lt_succ_self N)).ne] at this
  have : (1:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- The point where the ray from `T x` through `x` leaves the ball gives a retraction of the ball
to its border. -/
theorem retraction : ∃ ρ : H → H, ContinuousOn ρ (closedBall 0 1) ∧
    (∀ x ∈ closedBall (0:H) 1, ‖ρ x‖ = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧ ρ x = x + s • (x - T x)) ∧
    ∀ x ∈ sphere (0:H) 1, ρ x = x := by
  let d := fun x => x - T x
  let p := fun x => ⟪x, d x⟫
  let s := fun x => (-p x + √(p x ^2 + ‖d x‖^2 * (1 - ‖x‖^2))) / ‖d x‖^2
  have cd : Continuous d := continuous_id.sub T_continuous
  have cp : Continuous p := continuous_id.inner cd
  have pos (x) (hx : x ∈ closedBall (0:H) 1) : 0 < ‖d x‖^2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (no_fixed (by simpa using hx)).symm)) 2
  have root (x) (hx : x ∈ closedBall (0:H) 1) : 0 ≤ ‖d x‖^2 * (1 - ‖x‖^2) := by
    have : ‖x‖ ≤ 1 := by simpa using hx
    exact mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg x])
  refine ⟨fun x => x + s x • d x, ?_, fun x hx => ⟨?_, s x, ?_, rfl⟩, fun x hx => ?_⟩
  · have cr : Continuous fun x => p x ^2 + ‖d x‖^2 * (1 - ‖x‖^2) :=
      (cp.pow 2).add ((cd.norm.pow 2).mul (continuous_const.sub (continuous_norm.pow 2)))
    have cs : ContinuousOn s (closedBall 0 1) :=
      (cp.neg.add cr.sqrt).continuousOn.div (cd.norm.pow 2).continuousOn fun x hx => (pos x hx).ne'
    exact continuousOn_id.add (cs.smul cd.continuousOn)
  · have q := Real.sq_sqrt (add_nonneg (sq_nonneg (p x)) (root x hx))
    have e : s x * ‖d x‖^2 = -p x + √(p x ^2 + ‖d x‖^2 * (1 - ‖x‖^2)) :=
      div_mul_cancel₀ _ (pos x hx).ne'
    have key : ‖d x‖^2 * (‖x + s x • d x‖^2 - 1) = 0 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      change ‖d x‖^2 * (‖x‖^2 + 2 * (s x * p x) + s x^2 * ‖d x‖^2 - 1) = 0
      have : (s x * ‖d x‖^2 + p x)^2 = p x ^2 + ‖d x‖^2 * (1 - ‖x‖^2) := by
        rw [e]; linear_combination q
      linear_combination this
    have := (mul_eq_zero.mp key).resolve_left (pos x hx).ne'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (sub_eq_zero.mp this)
  · apply div_nonneg _ (sq_nonneg _)
    have : p x ≤ √(p x ^2 + ‖d x‖^2 * (1 - ‖x‖^2)) :=
      Real.le_sqrt_of_sq_le (by linarith [root x hx])
    linarith
  · have n : ‖x‖ = 1 := by simpa using hx
    have a : 0 ≤ p x := by
      change 0 ≤ ⟪x, x - T x⟫
      rw [inner_sub_right, real_inner_self_eq_norm_sq, n]
      have := real_inner_le_norm x (T x)
      rw [n, norm_T n.le] at this
      linarith
    have : s x = 0 := by simp [s, n, Real.sqrt_sq a]
    simp [this]

/-- top.degree.false-infinite.witness, the main part. The map `T` is a continuous map of the closed unit ball of
`ℓ²` to itself without a fixed point. -/
theorem refutes : ¬ ∀ f : H → H, ContinuousOn f (closedBall 0 1) →
    MapsTo f (closedBall 0 1) (closedBall 0 1) → ∃ x ∈ closedBall (0:H) 1, f x = x := by
  intro h
  obtain ⟨x,hx,fix⟩ := h T T_continuous.continuousOn fun x hx => by
    rw [mem_closedBall_zero_iff, norm_T (by simpa using hx)]
  exact no_fixed (by simpa using hx) fix

/-- top.degree.false-infinite.witness. The claim is false, by a map to the border; its values lie
in no compact set; and the ball can be retracted to its border along the rays from `T x`. -/
theorem witness :
    (¬ ∀ f : H → H, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) (closedBall 0 1) → ∃ x ∈ closedBall (0:H) 1, f x = x) ∧
    (Continuous T ∧ ∀ x ∈ closedBall (0:H) 1, ‖T x‖ = 1 ∧ T x ≠ x) ∧
    ((∀ i, T (e i) = e (i+1)) ∧ (∀ i j, i ≠ j → ‖T (e i) - T (e j)‖ = √2) ∧
      ¬ ∃ K : Set H, IsCompact K ∧ MapsTo T (closedBall 0 1) K) ∧
    ∃ ρ : H → H, ContinuousOn ρ (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0:H) 1, ‖ρ x‖ = 1 ∧ ∃ s : ℝ, 0 ≤ s ∧ ρ x = x + s • (x - T x)) ∧
      ∀ x ∈ sphere (0:H) 1, ρ x = x :=
  ⟨refutes, ⟨T_continuous, fun _ hx =>
    ⟨norm_T (by simpa using hx), no_fixed (by simpa using hx)⟩⟩,
    ⟨T_e, fun _ _ h => far h, not_compact⟩, retraction⟩

end Arche.Lessons.Degree.FalseInfinite
