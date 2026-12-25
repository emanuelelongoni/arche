import Arche.Lessons.Next.C4Numeric.Rounds

/-!
`lin.numeric.gauss-seidel`: for a positive definite matrix the method of Gauss and Seidel goes
downhill, one axis after the other.
-/

set_option autoImplicit false

open Matrix Finset Filter Topology
noncomputable section
namespace Arche.Lessons.Next.C4Numeric.GaussSeidel

open Arche.Lessons.Next.C4Numeric.Iteration Arche.Lessons.Next.C4Numeric.Rounds

variable {n : ℕ}

/-- `f(x) = ½⟨x, Ax⟩ - ⟨b, x⟩`. -/
def f (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : ℝ := 1 / 2 * (x ⬝ᵥ A *ᵥ x) - b ⬝ᵥ x

/-- The step along the `i`th axis with `t = r_i / a_ii`, `r = b - A x`. -/
def step (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  x + ((b - A *ᵥ x) i / A i i) • Pi.single i 1

/-- `|v|_A²` -/
def Q (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := v ⬝ᵥ A *ᵥ v

variable {A : Matrix (Fin n) (Fin n) ℝ}

lemma symm_dot (hs : A.IsSymm) (v w : Fin n → ℝ) : v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]

lemma diag_pos (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (i : Fin n) : 0 < A i i := by
  have := hp (Pi.single i 1) (by simp)
  simpa using this

/-- Step 1: the value of `f` along the `i`th axis. -/
lemma f_axis (hs : A.IsSymm) (b x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    f A b (x + t • Pi.single i 1) = f A b x - t * (b - A *ᵥ x) i + t ^ 2 / 2 * A i i := by
  have h1 : x ⬝ᵥ A *ᵥ Pi.single i 1 = (A *ᵥ x) i := by
    rw [symm_dot hs, single_one_dotProduct]
  have h2 : (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ A *ᵥ Pi.single i 1 = A i i := by simp
  simp only [f, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, h1, h2, single_one_dotProduct, dotProduct_single_one, smul_eq_mul,
    Pi.sub_apply]
  ring

lemma f_step (hs : A.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (b x : Fin n → ℝ) (i : Fin n) :
    f A b (step A b x i) = f A b x - (b - A *ᵥ x) i ^ 2 / (2 * A i i) := by
  have := (diag_pos hp i).ne'
  rw [step, f_axis hs]
  field_simp
  ring

/-- Part (a). -/
lemma partA (hs : A.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (b x : Fin n → ℝ) (i : Fin n) :
    (∀ t : ℝ, (∀ s : ℝ, f A b (x + t • Pi.single i 1) ≤ f A b (x + s • Pi.single i 1)) ↔
      t = (b - A *ᵥ x) i / A i i) ∧
    (A *ᵥ step A b x i) i = b i ∧
    f A b (step A b x i) = f A b x - (b - A *ᵥ x) i ^ 2 / (2 * A i i) := by
  have ha := diag_pos hp i
  -- completing the square
  have sq (t : ℝ) : f A b (x + t • Pi.single i 1)
      = f A b (step A b x i) + A i i / 2 * (t - (b - A *ᵥ x) i / A i i) ^ 2 := by
    rw [f_step hs hp, f_axis hs]
    field_simp
    ring
  refine ⟨fun t => ⟨fun h => ?_, ?_⟩, ?_, f_step hs hp b x i⟩
  · have := h ((b - A *ᵥ x) i / A i i)
    rw [sq, sq ((b - A *ᵥ x) i / A i i), sub_self] at this
    have z : (t - (b - A *ᵥ x) i / A i i) ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      by_contra hc
      have := mul_pos (half_pos ha) (not_le.mp hc)
      linarith
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp z)
  · rintro rfl s
    rw [sq, sq s, sub_self]
    have := mul_nonneg (half_pos ha).le (sq_nonneg (s - (b - A *ᵥ x) i / A i i))
    linarith
  · rw [step, mulVec_add, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply]
    rw [div_mul_cancel₀ _ ha.ne', Pi.sub_apply]
    ring

/-- One round consists of the steps along the axes `1, …, n`, in this order. -/
lemma round_steps (hA : ∀ i, A i i ≠ 0) (b x x' : Fin n → ℝ) (h : IsSeidel A b x x') :
    (List.finRange n).foldl (step A b) x = x' := by
  -- after `m` steps the first `m` unknowns are new
  have inv (m : ℕ) (hm : m ≤ n) : ((List.finRange n).take m).foldl (step A b) x
      = fun j => if j.val < m then x' j else x j := by
    induction m with
    | zero => simp
    | succ m ih =>
      have lt : m < n := hm
      rw [List.take_add_one, List.foldl_append, ih lt.le]
      have get : (List.finRange n)[m]? = some ⟨m, lt⟩ := by simp [lt]
      rw [get]
      set i : Fin n := ⟨m, lt⟩ with hi
      set y : Fin n → ℝ := fun j => if j.val < m then x' j else x j with hy
      change step A b y i = _
      have yi : y i = x i := by simp [hy, hi]
      have s : (A *ᵥ y) i = ∑ j ∈ univ.filter (· < i), A i j * x' j + A i i * x i
          + ∑ j ∈ univ.filter (i < ·), A i j * x j := by
        change ∑ j, A i j * y j = _
        rw [sum_split i, yi]
        congr 1
        · congr 1
          exact sum_congr rfl fun j hj => by
            have : j.val < m := (mem_filter.mp hj).2
            simp [hy, this]
        · exact sum_congr rfl fun j hj => by
            have : ¬ j.val < m := not_lt.mpr (le_of_lt (show m < j.val from (mem_filter.mp hj).2))
            simp [hy, this]
      ext j
      by_cases hj : j = i
      · rw [hj]
        have e : x' i = x i + (b - A *ᵥ y) i / A i i := by
          rw [h i, Pi.sub_apply, s]
          have := hA i
          field_simp
          ring
        have lhs : step A b y i i = x i + (b - A *ᵥ y) i / A i i := by simp [step, yi]
        rw [lhs, ← e]
        simp [hi]
      · have ne : j.val ≠ m := fun e => hj (Fin.ext e)
        have : j.val < m + 1 ↔ j.val < m := by omega
        simp [step, hj, hy, this]
  have := inv n le_rfl
  rw [List.take_of_length_le (by simp)] at this
  rw [this]
  ext j
  simp

/-- `f` never grows, and if it does not fall in any step then nothing is changed and all the
equations hold for `x`. -/
lemma fold_descends (hs : A.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (b : Fin n → ℝ)
    (l : List (Fin n)) (x : Fin n → ℝ) : f A b (l.foldl (step A b) x) ≤ f A b x ∧
      (f A b (l.foldl (step A b) x) = f A b x → ∀ i ∈ l, (b - A *ᵥ x) i = 0) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    have ha := diag_pos hp i
    obtain ⟨h1, h2⟩ := ih (step A b x i)
    have e := f_step hs hp b x i
    have nn : 0 ≤ (b - A *ᵥ x) i ^ 2 / (2 * A i i) := by positivity
    rw [List.foldl_cons]
    refine ⟨by linarith, fun h => ?_⟩
    have z : (b - A *ᵥ x) i ^ 2 / (2 * A i i) = 0 := by linarith
    have r0 : (b - A *ᵥ x) i = 0 := by
      rcases div_eq_zero_iff.mp z with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
      · linarith
    have same : step A b x i = x := by rw [step, r0]; simp
    rw [same] at h2 h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact r0
    · exact h2 h j hj

/-- `f(x) - f(x_*) = ½ |x - x_*|_A²`. -/
lemma f_sub (hs : A.IsSymm) {b p : Fin n → ℝ} (hx : A *ᵥ p = b) (x : Fin n → ℝ) :
    f A b x - f A b p = 1 / 2 * Q A (x - p) := by
  have h1 : b ⬝ᵥ x = p ⬝ᵥ A *ᵥ x := by rw [← hx, dotProduct_comm, symm_dot hs]
  have h2 : b ⬝ᵥ p = p ⬝ᵥ A *ᵥ p := by rw [← hx, dotProduct_comm]
  have h3 := symm_dot hs x p
  simp only [f, Q, mulVec_sub, sub_dotProduct, dotProduct_sub, h1, h2, h3]
  ring

/-- Step 2: a round lowers the length of the error, unless there is no error. -/
lemma round_lowers (hs : A.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) {b p : Fin n → ℝ}
    (hx : A *ᵥ p = b) (hu : ∀ y, A *ᵥ y = b → y = p) {x x' : Fin n → ℝ}
    (h : IsSeidel A b x x') (ne : x ≠ p) : Q A (x' - p) < Q A (x - p) := by
  have hA i := (diag_pos hp i).ne'
  obtain ⟨le, eq⟩ := fold_descends hs hp b (List.finRange n) x
  rw [round_steps hA b x x' h] at le eq
  have lt : f A b x' < f A b x := by
    refine lt_of_le_of_ne le fun e => ne (hu x ?_)
    ext i
    have := eq e i (List.mem_finRange i)
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this.symm
  have e1 := f_sub hs hx x
  have e2 := f_sub hs hx x'
  linarith

lemma Q_smul (t : ℝ) (v : Fin n → ℝ) : Q A (t • v) = t ^ 2 * Q A v := by
  simp only [Q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma continuous_Q : Continuous (Q A) := by
  unfold Q
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-- `|v|_A` controls the entries of `v`. -/
lemma lower (hn : 1 ≤ n) (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) :
    ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ Q A v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (continuous_Q (A := A)).continuousOn
  have hw1 : ‖w‖ = 1 := by simpa using hw
  refine ⟨Q A w, hp w fun h => by simp [h] at hw1, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, Q]
  have nv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have := hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 by
    simp [norm_smul, inv_mul_cancel₀ nv])
  change Q A w ≤ Q A (‖v‖⁻¹ • v) at this
  rw [Q_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
  exact this

/-- Step 3, first half: a fixed factor `q < 1`, by a greatest value on `|v|_A = 1`. -/
lemma factor (hn : 1 ≤ n) (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ v, v ≠ 0 → Q A (G *ᵥ v) < Q A v) :
    ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ v, Q A (G *ᵥ v) ≤ q * Q A v := by
  obtain ⟨m, m0, hm⟩ := lower hn hp
  have nn (v : Fin n → ℝ) : 0 ≤ Q A v := (by positivity : 0 ≤ m * ‖v‖ ^ 2).trans (hm v)
  have unit {v : Fin n → ℝ} (hv : v ≠ 0) : Q A ((√(Q A v))⁻¹ • v) = 1 := by
    rw [Q_smul, inv_pow, Real.sq_sqrt (nn v)]
    exact inv_mul_cancel₀ (hp v hv).ne'
  have closed : IsClosed {v | Q A v = 1} := isClosed_eq continuous_Q continuous_const
  have bounded : Bornology.IsBounded {v | Q A v = 1} := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := √(1 / m))).subset fun v hv => ?_
    have := hm v
    rw [show Q A v = 1 from hv] at this
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' m0).mpr this)
  have e0 : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℝ) ≠ 0 := by simp
  obtain ⟨w, hw, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded closed bounded).exists_isMaxOn
    ⟨_, unit e0⟩ ((continuous_Q (A := A)).comp
      (continuous_const.matrix_mulVec continuous_id : Continuous fun v => G *ᵥ v)).continuousOn
  have hw1 : Q A w = 1 := hw
  have w0 : w ≠ 0 := fun h => by simp [h, Q] at hw1
  refine ⟨Q A (G *ᵥ w), nn _, hw1 ▸ hG w w0, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, Q]
  have := hmax (unit hv)
  change Q A (G *ᵥ _) ≤ Q A (G *ᵥ w) at this
  rw [mulVec_smul, Q_smul, inv_pow, Real.sq_sqrt (nn v), ← div_eq_inv_mul,
    div_le_iff₀ (show 0 < Q A v from hp v hv)] at this
  exact this

/-- A matrix with `⟨x, Ax⟩ > 0` for `x ≠ 0` is invertible. -/
lemma isUnit_of_pos (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) : IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  have := hp v hv
  simp [h0] at this

/-- lin.numeric.gauss-seidel.proof: part (a), a round is `n` steps along the axes, and the
method converges to the only solution. -/
theorem gaussSeidel (hn : 1 ≤ n) (hs : A.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x)
    (b : Fin n → ℝ) :
    (∀ (x : Fin n → ℝ) (i : Fin n),
      (∀ t : ℝ, (∀ s : ℝ, f A b (x + t • Pi.single i 1) ≤ f A b (x + s • Pi.single i 1)) ↔
        t = (b - A *ᵥ x) i / A i i) ∧
      (A *ᵥ step A b x i) i = b i ∧
      f A b (step A b x i) = f A b x - (b - A *ᵥ x) i ^ 2 / (2 * A i i)) ∧
    (∀ x x', IsSeidel A b x x' ↔ x' = (List.finRange n).foldl (step A b) x) ∧
    ∃ p, A *ᵥ p = b ∧ (∀ y, A *ᵥ y = b → y = p) ∧
      ∀ x : ℕ → Fin n → ℝ, (∀ k, IsSeidel A b (x k) (x (k + 1))) → Tendsto x atTop (𝓝 p) := by
  have hA i := (diag_pos hp i).ne'
  refine ⟨partA hs hp b, fun x x' => ⟨fun h => (round_steps hA b x x' h).symm, fun h => ?_⟩, ?_⟩
  · have r := (isSeidel_iff hA b x _).mpr rfl
    rwa [h, round_steps hA b x _ r]
  have hd := (isUnit_iff_isUnit_det A).mp (isUnit_of_pos hp)
  have sol : A *ᵥ (A⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have uniq (y : Fin n → ℝ) (hy : A *ᵥ y = b) : y = A⁻¹ *ᵥ b := by
    rw [← hy, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
  refine ⟨_, sol, uniq, fun x hx => ?_⟩
  set p := A⁻¹ *ᵥ b
  -- a round changes the error `v` into `G v`
  have fix : p = seidelG A *ᵥ p + (seidelM A)⁻¹ *ᵥ b :=
    (isSeidel_iff hA b p p).mp ((seidel_fixed_iff hA b p).mpr sol)
  have err {y y' : Fin n → ℝ} (h : IsSeidel A b y y') : y' - p = seidelG A *ᵥ (y - p) := by
    rw [(isSeidel_iff hA b y y').mp h]
    conv_lhs => rw [fix]
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]
  obtain ⟨q, q0, q1, hq⟩ := factor hn hp (seidelG A) fun v hv => by
    have r := (isSeidel_iff hA b (v + p) _).mpr rfl
    have := round_lowers hs hp sol uniq r (by simpa using hv)
    rwa [err r, add_sub_cancel_right] at this
  have bound (k : ℕ) : Q A (x k - p) ≤ q ^ k * Q A (x 0 - p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [err (hx k), pow_succ', mul_assoc]
      exact (hq _).trans (mul_le_mul_of_nonneg_left ih q0)
  obtain ⟨m, m0, hm⟩ := lower hn hp
  have lim : Tendsto (fun k => √(q ^ k * Q A (x 0 - p) / m)) atTop (𝓝 0) := by
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const
      (Q A (x 0 - p))).div_const m).sqrt
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) lim
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' m0).mpr ((hm _).trans (bound k)))

end Arche.Lessons.Next.C4Numeric.GaussSeidel
