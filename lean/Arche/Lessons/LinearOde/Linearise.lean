import Arche.Lessons.LinearOde.Lyapunov
import Arche.Lessons.LinearOde.Shared
import Arche.Lessons.Contractions.Picard

/-!
Stability near an equilibrium from the linear approximation: solutions that start near the resting
point can be continued for ever and approach it exponentially.
-/

open Set Metric Filter Topology
noncomputable section
namespace Arche.Lessons.LinearOde.Linearise
open Stability Mechanics.Solutions Lyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {U : Set E} {ε : ℝ}

/-- Step 2, the theorem of Picard and Lindelöf near `0`: there is one `h > 0` such that a solution
starts at each point with `|q| ≤ ε` and exists for the time `h`. -/
theorem continue_by (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (ε0 : 0 < ε)
    (sub : closedBall (0 : E) (2 * ε) ⊆ U) :
    ∃ h > 0, ∀ q : E, ‖q‖ ≤ ε → ∃ w, w 0 = q ∧ Sol f U h w := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have cK := isCompact_closedBall (0 : E) (2 * ε)
  obtain ⟨L, hL⟩ := cK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono sub)
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn (hf.continuousOn.mono sub)
  have lip : LipschitzOnWith L.toNNReal f (closedBall (0 : E) (2 * ε)) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (sub hx)))
      (fun x hx => (hL x hx).trans (Real.le_coe_toNNReal L))
  have M0 : 0 < |B| + 1 := by positivity
  refine ⟨min 1 (ε / (|B| + 1)), lt_min one_pos (by positivity), fun q hq => ?_⟩
  have ball : closedBall q ε ⊆ closedBall (0 : E) (2 * ε) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  obtain ⟨w, ⟨mw, w0, dw⟩, -⟩ := Contractions.Picard.picard (a := 0) (c := 1) (r := ε)
    (M := |B| + 1) (L := L.toNNReal) q one_pos ε0 M0 L.toNNReal.2 (F := fun s => f s.2)
    ((hf.continuousOn.mono (ball.trans sub)).comp continuousOn_snd fun _ hs => hs.2)
    (fun _ _ z hz => (hB z (ball hz)).trans ((le_abs_self B).trans (by linarith)))
    (fun _ _ z hz v hv => by
      simpa [dist_eq_norm] using lip.dist_le_mul z (ball hz) v (ball hv))
  rw [zero_add] at mw dw
  exact ⟨w, w0, fun s hs => ⟨sub (ball (mw hs)), dw s hs⟩⟩

/-- Step 2, the continuation: if all solutions from `q` keep `|x| ≤ ε`, one exists on `[0, ∞)`. -/
theorem exists_forever (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (ε0 : 0 < ε)
    (sub : closedBall (0 : E) (2 * ε) ⊆ U) {q : E} (hq : ‖q‖ ≤ ε)
    (stay : ∀ τ z, z 0 = q → Sol f U τ z → ∀ t ∈ Icc 0 τ, ‖z t‖ ≤ ε) :
    ∃ x : ℝ → E, x 0 = q ∧
      ∀ t ∈ Ici (0 : ℝ), x t ∈ U ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t := by
  obtain ⟨h, h0, step⟩ := continue_by hU hf ε0 sub
  have grow : ∀ k : ℕ, ∃ z, z 0 = q ∧ Sol f U ((k + 1 : ℕ) * h) z := by
    intro k
    induction k with
    | zero =>
      obtain ⟨w, w0, hw⟩ := step q hq
      exact ⟨w, w0, by simpa using hw⟩
    | succ k ih =>
      obtain ⟨z, z0, hz⟩ := ih
      have pos : 0 ≤ ((k + 1 : ℕ) : ℝ) * h := by positivity
      obtain ⟨w, w0, hw⟩ := step _ (stay _ z z0 hz _ ⟨pos, le_rfl⟩)
      obtain ⟨v, v0, hv⟩ := glue pos h0.le hz hw w0
      refine ⟨v, v0.trans z0, ?_⟩
      rwa [Nat.cast_succ (k + 1), add_mul, one_mul]
  have all : ∀ n : ℕ, ∃ z, z 0 = q ∧ Sol f U n z := by
    intro n
    obtain ⟨k, hk⟩ := exists_nat_ge (n / h)
    obtain ⟨z, z0, hz⟩ := grow k
    refine ⟨z, z0, hz.mono (((div_le_iff₀ h0).mp hk).trans ?_)⟩
    gcongr
    exact k.le_succ
  choose z z0 hz using all
  obtain ⟨x, eq, hx⟩ := Shared.half_line (F := fun _ => f) (fun n t ht => (hz n t ht).2)
    fun m n mn => unique hU hf (hz m) ((hz n).mono (Nat.cast_le.mpr mn)) ((z0 n).trans (z0 m).symm)
  refine ⟨x, (eq 0 ⟨le_rfl, Nat.cast_nonneg _⟩).trans (z0 0), fun t ht => ⟨?_, hx t ht⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  rw [eq n ⟨ht, hn⟩]
  exact (hz n t ⟨ht, hn⟩).1

/-- `x` is a solution of `x' = f(x)` on the interval `J`, with values in `U`. -/
def Solves (f : E → E) (U : Set E) (J : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ J, x t ∈ U ∧ HasDerivWithinAt x (f (x t)) J t

omit [FiniteDimensional ℝ E] in
lemma Solves.sol {J : Set ℝ} {x : ℝ → E} (h : Solves f U J x) (hJ : J.OrdConnected)
    (h0 : 0 ∈ J) {t : ℝ} (ht : t ∈ J) : Sol f U t x := fun s hs =>
  have sub : Icc 0 t ⊆ J := hJ.out h0 ht
  ⟨(h s (sub hs)).1, (h s (sub hs)).2.mono sub⟩

/-- The three steps together, for a linear approximation `a` that has a quadratic form as in
ana.ode.stability. -/
theorem from_form {a p : E →L[ℝ] E} (F : Form a p) (hU : IsOpen U) (zU : (0 : E) ∈ U)
    (hf : ContDiffOn ℝ 1 f U) (f0 : f 0 = 0) (hfa : HasFDerivAt f a 0) :
    ∃ δ > 0, ∃ C > 0, ∃ β > 0,
      (∀ q : E, ‖q‖ ≤ δ → ∃ x, x 0 = q ∧ Solves f U (Ici 0) x) ∧
      ∀ (J : Set ℝ) (y : ℝ → E), J.OrdConnected → 0 ∈ J → Solves f U J y → ‖y 0‖ ≤ δ →
        (∀ t ∈ J, 0 ≤ t → ‖y t‖ ≤ C * Real.exp (-(β * t)) * ‖y 0‖) ∧
        ∃ x, Solves f U (Ici 0) x ∧ EqOn x y (J ∩ Ici 0) := by
  obtain ⟨c₁, c₁0, c₂, c₂0, bd⟩ := F.bounds
  -- `ε` from step 1, so small that the ball of radius `2ε` lies in `U`
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff_ball.mp
    ((F.decreases hfa f0).and (hU.mem_nhds zU))
  let ε := ρ / 4
  have ε0 : 0 < ε := by positivity
  have inside : ∀ x : E, ‖x‖ ≤ 2 * ε → x ∈ ball (0 : E) ρ := fun x hx => by
    rw [mem_ball_zero_iff]
    simp only [ε] at hx
    linarith
  have sub : closedBall (0 : E) (2 * ε) ⊆ U := fun x hx =>
    (hρ x (inside x (mem_closedBall_zero_iff.mp hx))).2
  have dec : ∀ x : E, ‖x‖ ≤ ε → 2 * inner ℝ (f x) (p x) ≤ -(1 / 2) * ‖x‖ ^ 2 := fun x hx =>
    (hρ x (inside x (by linarith))).1
  let δ := min ε (Real.sqrt (c₁ / c₂) * ε / 2)
  have δ0 : 0 < δ := by positivity
  have start : ∀ q : E, ‖q‖ ≤ δ → c₂ * ‖q‖ ^ 2 < c₁ * ε ^ 2 := by
    intro q hq
    have h1 : ‖q‖ ^ 2 ≤ (Real.sqrt (c₁ / c₂) * ε / 2) ^ 2 := by
      gcongr
      exact hq.trans (min_le_right _ _)
    have h2 : (Real.sqrt (c₁ / c₂) * ε / 2) ^ 2 = c₁ / c₂ * ε ^ 2 / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have h3 : c₂ * (c₁ / c₂ * ε ^ 2 / 4) = c₁ * ε ^ 2 / 4 := by field_simp
    have h4 : 0 < c₁ * ε ^ 2 := by positivity
    calc _ ≤ c₂ * (c₁ / c₂ * ε ^ 2 / 4) := by rw [← h2]; gcongr
      _ < _ := by rw [h3]; linarith
  have forever : ∀ q : E, ‖q‖ ≤ δ → ∃ x, x 0 = q ∧ Solves f U (Ici 0) x := fun q hq =>
    exists_forever hU hf ε0 sub (hq.trans (min_le_left _ _)) fun τ z z0 hz t ht =>
      (F.stays c₁0 ε0 bd dec hz (by rw [z0]; exact start q hq) t ht).le
  refine ⟨δ, δ0, Real.sqrt (c₂ / c₁), by positivity, 1 / (4 * c₂), by positivity, forever, ?_⟩
  intro J y hJ h0 hy small
  constructor
  · intro t ht t0
    have s := hy.sol hJ h0 ht
    have near := F.stays c₁0 ε0 bd dec s (start _ small)
    have v := F.speed c₂0 bd dec s (fun r hr => (near r hr).le) t ⟨t0, le_rfl⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have e : Real.exp (-(1 / (4 * c₂) * t)) ^ 2 = Real.exp (-(t / (2 * c₂))) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), e]
    calc ‖y t‖ ^ 2 = c₁ * ‖y t‖ ^ 2 / c₁ := by field_simp
      _ ≤ c₂ * Real.exp (-(t / (2 * c₂))) * ‖y 0‖ ^ 2 / c₁ := by gcongr
      _ = _ := by ring
  · obtain ⟨x, x0, hx⟩ := forever _ small
    exact ⟨x, hx, fun t ht => unique hU hf (hy.sol hJ h0 ht.1)
      (hx.sol ordConnected_Ici (mem_Ici.mpr le_rfl) ht.2) x0 t ⟨ht.2, le_rfl⟩⟩

/-- The matrix of the partial derivatives of `f` at `0`. -/
def jacobian {n : ℕ} (f : Space n → Space n) : RM n :=
  Matrix.of fun i j => fderiv ℝ f 0 (EuclideanSpace.single j 1) i

/-- ana.ode.linearise.proof. Let `f` be continuously differentiable on the open set `U ∋ 0` of `ℝⁿ`
with `f(0) = 0`, and let all complex eigenvalues of `A = Df(0)` have negative real parts. There are
`δ, C, β > 0` such that a solution on `[0, ∞)` starts at each point with `|q| ≤ δ`, and such that
each solution on an interval `J ∋ 0` with `|y(0)| ≤ δ` satisfies the inequality and is continued by
a solution on `[0, ∞)`. All solutions have their values in `U`. -/
theorem linearise {n : ℕ} {U : Set (Space n)} (hU : IsOpen U) (zU : (0 : Space n) ∈ U)
    {f : Space n → Space n} (hf : ContDiffOn ℝ 1 f U) (f0 : f 0 = 0)
    (hA : Negative (complex (jacobian f))) :
    ∃ δ > 0, ∃ C > 0, ∃ β > 0,
      (∀ q : Space n, ‖q‖ ≤ δ → ∃ x, x 0 = q ∧ Solves f U (Ici 0) x) ∧
      ∀ (J : Set ℝ) (y : ℝ → Space n), J.OrdConnected → 0 ∈ J → Solves f U J y → ‖y 0‖ ≤ δ →
        (∀ t ∈ J, 0 ≤ t → ‖y t‖ ≤ C * Real.exp (-(β * t)) * ‖y 0‖) ∧
        ∃ x, Solves f U (Ici 0) x ∧ EqOn x y (J ∩ Ici 0) :=
  from_form (exists_form (a := fderiv ℝ f 0) hA) hU zU hf f0
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds zU)).hasFDerivAt

end Arche.Lessons.LinearOde.Linearise
