import Arche.Lessons.Pde.PoissonBall
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Auxiliary lemmas: Dirichlet's problem in any ball, and the fundamental singularity

* `harmIff`: on an open set `Harm U u` is the same as Mathlib's `HarmonicOnNhd u U`.
* `harmAffine`, `harmIsometry`: translation, scaling and linear isometries keep harmonic functions.
* `dirichlet`: the solution of Dirichlet's problem in the ball with centre `a` and radius `R`,
  from the unit ball by translation and scaling, with uniqueness.
* `sing`: the function `ln (1/|x|)` for `n = 2` and `|x|^(2-n)` otherwise; harmonic for `x ≠ 0`.
-/

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.Ball
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue
variable {n : ℕ} {U : Set (E n)} {u v : E n → ℝ} {a : E n} {R : ℝ}

/-- The sum of the pure second derivatives is Mathlib's Laplace operator. -/
lemma sumLap {x : E n} (h : ContDiffAt ℝ 2 u x) : ∑ i, D (D u i) i x = Δ u x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PoissonBall.applyTwo h, iteratedFDeriv_two_apply]
  simp

lemma harmIff (op : IsOpen U) : Harm U u ↔ HarmonicOnNhd u U := by
  constructor
  · intro h x hx
    refine ⟨(h x hx).1, ?_⟩
    filter_upwards [op.mem_nhds hx] with y hy
    rw [← sumLap (h y hy).1]
    exact (h y hy).2
  · intro h x hx
    exact ⟨(h x hx).1, (sumLap (h x hx).1).trans (h x hx).2.self_of_nhds⟩

lemma harmCongr (op : IsOpen U) (h : Harm U u) (eq : EqOn v u U) : Harm U v := by
  rw [harmIff op] at h ⊢
  exact fun x hx => (harmonicAt_congr_nhds (eq.eventuallyEq_of_mem (op.mem_nhds hx))).mpr (h x hx)

lemma harmNeg (op : IsOpen U) (h : Harm U u) : Harm U (fun x => -u x) :=
  (harmIff op).mpr ((harmIff op).mp h).neg

lemma harmMul (op : IsOpen U) (h : Harm U u) (c : ℝ) : Harm U (fun x => c * u x) :=
  (harmIff op).mpr (((harmIff op).mp h).const_smul (c := c))

lemma harmConst (c : ℝ) : Harm U (fun _ => c) := by
  intro x _
  refine ⟨contDiffAt_const, ?_⟩
  have : ∀ i, D (fun _ : E n => c) i = fun _ => 0 := fun i => by ext y; simp [D]
  simp only [this]
  simp [D]

lemma harmMono {V : Set (E n)} (h : Harm U u) (sub : V ⊆ U) : Harm V u := fun x hx => h x (sub hx)

lemma harmAffine (op : IsOpen U) (h : Harm U u) (c : E n) {t : ℝ} (ht : t ≠ 0) :
    Harm ((fun y => c + t • y) ⁻¹' U) (fun y => u (c + t • y)) :=
  (harmIff (op.preimage (by fun_prop))).mpr
    ((TauCeti.harmonicOnNhd_comp_const_add_smul_iff c ht).mpr ((harmIff op).mp h))

lemma harmIsometry (op : IsOpen U) (h : Harm U u) (l : E n ≃ₗᵢ[ℝ] E n) :
    Harm (l ⁻¹' U) (fun y => u (l y)) :=
  (harmIff (op.preimage l.continuous)).mpr
    ((TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff l).mpr ((harmIff op).mp h))

/-- Two solutions with the same values on the sphere are equal. -/
lemma ballUnique (hn : 2 ≤ n) (pR : 0 < R) (cu : ContinuousOn u (closedBall a R))
    (cv : ContinuousOn v (closedBall a R)) (hu : Harm (ball a R) u) (hv : Harm (ball a R) v)
    (eq : EqOn u v (sphere a R)) : EqOn u v (closedBall a R) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have uniq := (Maximum.uniqueness (U := ball a R) isOpen_ball isBounded_ball
    ⟨a, mem_ball_self pR⟩).1
  rw [closure_ball a pR.ne', frontier_ball a pR.ne'] at uniq
  exact uniq u v cu cv hu hv eq

/-- Dirichlet's problem in the ball with centre `a` and radius `R`. -/
theorem dirichlet (hn : 2 ≤ n) (a : E n) (pR : 0 < R) {g : E n → ℝ}
    (cg : ContinuousOn g (sphere a R)) :
    ∃ w : E n → ℝ, ContinuousOn w (closedBall a R) ∧ Harm (ball a R) w ∧ EqOn w g (sphere a R) ∧
      ∀ v, ContinuousOn v (closedBall a R) → Harm (ball a R) v → EqOn v g (sphere a R) →
        EqOn v w (closedBall a R) := by
  let T := fun y : E n => a + R • y
  have onS (θ : S n) : T θ.val ∈ sphere a R := by
    simp [T, norm_smul, abs_of_pos pR]
  have cT : Continuous T := by unfold T; fun_prop
  obtain ⟨f, cf, hf, bf, _, _⟩ := PoissonBall.poisson hn (fun θ : S n => g (T θ.val))
    (cg.comp_continuous (cT.comp continuous_subtypeVal) onS)
  let P := fun x : E n => -(R⁻¹ • a) + R⁻¹ • x
  have cP : Continuous P := by unfold P; fun_prop
  have nP (x : E n) : ‖P x‖ = R⁻¹ * dist x a := by
    have : P x = R⁻¹ • (x - a) := by simp only [P, smul_sub]; abel
    rw [this, norm_smul, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pR)]
  have TP (x : E n) : T (P x) = x := by
    simp [T, P, smul_inv_smul₀ pR.ne']
  have inB : P ⁻¹' B n = ball a R := by
    ext x
    simp only [mem_preimage, B, mem_ball, dist_zero_right, nP]
    rw [inv_mul_lt_iff₀ pR, mul_one]
  have cw : ContinuousOn (fun x => f (P x)) (closedBall a R) := by
    refine cf.comp cP.continuousOn fun x hx => ?_
    rw [mem_closedBall, dist_zero_right, nP, inv_mul_le_iff₀ pR, mul_one]
    exact hx
  have hw : Harm (ball a R) (fun x => f (P x)) := by
    have := harmAffine isOpen_ball hf (-(R⁻¹ • a)) (inv_ne_zero pR.ne')
    change Harm (P ⁻¹' B n) _ at this
    rwa [inB] at this
  have bw : EqOn (fun x => f (P x)) g (sphere a R) := by
    intro x hx
    have m : P x ∈ S n := by
      rw [S, mem_sphere, dist_zero_right, nP, show dist x a = R from hx, inv_mul_cancel₀ pR.ne']
    exact (bf ⟨P x, m⟩).trans (congrArg g (TP x))
  exact ⟨_, cw, hw, bw, fun v cv hv bv =>
    ballUnique hn pR cv cw hv hw (bv.trans bw.symm)⟩

/-- The fundamental singularity, with its normalisation as in the text. -/
def sing (n : ℕ) (x : E n) : ℝ :=
  if n = 2 then Real.log (1 / ‖x‖) else ‖x‖ ^ (2 - (n : ℤ))

lemma singHarm : Harm {(0 : E n)}ᶜ (sing n) := by
  have hp : Harm {(0 : E n)}ᶜ (PoissonBall.pot 0) := fun x hx =>
    ⟨(PoissonBall.potSmooth hx).of_le (by decide), PoissonBall.lapPot hx⟩
  have op : IsOpen {(0 : E n)}ᶜ := isOpen_compl_singleton
  by_cases h : n = 2
  · refine harmCongr op (harmMul op hp (-(1 / 2))) fun x _ => ?_
    have z : PoissonBall.p n + 1 = 0 := by simp [PoissonBall.p, h]
    simp only [sing, h, ite_true, PoissonBall.pot]
    rw [ite_eq_left (by subst h; exact z), sub_zero, Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  · have z : PoissonBall.p n + 1 ≠ 0 := by
      intro e
      apply h
      have : (n : ℝ) = 2 := by unfold PoissonBall.p at e; linarith
      exact_mod_cast this
    refine harmCongr op (harmMul op hp (PoissonBall.p n + 1)) fun x _ => ?_
    simp only [sing, h, ite_false, PoissonBall.pot]
    rw [ite_eq_right z, sub_zero, mul_div_cancel₀ _ z, ← Real.rpow_natCast_mul (norm_nonneg _),
      ← Real.rpow_intCast]
    congr 1
    unfold PoissonBall.p
    push_cast; ring

lemma singTop (hn : 2 ≤ n) : Tendsto (sing n) (𝓝[≠] 0) atTop := by
  have r : Tendsto (fun x : E n => ‖x‖⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  by_cases h : n = 2
  · have : sing n = fun x : E n => Real.log ‖x‖⁻¹ := by ext x; simp [sing, h]
    rw [this]
    exact Real.tendsto_log_atTop.comp r
  · have : sing n = fun x : E n => ‖x‖⁻¹ ^ (n - 2) := by
      ext x
      rw [sing, ite_eq_right h, inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    rw [this]
    exact (tendsto_pow_atTop (by omega)).comp r

end Arche.Lessons.Potential.Ball
