import Mathlib
import Arche.Lessons.Conformal.Injective
import Arche.Lessons.SmallDivisors.Shared

/-! Steps 1, 2 and 3 of ana.conformal.siegel.proof: the small divisors, the linear equation and
one correction. -/

open Set Metric Filter Topology Function
noncomputable section
namespace Arche.Lessons.SmallDivisors.Newton

/-- The condition of the theorem for given constants. -/
def Bounded (α κ : ℝ) (τ : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, κ / (q : ℝ) ^ τ ≤ |q * α - p|

/-- The number `e^{2πiα}`. -/
def rot (α : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)

lemma normRot (α : ℝ) : ‖rot α‖ = 1 := Shared.normRotation α

variable {α κ : ℝ} {τ : ℕ}

/-- Step 1. The small divisors are bounded from below. -/
lemma divisor (hκ : 0 < κ) (D : Bounded α κ τ) {k : ℕ} (hk : 2 ≤ k) :
    4 * κ / (k : ℝ) ^ τ ≤ ‖rot α ^ k - rot α‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  let x : ℝ := q * α - round (q * α)
  have near : |x| ≤ 1 / 2 := abs_sub_round _
  have low : κ / (q : ℝ) ^ τ ≤ |x| := D q (by omega) _
  have e : rot α ^ q = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    have s : (q : ℂ) * (2 * Real.pi * Complex.I * α) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) +
        (round (q * α) : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [x]; push_cast; ring
    rw [rot, ← Complex.exp_natCast_mul, s, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  have n1 : ‖rot α ^ (q + 1) - rot α‖ = 2 * Real.sin (Real.pi * |x|) := by
    have f : rot α ^ (q + 1) - rot α = (rot α ^ q - 1) * rot α := by ring
    rw [f, norm_mul, normRot, mul_one, e, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * x / 2 = Real.pi * x by ring, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two, Real.abs_sin_eq_sin_abs_of_abs_le_pi, abs_mul, abs_of_pos Real.pi_pos]
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have s := Real.mul_le_sin (x := Real.pi * |x|) (by positivity) (by nlinarith [Real.pi_pos])
  have s' : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp
  rw [s'] at s
  have q0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have big : 4 * κ / ((q + 1 : ℕ) : ℝ) ^ τ ≤ 4 * κ / (q : ℝ) ^ τ := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact pow_le_pow_left₀ q0.le (by push_cast; linarith) _
  rw [n1]
  calc _ ≤ _ := big
    _ = 4 * (κ / (q : ℝ) ^ τ) := by ring
    _ ≤ _ := by linarith

/-- The greatest value of `t^τ e^{-ηt/2}`. -/
lemma greatest (hτ : 1 ≤ τ) {η t : ℝ} (hη : 0 < η) (ht : 0 ≤ t) :
    t ^ τ * Real.exp (-(η * t / 2)) ≤ (2 * τ / (Real.exp 1 * η)) ^ τ := by
  have T : (0 : ℝ) < τ := by exact_mod_cast hτ
  have a : η * t / (2 * τ) ≤ Real.exp (η * t / (2 * τ) - 1) := by
    have := Real.add_one_le_exp (η * t / (2 * τ) - 1); linarith
  have b : t ≤ 2 * τ / η * Real.exp (η * t / (2 * τ) - 1) := by
    calc t = 2 * τ / η * (η * t / (2 * τ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
  calc t ^ τ * Real.exp (-(η * t / 2))
      ≤ (2 * τ / η * Real.exp (η * t / (2 * τ) - 1)) ^ τ * Real.exp (-(η * t / 2)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht b _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      have : (τ : ℝ) * (η * t / (2 * τ) - 1) + -(η * t / 2) = (τ : ℝ) * (-1) := by
        field_simp; ring
      rw [this, Real.exp_natCast_mul, ← mul_pow, Real.exp_neg]
      congr 1; field_simp

lemma sumCongr {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {a b : ℕ → E} {s : E}
    (h : HasSum a s) (e : ∀ k, a k = b k) : HasSum b s := (funext e : a = b) ▸ h

/-- What step 2 establishes for the constant `C`. -/
def Solves (l : ℂ) (τ : ℕ) (C : ℝ) : Prop :=
  ∀ (r ε : ℝ) (F : ℂ → ℂ), 1 / 2 ≤ r → r ≤ 1 → DifferentiableOn ℂ F (ball 0 r) → F 0 = 0 →
    deriv F 0 = 0 → (∀ z ∈ ball (0 : ℂ) r, ‖F z‖ ≤ ε) →
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 r) ∧ ψ 0 = 0 ∧ deriv ψ 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, ψ (l * z) - l * ψ z = F z) ∧
      ∀ η, 0 < η → η < r → ∀ z ∈ ball (0 : ℂ) (r - η), ‖ψ z‖ ≤ C * ε / η ^ (τ + 1)

/-- Cauchy's bound for the coefficients. -/
lemma coefficient {r ε : ℝ} {F : ℂ → ℂ} (hr : 0 < r) (d : DifferentiableOn ℂ F (ball 0 r))
    (b : ∀ z ∈ ball (0 : ℂ) r, ‖F z‖ ≤ ε) (k : ℕ) :
    ‖((k.factorial : ℂ))⁻¹ * iteratedDeriv k F 0‖ ≤ ε / r ^ k := by
  have lim : Tendsto (fun R : ℝ => ε / R ^ k) (𝓝[<] r) (𝓝 (ε / r ^ k)) := by
    have : ContinuousAt (fun R : ℝ => ε / R ^ k) r :=
      continuousAt_const.div (continuousAt_id.pow k) (pow_ne_zero k hr.ne')
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with R hR
  have sub : closedBall (0 : ℂ) R ⊆ ball 0 r := closedBall_subset_ball hR.2
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := F) k hR.1
    ((d.mono (closure_ball_subset_closedBall.trans sub)).diffContOnCl)
    (fun z hz => b z (sub (sphere_subset_closedBall hz)))
  have f0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ f0]
  exact this.trans (le_of_eq (by ring))

set_option maxHeartbeats 800000 in
/-- Step 2. The linear equation has a solution whose coefficients are divided by the small divisors. -/
lemma linear (hκ : 0 < κ) (hτ : 1 ≤ τ) (D : Bounded α κ τ) :
    ∃ C, 1 ≤ C ∧ Solves (rot α) τ C := by
  refine ⟨max 1 (1 / (4 * κ) * (2 * τ / Real.exp 1) ^ τ * 2), le_max_left _ _, ?_⟩
  intro r ε F hr hr1 d F0 F1 b
  have r0 : 0 < r := by linarith
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (b 0 (mem_ball_self r0))
  let l := rot α
  let a := fun k : ℕ => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k F 0
  let c := fun k : ℕ => a k / (l ^ k - l)
  have a0 : a 0 = 0 := by simp [a, F0]
  have a1 : a 1 = 0 := by simp [a, F1]
  have ser (z) (hz : z ∈ ball (0 : ℂ) r) : HasSum (fun k => a k * z ^ k) (F z) := by
    have := Complex.hasSum_taylorSeries_on_ball d hz
    refine sumCongr this fun k => ?_
    simp only [a, smul_eq_mul, sub_zero]; ring
  -- the coefficients of `ψ`
  have cb (k : ℕ) : ‖c k‖ ≤ ε / (4 * κ) * (k : ℝ) ^ τ / r ^ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have : c k = 0 := by interval_cases k <;> simp [c, a0, a1]
      rw [this, norm_zero]; positivity
    · have k0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have A := coefficient r0 d b k
      have B := divisor hκ D h
      have B0 : 0 < 4 * κ / (k : ℝ) ^ τ := by positivity
      rw [norm_div]
      calc _ ≤ (ε / r ^ k) / (4 * κ / (k : ℝ) ^ τ) :=
            div_le_div₀ (by positivity) A B0 B
        _ = _ := by field_simp
  have tb (k : ℕ) {z : ℂ} {s : ℝ} (hz : ‖z‖ ≤ s) :
      ‖c k * z ^ k‖ ≤ ε / (4 * κ) * ((k : ℝ) ^ τ * (s / r) ^ k) := by
    rw [norm_mul, norm_pow]
    calc _ ≤ ε / (4 * κ) * (k : ℝ) ^ τ / r ^ k * s ^ k :=
          mul_le_mul (cb k) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
      _ = _ := by rw [div_pow]; ring
  have sm {s : ℝ} (h0 : 0 ≤ s) (h : s < r) :
      Summable fun k : ℕ => ε / (4 * κ) * ((k : ℝ) ^ τ * (s / r) ^ k) := by
    apply Summable.mul_left
    apply summable_pow_mul_geometric_of_norm_lt_one
    rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one r0).mpr h
  have summ (z) (hz : z ∈ ball (0 : ℂ) r) : Summable fun k => c k * z ^ k :=
    Summable.of_norm_bounded (sm (norm_nonneg z) (by simpa using hz)) fun k => tb k le_rfl
  let ψ := fun z => ∑' k, c k * z ^ k
  have dt (k : ℕ) (U : Set ℂ) : DifferentiableOn ℂ (fun z => c k * z ^ k) U := by fun_prop
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨s, h1, h2⟩ := exists_between (show ‖z‖ < r by simpa using hz)
    have := Complex.differentiableOn_tsum_of_summable_norm (U := ball (0 : ℂ) s)
      (sm ((norm_nonneg z).trans h1.le) h2) (fun k => dt k _) isOpen_ball
      (fun k w hw => tb k (by simpa using (mem_ball.mp hw).le))
    exact (this.differentiableAt (isOpen_ball.mem_nhds (by simpa using h1))).differentiableWithinAt
  · simp only [ψ]
    rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
    simp [c, a0]
  · have h := Complex.hasSum_deriv_of_summable_norm (U := ball (0 : ℂ) (r / 2)) (z := 0)
      (sm (by positivity) (half_lt_self r0)) (fun k => dt k _) isOpen_ball
      (fun k w hw => tb k (by simpa using (mem_ball.mp hw).le)) (mem_ball_self (by positivity))
    refine h.unique ?_
    convert hasSum_zero with k
    rw [deriv_const_mul_field, deriv_pow_field]
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp [c, a0, a1]
    · rw [zero_pow (by omega)]; simp
  · intro z hz
    have hz' : l * z ∈ ball (0 : ℂ) r := by simpa [l, normRot] using hz
    refine HasSum.unique ?_ (ser z hz)
    have := (summ _ hz').hasSum.sub ((summ _ hz).hasSum.mul_left l)
    refine sumCongr this fun k => ?_
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp [c, a0, a1]
    · have ne : l ^ k - l ≠ 0 := by
        rw [← norm_pos_iff]
        have k0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        exact (by positivity : 0 < 4 * κ / (k : ℝ) ^ τ).trans_le (divisor hκ D h)
      simp only [c]
      rw [mul_pow]
      field_simp
  · intro η hη hηr z hz
    have hz1 : ‖z‖ < r - η := by simpa using hz
    set x := Real.exp (-(η / 2)) with hx
    have x0 : 0 < x := Real.exp_pos _
    have x1 : x < 1 := by
      rw [hx, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    set M := (2 * τ / (Real.exp 1 * η)) ^ τ with hM
    have M0 : 0 ≤ M := by positivity
    have ratio : ‖z‖ / r ≤ Real.exp (-η) := by
      have : ‖z‖ / r ≤ 1 - η := by
        rw [div_le_iff₀ r0]; nlinarith
      linarith [Real.add_one_le_exp (-η)]
    have term (k : ℕ) : ‖c k * z ^ k‖ ≤ ε / (4 * κ) * (M * x ^ k) := by
      refine (tb k le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc (k : ℝ) ^ τ * (‖z‖ / r) ^ k ≤ (k : ℝ) ^ τ * Real.exp (-η) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio _) (by positivity)
        _ = (k : ℝ) ^ τ * Real.exp (-(η * k / 2)) * x ^ k := by
            rw [hx, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ M * x ^ k := mul_le_mul_of_nonneg_right (greatest hτ hη (by positivity)) (by positivity)
    have geo : HasSum (fun k : ℕ => ε / (4 * κ) * (M * x ^ (k + 1)))
        (ε / (4 * κ) * (M * (x / (1 - x)))) := by
      refine (HasSum.mul_left _ ?_).mul_left _
      have := (hasSum_geometric_of_lt_one x0.le x1).mul_left x
      refine sumCongr this fun k => ?_
      rw [pow_succ']
    have start : ψ z = ∑' k, c (k + 1) * z ^ (k + 1) := by
      simp only [ψ]
      rw [(summ z (ball_subset_ball (by linarith) hz)).tsum_eq_zero_add]
      simp [c, a0]
    have B : ‖ψ z‖ ≤ ε / (4 * κ) * (M * (x / (1 - x))) := by
      rw [start]; exact tsum_of_norm_bounded geo fun k => term (k + 1)
    have sum : x / (1 - x) ≤ 2 / η := by
      rw [div_le_div_iff₀ (by linarith) hη]
      have p := Real.add_one_le_exp (η / 2)
      have : x * Real.exp (η / 2) = 1 := by rw [hx, ← Real.exp_add]; simp
      nlinarith
    have e : ε / (4 * κ) * (M * (2 / η)) =
        (1 / (4 * κ) * (2 * τ / Real.exp 1) ^ τ * 2) * ε / η ^ (τ + 1) := by
      rw [hM, show 2 * (τ : ℝ) / (Real.exp 1 * η) = 2 * τ / Real.exp 1 / η by field_simp,
        div_pow _ η, pow_succ]
      field_simp
    calc ‖ψ z‖ ≤ _ := B
      _ ≤ ε / (4 * κ) * (M * (2 / η)) := by gcongr
      _ = _ := e
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- `f` is holomorphic on the disc of radius `r`, has the fixed point `0` with the derivative `l`,
and differs from the rotation by at most `ε`. -/
structure Near (l : ℂ) (f : ℂ → ℂ) (r ε : ℝ) : Prop where
  hol : DifferentiableOn ℂ f (ball 0 r)
  zero : f 0 = 0
  der : deriv f 0 = l
  err : ∀ z ∈ ball (0 : ℂ) r, ‖f z - l * z‖ ≤ ε

set_option maxHeartbeats 800000 in
/-- Step 3. One correction. -/
lemma correct {l : ℂ} (hl : ‖l‖ = 1) {C : ℝ} (hC : 1 ≤ C) (S : Solves l τ C)
    {f : ℂ → ℂ} {r ε η : ℝ} (N : Near l f r ε) (hr1 : r ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 20)
    (hr : 1 / 2 ≤ r - 5 * η) (small : C * ε / η ^ (τ + 2) ≤ 1 / 4) :
    ∃ h g : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧
      MapsTo h (ball 0 (r - 5 * η)) (ball 0 r) ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧
      Near l g (r - 5 * η) (2 * C * ε ^ 2 / η ^ (τ + 2)) ∧
      MapsTo g (ball 0 (r - 5 * η)) (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) (r - 5 * η), f (h z) = h (g z) := by
  let F := fun z => f z - l * z
  have r0 : 0 < r := by linarith
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (N.err 0 (mem_ball_self r0))
  have dF : DifferentiableOn ℂ F (ball 0 r) := N.hol.sub (by fun_prop)
  have at0 {u : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (h : DifferentiableOn ℂ u (ball 0 s)) :
      DifferentiableAt ℂ u 0 := h.differentiableAt (ball_mem_nhds _ hs)
  have F1 : deriv F 0 = 0 := by
    have : HasDerivAt F (deriv f 0 - l * 1) 0 :=
      (at0 r0 N.hol).hasDerivAt.sub ((hasDerivAt_id' (0 : ℂ)).const_mul l)
    rw [this.deriv, N.der]; ring
  obtain ⟨ψ, dψ, ψ0, ψ1, lin, bd⟩ := S r ε F (by linarith) hr1 dF (by simp [F, N.zero]) F1 N.err
  set θ := C * ε / η ^ (τ + 2) with hθ
  have θ0 : 0 ≤ θ := by positivity
  have mem {z : ℂ} {s : ℝ} : z ∈ ball (0 : ℂ) s ↔ ‖z‖ < s := by simp
  have ψb (z) (hz : z ∈ ball (0 : ℂ) (r - η)) : ‖ψ z‖ ≤ θ * η := by
    refine (bd η hη (by linarith) z hz).trans (le_of_eq ?_)
    rw [hθ, pow_succ _ (τ + 1)]; field_simp
  have inner {R z : _} (hz : z ∈ ball (0 : ℂ) (R - η)) : closedBall z η ⊆ ball (0 : ℂ) R := by
    intro w hw
    rw [mem] at hz ⊢
    have : ‖w - z‖ ≤ η := by simpa [dist_eq_norm] using hw
    linarith [norm_sub_norm_le w z]
  -- the derivative of `ψ` is small, by Cauchy's formula
  have ψd (z) (hz : z ∈ ball (0 : ℂ) (r - 2 * η)) : ‖deriv ψ z‖ ≤ θ := by
    have sub : closedBall z η ⊆ ball (0 : ℂ) (r - η) := inner (by rw [mem] at hz ⊢; linarith)
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := ψ) hη
      ((dψ.mono ((closure_ball_subset_closedBall.trans sub).trans
        (ball_subset_ball (by linarith)))).diffContOnCl)
      (fun w hw => ψb w (sub (sphere_subset_closedBall hw)))
    exact this.trans (le_of_eq (by field_simp))
  have lip (x) (hx : x ∈ ball (0 : ℂ) (r - 2 * η)) (y) (hy : y ∈ ball (0 : ℂ) (r - 2 * η)) :
      ‖ψ y - ψ x‖ ≤ 1 / 4 * ‖y - x‖ :=
    (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le (fun z hz =>
      dψ.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz)))
      (fun z hz => (ψd z hz).trans small) hx hy
  let h := fun z => z + ψ z
  have dh : DifferentiableOn ℂ h (ball 0 r) := differentiableOn_id.add dψ
  let B := ball (0 : ℂ) (r - 2 * η)
  have hB : B ⊆ ball 0 r := ball_subset_ball (by linarith)
  have inj : InjOn h B := by
    intro x hx y hy e
    have e' : y - x = -(ψ y - ψ x) := by simp only [h] at e; linear_combination -e
    have := lip x hx y hy
    rw [← norm_neg (ψ y - ψ x), ← e'] at this
    have : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
  -- the contraction `z ↦ w - ψ z`
  have sur : ball (0 : ℂ) (r - 3 * η) ⊆ h '' B := by
    intro w hw
    rw [mem] at hw
    let K := closedBall (0 : ℂ) (r - 5 / 2 * η)
    have KB : K ⊆ B := closedBall_subset_ball (by linarith)
    let T := fun z => w - ψ z
    have m : MapsTo T K K := by
      intro z hz
      have := ψb z (ball_subset_ball (by linarith) (KB hz))
      have : ‖w - ψ z‖ ≤ ‖w‖ + ‖ψ z‖ := norm_sub_le _ _
      simp only [K, T, mem_closedBall, dist_zero_right]
      nlinarith
    have con : ContractingWith (1 / 4) (m.restrict T K K) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      have := lip y (KB y.2) x (KB x.2)
      simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, T, dist_eq_norm]
      rw [show w - ψ x - (w - ψ y) = -(ψ x - ψ y) by ring, norm_neg]
      simpa using this
    have K0 : (0 : ℂ) ∈ K := mem_closedBall_self (by linarith)
    obtain ⟨z, hz, e, -⟩ := con.exists_fixedPoint' (isCompact_closedBall _ _).isComplete m K0
      (edist_ne_top _ _)
    refine ⟨z, KB hz, ?_⟩
    have : w - ψ z = z := e
    simp only [h]; linear_combination -this
  have invHol := (Arche.Lessons.Conformal.Injective.injective isOpen_ball (dh.mono hB) inj).2.2
  let k := invFunOn h B
  have kB (w) (hw : w ∈ h '' B) : k w ∈ B := invFunOn_mem hw
  have hk (w) (hw : w ∈ h '' B) : h (k w) = w := invFunOn_eq hw
  have θη : θ * η ≤ η / 4 := by nlinarith
  have εθ : ε ≤ θ * η := by
    have p : η ^ (τ + 1) ≤ 1 := pow_le_one₀ hη.le (by linarith)
    have : θ * η = C * ε / η ^ (τ + 1) := by rw [hθ, pow_succ _ (τ + 1)]; field_simp
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left p ε0, mul_le_mul_of_nonneg_right hC ε0]
  let A := ball (0 : ℂ) (r - 5 * η)
  have A0 : (0 : ℂ) ∈ A := mem_ball_self (by linarith)
  have hA (z) (hz : z ∈ A) : ‖h z‖ < r - 5 * η + η / 4 := by
    have := ψb z (ball_subset_ball (by linarith) hz)
    have a : ‖h z‖ ≤ ‖z‖ + ‖ψ z‖ := norm_add_le _ _
    linarith [mem.mp hz]
  have hAr : MapsTo h A (ball 0 r) := fun z hz => mem.mpr (by linarith [hA z hz])
  have fhA (z) (hz : z ∈ A) : f (h z) ∈ h '' B := by
    apply sur
    rw [mem]
    have a := N.err _ (hAr hz)
    have b : ‖f (h z)‖ ≤ ‖f (h z) - l * h z‖ + ‖l * h z‖ := by
      simpa using norm_add_le (f (h z) - l * h z) (l * h z)
    rw [norm_mul, hl, one_mul] at b
    linarith [hA z hz]
  let g := fun z => k (f (h z))
  have gB : MapsTo g A B := fun z hz => kB _ (fhA z hz)
  have eq (z) (hz : z ∈ A) : f (h z) = h (g z) := (hk _ (fhA z hz)).symm
  have h0 : h 0 = 0 := by simp [h, ψ0]
  have h1 : HasDerivAt h 1 0 := by
    have := (hasDerivAt_id' (0 : ℂ)).add (at0 r0 dψ).hasDerivAt
    rw [ψ1, add_zero] at this; exact this
  have dg : DifferentiableOn ℂ g A :=
    invHol.comp (N.hol.comp (dh.mono (ball_subset_ball (by linarith))) hAr) fhA
  have B0 : (0 : ℂ) ∈ B := mem_ball_self (by linarith)
  have g0 : g 0 = 0 := inj (gB A0) B0 (by rw [← eq 0 A0, h0, N.zero])
  have g1 : deriv g 0 = l := by
    have a : HasDerivAt (fun z => h (g z)) (1 * deriv g 0) 0 := by
      have h1' : HasDerivAt h 1 (g 0) := by rw [g0]; exact h1
      exact h1'.comp 0 (at0 (by linarith) dg).hasDerivAt
    have b : HasDerivAt (fun z => f (h z)) (l * 1) 0 := by
      have f1 : HasDerivAt f l (h 0) := by
        rw [h0, ← N.der]; exact (at0 r0 N.hol).hasDerivAt
      exact f1.comp 0 h1
    have c := a.congr_of_eventuallyEq
      ((isOpen_ball.mem_nhds A0 : A ∈ 𝓝 (0 : ℂ)) |> fun m => by
        filter_upwards [m] with z hz using eq z hz)
    simpa using c.unique b
  refine ⟨h, g, dh, hAr, h0, h1.deriv, ⟨dg, g0, g1, ?_⟩, fun z hz => hB (gB hz), eq⟩
  -- the new error
  have Flip (x) (hx : x ∈ ball (0 : ℂ) (r - η)) (y) (hy : y ∈ ball (0 : ℂ) (r - η)) :
      ‖F y - F x‖ ≤ ε / η * ‖y - x‖ :=
    (convex_ball _ _).norm_image_sub_le_of_norm_deriv_le (fun z hz =>
      dF.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz)))
      (fun z hz => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hη
        ((dF.mono (closure_ball_subset_closedBall.trans (inner hz))).diffContOnCl)
        (fun w hw => N.err w (inner hz (sphere_subset_closedBall hw)))) hx hy
  intro z hz
  have zr : z ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hz
  have zη : z ∈ ball (0 : ℂ) (r - η) := ball_subset_ball (by linarith) hz
  have id1 : g z - l * z = (ψ (l * z) - ψ (g z)) + (F (h z) - F z) := by
    have a := eq z hz
    have b := lin z zr
    simp only [h, F] at a b ⊢
    linear_combination -a - b
  have lz : l * z ∈ B := mem.mpr (by rw [norm_mul, hl, one_mul]; linarith [mem.mp hz])
  have p1 := lip _ (gB hz) _ lz
  have p2 := Flip z zη (h z) (mem.mpr (by linarith [hA z hz]))
  have p3 : ε / η * ‖h z - z‖ ≤ θ * ε := by
    have : ‖h z - z‖ ≤ θ * η := by simpa [h] using ψb z zη
    calc _ ≤ ε / η * (θ * η) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  have p4 : ‖g z - l * z‖ ≤ 1 / 4 * ‖g z - l * z‖ + θ * ε := by
    calc ‖g z - l * z‖ = ‖(ψ (l * z) - ψ (g z)) + (F (h z) - F z)‖ := by rw [← id1]
      _ ≤ ‖ψ (l * z) - ψ (g z)‖ + ‖F (h z) - F z‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev (l * z) (g z)] at p1; linarith
  have e : 2 * C * ε ^ 2 / η ^ (τ + 2) = 2 * (θ * ε) := by rw [hθ]; ring
  rw [e]
  have : 0 ≤ θ * ε := by positivity
  linarith

end Arche.Lessons.SmallDivisors.Newton
