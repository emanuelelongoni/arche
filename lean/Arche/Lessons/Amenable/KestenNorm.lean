import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

namespace Arche.Lessons.Amenable.KestenNorm

open Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {G : Type*}

/-- The space of the real functions on `G` with a finite sum of squares. -/
abbrev E (G : Type*) := lp (fun _ : G => ℝ) 2

lemma sum_sq (f : E G) : HasSum (fun g => f g ^ 2) (‖f‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) f

lemma hasSum_prod (f h : E G) : HasSum (fun g => f g * h g) ⟪f, h⟫_ℝ := by
  simpa [mul_comm] using lp.hasSum_inner (𝕜 := ℝ) f h

/-- A function with a finite sum of squares, as an element of the space. -/
def mk (f : G → ℝ) (hf : Summable fun g => f g ^ 2) : E G :=
  ⟨f, memℓp_gen (by simpa using hf)⟩

@[simp] lemma mk_apply (f : G → ℝ) (hf g) : mk f hf g = f g := rfl

variable [Group G]

/-- The function `g ↦ f (s g)`. -/
def shift (s : G) (f : E G) : E G :=
  mk (fun g => f (s * g)) ((sum_sq f).summable.comp_injective (mul_right_injective s))

@[simp] lemma shift_apply (s : G) (f : E G) (g) : shift s f g = f (s * g) := rfl

lemma norm_shift (s : G) (f : E G) : ‖shift s f‖ = ‖f‖ := by
  have h : HasSum (fun g => shift s f g ^ 2) (‖f‖ ^ 2) :=
    (Equiv.mulLeft s).hasSum_iff.mpr (sum_sq f)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((sum_sq _).unique h)

lemma inner_shift (s : G) (f h : E G) : ⟪shift s f, h⟫_ℝ = ⟪f, shift s⁻¹ h⟫_ℝ := by
  have : HasSum (fun g => shift s f g * h g) ⟪f, shift s⁻¹ h⟫_ℝ := by
    have := (Equiv.mulLeft s).hasSum_iff.mpr (hasSum_prod f (shift s⁻¹ h))
    simpa [Function.comp_def] using this
  exact (hasSum_prod _ _).unique this

def shiftIso (s : G) : E G →ₗᵢ[ℝ] E G where
  toFun := shift s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := norm_shift s

variable (S : Finset G)

/-- The average `M` of the shifts by the elements of `S`. -/
def M : E G →L[ℝ] E G := (1 / (S.card : ℝ)) • ∑ s ∈ S, (shiftIso s).toContinuousLinearMap

lemma M_eq (f : E G) : M S f = (1 / (S.card : ℝ)) • ∑ s ∈ S, shift s f := by
  simp [M]; rfl

lemma M_apply (f : E G) (g : G) : M S f g = 1 / (S.card : ℝ) * ∑ s ∈ S, f (s * g) := by
  rw [M_eq, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply]; rfl

/-- The average of maps that preserve lengths does not increase lengths. -/
lemma M_norm : ‖M S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [M_eq, norm_smul, one_mul]
  have : ‖∑ s ∈ S, shift s f‖ ≤ S.card * ‖f‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_shift]
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases h : (S.card : ℝ) = 0
  · simp [h]
  · calc _ ≤ 1 / (S.card : ℝ) * (S.card * ‖f‖) := by gcongr
      _ = ‖f‖ := by field_simp

variable {S}

lemma sum_inv (hS : ∀ s ∈ S, s⁻¹ ∈ S) {A : Type*} [AddCommMonoid A] (φ : G → A) :
    ∑ s ∈ S, φ s⁻¹ = ∑ s ∈ S, φ s :=
  Finset.sum_nbij' (·⁻¹) (·⁻¹) hS hS (by simp) (by simp) (by simp)

/-- `M` is symmetric, because `S = S⁻¹`. -/
lemma M_symm (hS : ∀ s ∈ S, s⁻¹ ∈ S) (f h : E G) : ⟪M S f, h⟫_ℝ = ⟪f, M S h⟫_ℝ := by
  rw [M_eq, M_eq, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  simp only [inner_shift]
  rw [sum_inv hS fun s => ⟪f, shift s h⟫_ℝ]

omit [Group G] in
lemma mul_ap (A B : E G →L[ℝ] E G) (f : E G) : (A * B) f = A (B f) := rfl
omit [Group G] in
lemma one_ap (f : E G) : (1 : E G →L[ℝ] E G) f = f := rfl

variable (S) in
lemma pow_norm (n : ℕ) (f : E G) : ‖(M S ^ n) f‖ ≤ ‖M S‖ ^ n * ‖f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_ap, mul_assoc]
    exact ((M S).le_opNorm _).trans (by gcongr)

lemma pow_symm (hS : ∀ s ∈ S, s⁻¹ ∈ S) (m n : ℕ) (f h : E G) :
    ⟪(M S ^ m) f, (M S ^ n) h⟫_ℝ = ⟪(M S ^ (m + n)) f, h⟫_ℝ := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_ap, ← M_symm hS, ← mul_ap,
      ← pow_succ', ih]
    congr 3; ring

/-! The random walk. -/

variable (S)

/-- The probability that a product of `n` independent elements of `S` is `z`: the number of the
sequences with this product, divided by the number of all sequences. -/
def walk (n : ℕ) (z : G) : ℝ :=
  (Nat.card {v : Fin n → S // (List.ofFn fun i => (v i : G)).prod = z} : ℝ) / (S.card : ℝ) ^ n

/-- The probability of return. -/
def ret (n : ℕ) : ℝ := walk S n 1

lemma walk_nonneg (n z) : 0 ≤ walk S n z := by unfold walk; positivity

lemma ret_nonneg (n) : 0 ≤ ret S n := walk_nonneg S n 1

open scoped Classical in
lemma walk_zero (z : G) : walk S 0 z = if z = 1 then 1 else 0 := by
  unfold walk
  by_cases h : z = 1
  · simp [h]
  · simp [h, Ne.symm h]

/-- The first step of a walk. -/
lemma walk_succ (n : ℕ) (z : G) :
    walk S (n + 1) z = 1 / (S.card : ℝ) * ∑ s ∈ S, walk S n (s⁻¹ * z) := by
  have e : {v : Fin (n+1) → S // (List.ofFn fun i => (v i : G)).prod = z} ≃
      Σ s : S, {v : Fin n → S // (List.ofFn fun i => (v i : G)).prod = (s : G)⁻¹ * z} :=
    { toFun v := ⟨v.1 0, ⟨fun i => v.1 i.succ, by
        have := v.2
        rw [List.ofFn_succ, List.prod_cons] at this
        exact eq_inv_mul_iff_mul_eq.mpr this⟩⟩
      invFun p := ⟨Fin.cons p.1 p.2.1, by
        rw [List.ofFn_succ, List.prod_cons]
        simp [p.2.2]⟩
      left_inv v := Subtype.ext (Fin.cons_self_tail v.1)
      right_inv p := by obtain ⟨s, v, hv⟩ := p; rfl }
  unfold walk
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort S]
  push_cast
  rw [← Finset.sum_div, pow_succ]
  ring

variable {S}

/-- The coefficients of the powers of `M` are the probabilities of the walk. -/
lemma walk_kernel [DecidableEq G] (hS : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) (x y : G) :
    (M S ^ n) (lp.single 2 x 1) y = walk S n (y * x⁻¹) := by
  induction n generalizing y with
  | zero =>
    rw [walk_zero, pow_zero, one_ap, lp.single_apply, Pi.single_apply]
    simp [mul_inv_eq_one]
  | succ n ih =>
    rw [pow_succ', mul_ap, M_apply, walk_succ]
    simp only [ih]
    rw [← sum_inv hS fun s => walk S n (s * y * x⁻¹)]
    simp only [mul_assoc]

lemma kernel_inner [DecidableEq G] (hS : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) (x y : G) :
    ⟪(M S ^ n) (lp.single 2 x 1), lp.single 2 y 1⟫_ℝ = walk S n (y * x⁻¹) := by
  rw [← walk_kernel hS, lp.inner_single_right]; simp

lemma norm_kernel [DecidableEq G] (hS : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) (x : G) :
    ‖(M S ^ n) (lp.single 2 x 1)‖ ^ 2 = ret S (2 * n) := by
  rw [← real_inner_self_eq_norm_sq, pow_symm hS, kernel_inner hS, mul_inv_cancel, two_mul]; rfl

/-- After an even number of steps the start is the most probable place. -/
lemma walk_max (hS : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) (z : G) : walk S (2 * n) z ≤ ret S (2 * n) := by
  classical
  have h := kernel_inner hS (n + n) 1 z
  rw [← pow_symm hS, inv_one, mul_one, ← two_mul] at h
  rw [← h]
  refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
  have e (x) : ‖(M S ^ n) (lp.single 2 x 1)‖ = Real.sqrt (ret S (2 * n)) := by
    rw [← norm_kernel hS n x, Real.sqrt_sq (norm_nonneg _)]
  rw [e, e, Real.mul_self_sqrt (ret_nonneg _ _)]

lemma ret_le (hS : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) : ret S (2 * n) ≤ ‖M S‖ ^ (2 * n) := by
  classical
  rw [← norm_kernel hS n 1, mul_comm, pow_mul]
  gcongr
  refine (pow_norm S n _).trans (le_of_eq ?_)
  rw [lp.norm_single (by norm_num), norm_one, mul_one]

/-- The bound for a function with finitely many nonzero values. -/
lemma finite_bound [DecidableEq G] (hS : ∀ s ∈ S, s⁻¹ ∈ S) (F : Finset G) (a : G → ℝ) (n : ℕ) :
    ‖(M S ^ n) (∑ x ∈ F, lp.single 2 x (a x))‖ ^ 2 ≤ ret S (2 * n) * (∑ x ∈ F, |a x|) ^ 2 := by
  have one (x) : lp.single (E := fun _ : G => ℝ) 2 x (a x) = a x • lp.single 2 x 1 := by
    rw [← lp.single_smul]; simp
  rw [← real_inner_self_eq_norm_sq, pow_symm hS, ← two_mul, map_sum, sum_inner]
  simp only [inner_sum, one, map_smul, real_inner_smul_left, real_inner_smul_right,
    kernel_inner hS]
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [mul_left_comm (a y)]
  calc a x * (a y * walk S (2 * n) (y * x⁻¹)) ≤ |a x * (a y * walk S (2 * n) (y * x⁻¹))| :=
        le_abs_self _
    _ = |a x| * |a y| * walk S (2 * n) (y * x⁻¹) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (walk_nonneg _ _ _), mul_assoc]
    _ ≤ |a x| * |a y| * ret S (2 * n) := by gcongr; exact walk_max hS _ _
    _ = ret S (2 * n) * (|a x| * |a y|) := mul_comm _ _

/-- The quotients `‖M^(n+1) f‖ / ‖M^n f‖` do not decrease. -/
lemma quotients {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h : ∀ n, u (n+1) ^ 2 ≤ u n * u (n+2)) (n : ℕ) :
    u 1 ^ n * u 0 ≤ u n * u 0 ^ n := by
  have step (n : ℕ) : u 1 * u n ≤ u (n+1) * u 0 := by
    induction n with
    | zero => rw [zero_add]
    | succ n ih =>
      obtain hz | hz := (h0 (n+1)).eq_or_lt
      · rw [← hz, mul_zero]; exact mul_nonneg (h0 _) (h0 _)
      · refine le_of_mul_le_mul_right ?_ hz
        calc u 1 * u (n+1) * u (n+1) = u 1 * u (n+1) ^ 2 := by ring
          _ ≤ u 1 * (u n * u (n+2)) := mul_le_mul_of_nonneg_left (h n) (h0 1)
          _ = (u 1 * u n) * u (n+2) := by ring
          _ ≤ (u (n+1) * u 0) * u (n+2) := mul_le_mul_of_nonneg_right ih (h0 _)
          _ = _ := by ring
  induction n with
  | zero => simp
  | succ n ih =>
    calc u 1 ^ (n+1) * u 0 = u 1 * (u 1 ^ n * u 0) := by ring
      _ ≤ u 1 * (u n * u 0 ^ n) := mul_le_mul_of_nonneg_left ih (h0 1)
      _ = (u 1 * u n) * u 0 ^ n := by ring
      _ ≤ (u (n+1) * u 0) * u 0 ^ n := mul_le_mul_of_nonneg_right (step n) (pow_nonneg (h0 0) n)
      _ = _ := by ring

lemma log_convex (hS : ∀ s ∈ S, s⁻¹ ∈ S) (f : E G) (n : ℕ) :
    ‖(M S ^ (n+1)) f‖ ^ 2 ≤ ‖(M S ^ n) f‖ * ‖(M S ^ (n+2)) f‖ := by
  rw [← real_inner_self_eq_norm_sq, pow_symm hS]
  have : n + 1 + (n + 1) = n + (n + 2) := by ring
  rw [this, ← pow_symm hS]
  exact real_inner_le_norm _ _

/-- Functions with finitely many nonzero values approximate all functions. -/
lemma dense [DecidableEq G] {c : ℝ}
    (h : ∀ (F : Finset G) (a : G → ℝ), ‖M S (∑ x ∈ F, lp.single 2 x (a x))‖ ≤
      c * ‖∑ x ∈ F, lp.single (E := fun _ : G => ℝ) 2 x (a x)‖) (f : E G) :
    ‖M S f‖ ≤ c * ‖f‖ := by
  have lim : Tendsto (fun F : Finset G => ∑ x ∈ F, lp.single (E := fun _ : G => ℝ) 2 x (f x))
      atTop (𝓝 f) := lp.hasSum_single (by norm_num) f
  exact le_of_tendsto_of_tendsto' (((M S).continuous.tendsto _).comp lim).norm
    (lim.norm.const_mul c) fun F => h F f

lemma root_le {x c : ℝ} {n : ℕ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hn : 1 ≤ n) (h : x ≤ c ^ (2 * n)) :
    x ^ (1 / (2 * n : ℝ)) ≤ c := by
  calc _ ≤ (c ^ (2 * n)) ^ (1 / (2 * n : ℝ)) := Real.rpow_le_rpow hx h (by positivity)
    _ = c := by
      have := Real.pow_rpow_inv_natCast hc (n := 2 * n) (by omega)
      simpa [one_div] using this

/-- Step 1: the lower limit of the roots is at least the norm. -/
lemma eventually_large (hS : ∀ s ∈ S, s⁻¹ ∈ S) {c : ℝ} (hc : c < ‖M S‖) :
    ∀ᶠ n : ℕ in atTop, c < ret S (2 * n) ^ (1 / (2 * n : ℝ)) := by
  classical
  obtain hneg | hpos := lt_or_ge c 0
  · exact Eventually.of_forall fun n => hneg.trans_le (Real.rpow_nonneg (walk_nonneg _ _ _) _)
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have h0 : 0 < c' := hpos.trans_lt h1
  obtain ⟨F, a, hF⟩ : ∃ (F : Finset G) (a : G → ℝ),
      c' * ‖∑ x ∈ F, lp.single (E := fun _ : G => ℝ) 2 x (a x)‖ <
        ‖M S (∑ x ∈ F, lp.single 2 x (a x))‖ := by
    by_contra! h
    exact h2.not_ge (ContinuousLinearMap.opNorm_le_bound _ h0.le (dense h))
  set f := ∑ x ∈ F, lp.single (E := fun _ : G => ℝ) 2 x (a x) with hf
  have hf0 : 0 < ‖f‖ := by
    rw [norm_pos_iff]; intro h; rw [h] at hF; simp at hF
  let A := ∑ x ∈ F, |a x|
  let C := A / ‖f‖
  have main (n : ℕ) : c' ^ n ≤ C * Real.sqrt (ret S (2 * n)) := by
    have q := quotients (u := fun n => ‖(M S ^ n) f‖) (fun _ => norm_nonneg _)
      (log_convex hS f) n
    simp only [pow_one, pow_zero, one_ap] at q
    have b : ‖(M S ^ n) f‖ ≤ Real.sqrt (ret S (2 * n)) * A := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (ret_nonneg _ _)]
      exact finite_bound hS F a n
    have p : (c' * ‖f‖) ^ n * ‖f‖ ≤ (Real.sqrt (ret S (2 * n)) * A) * ‖f‖ ^ n :=
      (by gcongr : _ ≤ ‖M S f‖ ^ n * ‖f‖).trans (q.trans (by gcongr))
    rw [mul_pow] at p
    have p' : (c' ^ n * ‖f‖) * ‖f‖ ^ n ≤ (Real.sqrt (ret S (2 * n)) * A) * ‖f‖ ^ n := by
      linarith
    have := le_of_mul_le_mul_right p' (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hf0]
    linarith
  have hC : 0 < C := by
    have := main 0
    simp only [pow_zero] at this
    by_contra! h
    nlinarith [Real.sqrt_nonneg (ret S (2 * 0))]
  have lim : Tendsto (fun n : ℕ => c * C ^ (1 / (n : ℝ))) atTop (𝓝 (c * C ^ (0 : ℝ))) :=
    ((Real.continuousAt_const_rpow hC.ne').tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat).const_mul c
  rw [Real.rpow_zero, mul_one] at lim
  filter_upwards [lim.eventually (gt_mem_nhds h1), eventually_ge_atTop 1] with n hn h1n
  have r := Real.rpow_le_rpow (by positivity) (main n) (show 0 ≤ 1 / (n : ℝ) by positivity)
  rw [Real.mul_rpow hC.le (Real.sqrt_nonneg _), one_div, Real.pow_rpow_inv_natCast h0.le (by omega),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (ret_nonneg _ _), ← one_div] at r
  have e : 1 / 2 * (1 / (n : ℝ)) = 1 / (2 * n) := by rw [one_div_mul_one_div]
  rw [e] at r
  have pC : 0 < C ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hC _
  exact lt_of_mul_lt_mul_left (by linarith : C ^ (1 / (n : ℝ)) * c < _) pC.le

/-- Part (a), the limit. -/
lemma ret_tendsto (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    Tendsto (fun n : ℕ => ret S (2 * n) ^ (1 / (2 * n : ℝ))) atTop (𝓝 ‖M S‖) := by
  rw [tendsto_order]
  refine ⟨fun c hc => eventually_large hS hc, fun c hc => ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (root_le (norm_nonneg _) (walk_nonneg _ _ _) hn (ret_le hS n)).trans_lt hc

/-- Part (a), the least upper bound. -/
lemma ret_sup (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    IsLUB {x | ∃ n : ℕ, 1 ≤ n ∧ x = ret S (2 * n) ^ (1 / (2 * n : ℝ))} ‖M S‖ := by
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    exact root_le (norm_nonneg _) (walk_nonneg _ _ _) hn (ret_le hS n)
  · intro b hb
    apply le_of_tendsto (ret_tendsto hS)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hb ⟨n, hn, rfl⟩

end

end Arche.Lessons.Amenable.KestenNorm
