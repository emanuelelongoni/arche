import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The functions `sin x, sin 2x, …, sin nx` are eigenvectors of the self-adjoint operator
`f ↦ -f''`, so they are perpendicular on `[0, π]`. No product of two different sines is
integrated. -/

namespace Arche.Lessons.First.L2Spectral.Sines
open Real Set intervalIntegral

/-- The function `sin kx`. -/
noncomputable def s (k : ℕ) (x : ℝ) : ℝ := sin (k * x)

/-- The space of all `b₁ sin x + ⋯ + bₙ sin nx`. -/
noncomputable def V (n : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (s '' Icc 1 n)

/-- The form `⟨f, g⟩ = ∫₀^π f g`. -/
noncomputable def br (f g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..π, f x * g x

/-- The operator `Tf = -f''`. -/
noncomputable def T (f : ℝ → ℝ) (x : ℝ) : ℝ := -deriv (deriv f) x

lemma s_mem {n k : ℕ} (h : k ∈ Finset.Icc 1 n) : s k ∈ V n :=
  Submodule.subset_span ⟨k, by simpa using h, rfl⟩

lemma sum_mem_V {n : ℕ} (b : ℕ → ℝ) : (∑ k ∈ Finset.Icc 1 n, b k • s k) ∈ V n :=
  Submodule.sum_mem _ fun _ hk => Submodule.smul_mem _ _ (s_mem hk)

/-- The elements of `V` are the sums `b₁ sin x + ⋯ + bₙ sin nx`. -/
lemma mem_V {n : ℕ} {f : ℝ → ℝ} :
    f ∈ V n ↔ ∃ b : ℕ → ℝ, ∀ x, f x = ∑ k ∈ Finset.Icc 1 n, b k * sin (k * x) := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, hk, rfl⟩ := hf
      refine ⟨Pi.single k 1, fun x => ?_⟩
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
        (fun h => absurd (by simpa using hk) h)]
      simp [s]
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨b, hb⟩ := hf
      obtain ⟨c, hc⟩ := hg
      exact ⟨b + c, fun x => by simp [hb, hc, add_mul, Finset.sum_add_distrib]⟩
    | smul a f _ hf =>
      obtain ⟨b, hb⟩ := hf
      exact ⟨a • b, fun x => by simp [hb, mul_assoc, Finset.mul_sum]⟩
  · rintro ⟨b, hb⟩
    have : f = ∑ k ∈ Finset.Icc 1 n, b k • s k := by
      ext x; simp [hb, s]
    exact this ▸ sum_mem_V b

lemma smooth {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ V n) : ContDiff ℝ 2 f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, _, rfl⟩ := hf
    exact contDiff_sin.comp (contDiff_const.mul contDiff_id)
  | zero => exact contDiff_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul a f _ hf => exact contDiff_const.smul hf

/-- `f` is `0` at both ends. -/
lemma ends {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ V n) : f 0 = 0 ∧ f π = 0 := by
  obtain ⟨b, hb⟩ := mem_V.mp hf
  exact ⟨by simp [hb], by simp [hb, sin_nat_mul_pi]⟩

lemma hd1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.differentiable (by norm_num) x).hasDerivAt

lemma cd1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (by simpa [one_add_one_eq_two] using hf)).2.2

lemma hd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((cd1 hf).differentiable (by norm_num) x).hasDerivAt

lemma cont2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (deriv (deriv f)) :=
  (cd1 hf).continuous_deriv (by norm_num)

lemma T_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    T (f + g) = T f + T g := by
  have h : deriv (f + g) = deriv f + deriv g := funext fun x => ((hd1 hf x).add (hd1 hg x)).deriv
  ext x
  simp only [T, h, Pi.add_apply]
  rw [((hd2 hf x).add (hd2 hg x)).deriv]
  ring

lemma T_smul (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : T (a • f) = a • T f := by
  have h : deriv (a • f) = a • deriv f := funext fun x => ((hd1 hf x).const_smul a).deriv
  ext x
  simp only [T, h, Pi.smul_apply]
  rw [((hd2 hf x).const_smul a).deriv]
  simp

/-- `T sin kx = k² sin kx`. -/
lemma T_s (k : ℕ) : T (s k) = (k : ℝ) ^ 2 • s k := by
  have lin (x : ℝ) : HasDerivAt (fun x : ℝ => (k : ℝ) * x) k x := by
    simpa using (hasDerivAt_id x).const_mul (k : ℝ)
  have h : deriv (s k) = fun x => cos (k * x) * k := funext fun x => (lin x).sin.deriv
  ext x
  simp only [T, h, Pi.smul_apply, smul_eq_mul, s]
  rw [((lin x).cos.mul_const (k : ℝ)).deriv]
  ring

lemma T_mem {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ V n) : T f ∈ V n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, rfl⟩ := hf
    rw [T_s]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  | zero =>
    have : T 0 = 0 := by simpa using T_smul 0 (f := 0) contDiff_const
    rw [this]; exact Submodule.zero_mem _
  | add f g hf hg h1 h2 =>
    rw [T_add (smooth hf) (smooth hg)]; exact Submodule.add_mem _ h1 h2
  | smul a f hf h => rw [T_smul a (smooth hf)]; exact Submodule.smul_mem _ _ h

/-- The operator `T` as a linear map of `V` into itself. -/
noncomputable def TV (n : ℕ) : V n →ₗ[ℝ] V n where
  toFun f := ⟨T f, T_mem f.2⟩
  map_add' f g := Subtype.ext (T_add (smooth f.2) (smooth g.2))
  map_smul' a f := Subtype.ext (T_smul a (smooth f.2))

/-- The derivative of `f g' - f' g` is `f g'' - f'' g`. -/
lemma wronskian {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    HasDerivAt (fun x => f x * deriv g x - deriv f x * g x)
      (f x * deriv (deriv g) x - deriv (deriv f) x * g x) x := by
  convert ((hd1 hf x).mul (hd2 hg x)).sub ((hd2 hf x).mul (hd1 hg x)) using 1
  ring

/-- The difference `⟨Tf, g⟩ - ⟨f, Tg⟩` is the integral of `f g'' - f'' g`, a difference of two
values at the ends. -/
lemma boundary {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    br (T f) g - br f (T g) = (∫ x in (0 : ℝ)..π, (f x * deriv (deriv g) x
      - deriv (deriv f) x * g x)) ∧
    (∫ x in (0 : ℝ)..π, (f x * deriv (deriv g) x - deriv (deriv f) x * g x)) =
      (f π * deriv g π - deriv f π * g π) - (f 0 * deriv g 0 - deriv f 0 * g 0) := by
  have c1 : Continuous fun x => f x * deriv (deriv g) x := hf.continuous.mul (cont2 hg)
  have c2 : Continuous fun x => deriv (deriv f) x * g x := (cont2 hf).mul hg.continuous
  constructor
  · unfold br T
    rw [← integral_sub]
    · exact integral_congr fun x _ => by ring
    · exact ((cont2 hf).neg.mul hg.continuous).intervalIntegrable _ _
    · exact (hf.continuous.mul (cont2 hg).neg).intervalIntegrable _ _
  · exact integral_eq_sub_of_hasDerivAt (fun x _ => wronskian hf hg x)
      ((c1.sub c2).intervalIntegrable _ _)

/-- `T` is self-adjoint. -/
lemma selfAdjoint {n : ℕ} {f g : ℝ → ℝ} (hf : f ∈ V n) (hg : g ∈ V n) :
    br (T f) g = br f (T g) := by
  have h := boundary (smooth hf) (smooth hg)
  rw [h.2, (ends hf).1, (ends hf).2, (ends hg).1, (ends hg).2] at h
  exact sub_eq_zero.mp (h.1.trans (by ring))

lemma br_comm (f g : ℝ → ℝ) : br f g = br g f := integral_congr fun _ _ => mul_comm _ _

lemma br_smul (a : ℝ) (f g : ℝ → ℝ) : br (a • f) g = a * br f g := by
  simp [br, mul_assoc]

lemma br_add {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    br (f + g) h = br f h + br g h := by
  have e := integral_add (μ := MeasureTheory.volume) ((hf.mul hh).intervalIntegrable 0 π)
    ((hg.mul hh).intervalIntegrable 0 π)
  exact (integral_congr fun x _ => by simp [add_mul]).trans e

lemma br_nonneg (f : ℝ → ℝ) : 0 ≤ br f f :=
  integral_nonneg pi_pos.le fun _ _ => mul_self_nonneg _

/-- The integral of the continuous function `f²` is `0` only if `f` is `0` on the interval. -/
lemma br_definite {f : ℝ → ℝ} (hf : Continuous f) (h : br f f = 0) :
    ∀ x ∈ Icc 0 π, f x = 0 := by
  by_contra! hne
  obtain ⟨c, hc, h0⟩ := hne
  have : 0 < br f f := integral_pos pi_pos (hf.mul hf).continuousOn
    (fun x _ => mul_self_nonneg _) ⟨c, hc, mul_self_pos.mpr h0⟩
  exact this.ne' h

/-- Eigenvectors of `T` for different eigenvalues are perpendicular, by self-adjointness. -/
lemma perpendicular {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (h : j ≠ k) : br (s j) (s k) = 0 := by
  have e := selfAdjoint (n := max j k) (s_mem (k := j) (by simp [hj])) (s_mem (k := k) (by simp [hk]))
  rw [T_s, T_s, br_smul, br_comm (s j) (_ • _), br_smul, br_comm (s k)] at e
  have hne : ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast fun h' => h (Nat.pow_left_injective two_ne_zero h')
  exact (mul_eq_zero.mp (by linarith : ((j : ℝ) ^ 2 - (k : ℝ) ^ 2) * br (s j) (s k) = 0)).resolve_left hne

/-- `∫₀^π sin² kx = π/2`. -/
lemma square {k : ℕ} (hk : 1 ≤ k) : br (s k) (s k) = π / 2 := by
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have h (x : ℝ) : HasDerivAt (fun x : ℝ => x / 2 - sin (k * x) * cos (k * x) / (2 * k))
      (s k x * s k x) x := by
    have lin : HasDerivAt (fun x : ℝ => (k : ℝ) * x) k x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ)
    convert ((hasDerivAt_id x).div_const 2).sub ((lin.sin.mul lin.cos).div_const (2 * k)) using 1
    · rfl
    · simp only [s]
      field_simp
      linarith [sin_sq_add_cos_sq ((k : ℝ) * x)]
  have c : Continuous (s k) := by unfold s; fun_prop
  unfold br
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h x) ((c.mul c).intervalIntegrable _ _)]
  simp only [sin_nat_mul_pi, mul_zero, sin_zero, zero_mul, zero_div, sub_zero]

lemma br_sum {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (b : ℕ → ℝ) :
    br (∑ j ∈ Finset.Icc 1 n, b j • s j) (s k) = b k * (π / 2) := by
  have c (j : ℕ) : Continuous (s j) := by unfold s; fun_prop
  have add : ∀ S : Finset ℕ, br (∑ j ∈ S, b j • s j) (s k) = ∑ j ∈ S, b j * br (s j) (s k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [br]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, br_add ((c a).const_smul _) _ (c k),
        br_smul, ih]
      exact (continuous_finsetSum S fun j _ => (c j).const_smul (b j)).congr fun x => by simp
  have h1 := (Finset.mem_Icc.mp hk).1
  rw [add, Finset.sum_eq_single k, square h1]
  · intro j hj hne
    rw [perpendicular (Finset.mem_Icc.mp hj).1 h1 hne, mul_zero]
  · exact fun h => absurd hk h

/-- The formula for the coefficients. Only the values on the interval are used. -/
lemma coefficient {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (b : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc 0 π, f x = ∑ j ∈ Finset.Icc 1 n, b j * sin (j * x)) :
    b k = 2 / π * ∫ x in (0 : ℝ)..π, f x * sin (k * x) := by
  have h : (∫ x in (0 : ℝ)..π, f x * sin (k * x)) = b k * (π / 2) := by
    rw [← br_sum hk b]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le pi_pos.le] at hx
    simp [hf x hx, s]
  rw [h]
  field_simp

/-- lin.spectral.eg-second-derivative. The functions of `V n` are taken on the whole line; by the
clause on independence each of them is determined by its values on `[0, π]`. -/
theorem second_derivative (n : ℕ) :
    -- the space
    (∀ f : ℝ → ℝ, f ∈ V n ↔
      ∃ b : ℕ → ℝ, ∀ x, f x = ∑ k ∈ Finset.Icc 1 n, b k * sin (k * x)) ∧
    -- an inner product
    ((∀ f ∈ V n, ∀ g ∈ V n, ∀ h ∈ V n, br (f + g) h = br f h + br g h) ∧
      (∀ (a : ℝ) (f g : ℝ → ℝ), br (a • f) g = a * br f g) ∧ (∀ f g, br f g = br g f) ∧
      (∀ f, 0 ≤ br f f) ∧
      ∀ f ∈ V n, br f f = 0 → (∀ x ∈ Icc 0 π, f x = 0) ∧ f = 0) ∧
    -- the operator `T f = -f''` on `V`
    ((∃ L : V n →ₗ[ℝ] V n, ∀ f x, (L f : ℝ → ℝ) x = -deriv (deriv (f : ℝ → ℝ)) x) ∧
      ∀ k x, -deriv (deriv fun x : ℝ => sin ((k : ℕ) * x)) x = (k : ℝ) ^ 2 * sin (k * x)) ∧
    -- `T` is self-adjoint
    (∀ f ∈ V n, ∀ g ∈ V n,
      (∀ x, HasDerivAt (fun x => f x * deriv g x - deriv f x * g x)
        (f x * deriv (deriv g) x - deriv (deriv f) x * g x) x) ∧
      (f 0 = 0 ∧ f π = 0) ∧
      br (T f) g - br f (T g) =
        (∫ x in (0 : ℝ)..π, (f x * deriv (deriv g) x - deriv (deriv f) x * g x)) ∧
      (∫ x in (0 : ℝ)..π, (f x * deriv (deriv g) x - deriv (deriv f) x * g x)) =
        (f π * deriv g π - deriv f π * g π) - (f 0 * deriv g 0 - deriv f 0 * g 0) ∧
      br (T f) g = br f (T g)) ∧
    -- the sines are perpendicular
    (∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n, j ≠ k →
      ∫ x in (0 : ℝ)..π, sin (j * x) * sin (k * x) = 0) ∧
    -- they are independent, already on the interval
    (∀ b : ℕ → ℝ, (∀ x ∈ Icc 0 π, ∑ k ∈ Finset.Icc 1 n, b k * sin (k * x) = 0) →
      ∀ k ∈ Finset.Icc 1 n, b k = 0) ∧
    -- the squares and the coefficients
    (∀ k ∈ Finset.Icc 1 n, ∫ x in (0 : ℝ)..π, sin (k * x) ^ 2 = π / 2) ∧
    ∀ (b : ℕ → ℝ) (f : ℝ → ℝ),
      (∀ x ∈ Icc 0 π, f x = ∑ j ∈ Finset.Icc 1 n, b j * sin (j * x)) →
      ∀ k ∈ Finset.Icc 1 n, b k = 2 / π * ∫ x in (0 : ℝ)..π, f x * sin (k * x) := by
  have ind (b : ℕ → ℝ) (h : ∀ x ∈ Icc 0 π, ∑ k ∈ Finset.Icc 1 n, b k * sin (k * x) = 0)
      (k) (hk : k ∈ Finset.Icc 1 n) : b k = 0 := by
    simpa using coefficient hk b 0 fun x hx => (h x hx).symm
  refine ⟨fun f => mem_V, ⟨fun f hf g hg h hh => br_add (smooth hf).continuous
    (smooth hg).continuous (smooth hh).continuous, br_smul, br_comm, br_nonneg, fun f hf h => ?_⟩,
    ⟨⟨TV n, fun f x => rfl⟩, fun k x => congrFun (T_s k) x⟩,
    fun f hf g hg => ⟨wronskian (smooth hf) (smooth hg), ends hf,
      (boundary (smooth hf) (smooth hg)).1, (boundary (smooth hf) (smooth hg)).2,
      selfAdjoint hf hg⟩,
    fun j hj k hk h => perpendicular (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1 h, ind,
    fun k hk => ?_, fun b f hf k hk => coefficient hk b f hf⟩
  · have h0 := br_definite (smooth hf).continuous h
    obtain ⟨b, hb⟩ := mem_V.mp hf
    refine ⟨h0, funext fun x => ?_⟩
    rw [hb]
    exact Finset.sum_eq_zero fun k hk => by
      rw [ind b (fun x hx => (hb x).symm.trans (h0 x hx)) k hk, zero_mul]
  · simpa only [br, s, sq] using square (Finset.mem_Icc.mp hk).1

end Arche.Lessons.First.L2Spectral.Sines
