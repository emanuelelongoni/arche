import Arche.Lessons.Distributions.RiemannSums
import Arche.Lessons.Distributions.Smoothing
import Arche.Lessons.Distributions.TestMetric
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Higher
open Arche.Lessons.Distributions.Smoothing Arche.Lessons.Distributions.RiemannSums
namespace Arche.Lessons.Distributions.Exchange

/-!
# A distribution under the integral

Step 2 of `ana.distributions.smoothing.proof`: `∫ T(Φ(x,·)) dx = T(∫ Φ(x,·) dx)` for smooth `Φ` with
compact support, with Riemann sums in `x`.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}

/-- `Φ(x,y)` is smooth and `0` unless `x ∈ K` and `y ∈ L`, where `K` and `L ⊆ U` are compact. -/
structure Family (U : Opens E) (K L : Set E) (Φ : E → E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ fun p : E × E => Φ p.1 p.2
  cK : IsCompact K
  cL : IsCompact L
  sub : L ⊆ (U : Set E)
  zero : ∀ x y, (x ∉ K ∨ y ∉ L) → Φ x y = 0

variable {K L : Set E} {Φ : E → E → ℂ}

omit [Coord n E] in
lemma Family.slice_smooth (F : Family U K L Φ) (x : E) : ContDiff ℝ ∞ (Φ x) :=
  F.smooth.comp (contDiff_const.prodMk contDiff_id)

/-- The test function `Φ(x,·)`. -/
def Family.slice (F : Family U K L Φ) (x : E) : Test U :=
  mkTest (Φ x) (F.slice_smooth x).contDiffOn L F.cL F.sub fun y hy => F.zero x y (.inr hy)

@[simp] lemma Family.slice_apply (F : Family U K L Φ) (x y : E) : F.slice x y = Φ x y := rfl

lemma Family.slice_zero (F : Family U K L Φ) {x : E} (hx : x ∉ K) : F.slice x = 0 :=
  Test.ext fun y => F.zero x y (.inl hx)

/-- The derivatives in `y` form such a function again. -/
lemma Family.W (F : Family U K L Φ) (w : List (Fin n)) :
    Family U K L fun x => W w (Φ x) := by
  refine ⟨?_, F.cK, F.cL, F.sub, fun x y h => ?_⟩
  · induction w with
    | nil => exact F.smooth
    | cons i w ih =>
      have e : (fun p : E × E => Partial.W (i :: w) (Φ p.1) p.2) = fun p =>
          fderiv ℝ (fun p : E × E => Partial.W w (Φ p.1) p.2) p ((0 : E), (e i : E)) := by
        ext ⟨x, y⟩
        have h1 : HasFDerivAt (fun p : E × E => Partial.W w (Φ p.1) p.2)
          (fderiv ℝ (fun p : E × E => Partial.W w (Φ p.1) p.2) (x, y)) (x, y) :=
            (ih.differentiable (by simp) _).hasFDerivAt
        have h2 := h1.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
        refine (congrArg (· (e i)) h2.fderiv).trans ?_
        simp
      rw [e]
      exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · rcases h with h | h
    · have : Φ x = 0 := funext fun y => F.zero x y (.inl h)
      rw [this, W_zero_fun]; rfl
    · exact image_eq_zero_of_notMem_tsupport fun H =>
        h (tsupport_sub F.cL (fun y hy => F.zero x y (.inr hy)) (W_support _ w H))

omit [Coord n E] in
/-- `Φ(x,y)` is uniformly continuous in `x`, uniformly in `y`. -/
lemma Family.uniform (F : Family U K L Φ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x x', ‖x - x'‖ ≤ δ → ∀ y, ‖Φ x' y - Φ x y‖ ≤ η := by
  have hc : HasCompactSupport fun p : E × E => Φ p.1 p.2 :=
    HasCompactSupport.intro (F.cK.prod F.cL) fun p hp => F.zero _ _ (by
      by_contra! H; exact hp ⟨H.1, H.2⟩)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (hc.uniformContinuous_of_continuous F.smooth.continuous) η hη
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr x x' hx y
  rw [← dist_eq_norm]
  refine (hu (a := (x', y)) (b := (x, y)) ?_).le
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm, dist_eq_norm]
  exact hx.trans_lt hr.2

/-- The same for the norms `‖·‖_N` of the test functions `Φ(x,·)`. -/
lemma Family.uniform_cnorm (F : Family U K L Φ) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x x', ‖x - x'‖ ≤ δ →
      cnorm N (F.slice x' - F.slice x : Test U) ≤ η := by
  have := eventually_all.2 fun α : {α : Fin n → ℕ // order α ≤ N} => (F.W (word α.1)).uniform hη
  filter_upwards [this] with δ h x x' hx
  refine cnorm_le fun α hα y => ?_
  rw [D, W_sub]
  exact h ⟨α, hα⟩ x x' hx y

/-- `x ↦ T(Φ(x,·))` is continuous. -/
lemma Family.continuous (F : Family U K L Φ) (T : Distr U) : Continuous fun x => T (F.slice x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_apply T F.cL F.sub (.of_forall fun x' y hy => ?_) fun N => ?_
  · rw [F.slice_apply, F.slice_apply, F.zero _ _ (.inr hy), F.zero _ _ (.inr hy)]
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, h, hδ⟩ := ((F.uniform_cnorm N (half_pos hη)).and self_mem_nhdsWithin).exists
  filter_upwards [ball_mem_nhds x hδ] with x' hx'
  rw [Real.dist_0_eq_abs, abs_of_nonneg (cnorm_nonneg _ _)]
  refine (h x x' ?_).trans_lt (half_lt_self hη)
  rw [← dist_eq_norm, dist_comm]; exact (mem_ball.1 hx').le

lemma W_sum {ι : Type*} (s : Finset ι) (φ : ι → Test U) (w : List (Fin n)) (y : E) :
    W w (∑ i ∈ s, φ i : Test U) y = ∑ i ∈ s, W w (φ i) y := by
  induction s using Finset.cons_induction with
  | empty => simpa using congrFun (W_zero_fun (E := E) w) y
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    exact congrFun (W_add' (φ a).smooth (∑ i ∈ s, φ i : Test U).smooth w) y

section integral
variable [FiniteDimensional ℝ E] [MeasureSpace E]

/-- The Riemann sum `hⁿ ∑_k Φ(hk,·)` as a test function. -/
noncomputable def Family.sum (F : Family U K L Φ) (h : ℝ) : Test U :=
  ((h ^ n * cellVol E : ℝ) : ℂ) • ∑ᶠ k : Fin n → ℤ, F.slice (node h k)

omit [MeasureSpace E] in
lemma Family.finite (F : Family U K L Φ) {h : ℝ} (hh : 0 < h) :
    (Function.support fun k : Fin n → ℤ => F.slice (node h k)).Finite :=
  (finite_nodes hh F.cK).subset fun k hk => by
    by_contra H; exact hk (F.slice_zero H)

omit [MeasureSpace E] in
lemma finsum_map {M : Type*} [AddCommMonoid M] (F : Family U K L Φ) {h : ℝ} (hh : 0 < h)
    (f : Test U → M) (h0 : f 0 = 0) : ∑ᶠ k : Fin n → ℤ, f (F.slice (node h k)) =
      ∑ k ∈ (F.finite hh).toFinset, f (F.slice (node h k)) :=
  finsum_eq_sum_of_support_subset _ fun k hk => by
    simp only [Finite.coe_toFinset, Function.mem_support]
    intro H; exact hk (by simp [H, h0])

lemma Family.W_sum (F : Family U K L Φ) {h : ℝ} (hh : 0 < h) (w : List (Fin n)) (y : E) :
    Partial.W w (F.sum h) y = riemann h fun x => Partial.W w (Φ x) y := by
  have e1 := finsum_map F hh id rfl
  have e2 := finsum_map F hh (fun φ => Partial.W w φ y) (congrFun (W_zero_fun (E := E) w) y)
  simp only [id] at e1
  unfold Family.sum riemann
  refine (congrFun (W_const_smul _ _ w) y).trans ?_
  rw [Pi.smul_apply, smul_eq_mul, e1, Exchange.W_sum]
  exact congrArg _ e2.symm

/-- `T` is linear, so it can be exchanged with the sums. -/
lemma Family.apply_sum (F : Family U K L Φ) (T : Distr U) {h : ℝ} (hh : 0 < h) :
    T (F.sum h) = riemann h fun x => T (F.slice x) := by
  have e1 := finsum_map F hh id rfl
  have e2 := finsum_map F hh T (map_zero T.1)
  simp only [id] at e1
  rw [Family.sum, riemann, map_smul, e1, map_sum, smul_eq_mul, e2]

variable [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The sums converge to the integral, uniformly in `y`. -/
lemma Family.tendsto_riemann (F : Family U K L Φ) :
    TendstoUniformly (fun (j : ℕ) y => riemann (1 / ((j : ℝ) + 1)) fun x => Φ x y)
      (fun y => ∫ x, Φ x y) atTop :=
  RiemannSums.tendsto_riemann F.cK (fun _ => F.smooth.continuous.comp
    (continuous_id.prodMk continuous_const)) (fun y x hx => F.zero x y (.inl hx))
    fun _ hη => F.uniform hη

/-- The integral `y ↦ ∫ Φ(x,y) dx` is smooth, and its derivatives are the integrals of the
derivatives, because the derivatives of the Riemann sums converge uniformly. -/
theorem Family.integral_smooth (F : Family U K L Φ) :
    ContDiff ℝ ∞ (fun y => ∫ x, Φ x y) ∧
      ∀ w : List (Fin n), Partial.W w (fun y => ∫ x, Φ x y) = fun y => ∫ x, Partial.W w (Φ x) y := by
  refine TestMetric.limit_smooth (f := fun j : ℕ => (F.sum (1 / ((j : ℝ) + 1)) : E → ℂ))
    (g := fun w y => ∫ x, Partial.W w (Φ x) y) (fun j => (F.sum _).smooth) fun w => ?_
  have : (fun (j : ℕ) => Partial.W w (F.sum (1 / ((j : ℝ) + 1)))) = fun (j : ℕ) y =>
      riemann (1 / ((j : ℝ) + 1)) fun x => Partial.W w (Φ x) y := by
    ext j y; exact F.W_sum (by positivity) w y
  rw [this]
  exact (F.W w).tendsto_riemann

/-- The test function `∫ Φ(x,·) dx`. -/
noncomputable def Family.integral (F : Family U K L Φ) : Test U :=
  mkTest (fun y => ∫ x, Φ x y) F.integral_smooth.1.contDiffOn L F.cL F.sub fun y hy =>
    integral_eq_zero_of_ae (.of_forall fun x => F.zero x y (.inr hy))

@[simp] lemma Family.integral_apply (F : Family U K L Φ) (y : E) : F.integral y = ∫ x, Φ x y := rfl

/-- Step 2. `∫ T(Φ(x,·)) dx = T(∫ Φ(x,·) dx)`. -/
theorem Family.exchange (F : Family U K L Φ) (T : Distr U) :
    ∫ x, T (F.slice x) = T F.integral := by
  let h (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hp (j : ℕ) : 0 < h j := by positivity
  -- The sums converge as test functions.
  have t1 : Tendsto (fun j => T (F.sum (h j))) atTop (𝓝 (T F.integral)) := by
    refine tendsto_apply T F.cL F.sub (.of_forall fun j y hy => ?_) fun N => ?_
    · have h1 := F.W_sum (hp j) [] y
      simp only [W_nil] at h1
      rw [h1, F.integral_apply]
      simp [riemann, fun x => F.zero x y (.inr hy)]
    · rw [Metric.tendsto_nhds]
      intro η hη
      have := eventually_all.2 fun α : {α : Fin n → ℕ // order α ≤ N} =>
        Metric.tendstoUniformly_iff.1 (F.W (word α.1)).tendsto_riemann (η / 2) (half_pos hη)
      filter_upwards [this] with j hj
      rw [Real.dist_0_eq_abs, abs_of_nonneg (cnorm_nonneg _ _)]
      refine (cnorm_le fun α hα y => ?_).trans_lt (half_lt_self hη)
      rw [D, W_sub, F.W_sum (hp j), ← dist_eq_norm, dist_comm]
      have e : Partial.W (word α) F.integral y = ∫ x, Partial.W (word α) (Φ x) y :=
        congrFun (F.integral_smooth.2 (word α)) y
      rw [e]
      exact (hj ⟨α, hα⟩ y).le
  -- The sums `hⁿ ∑ T(Φ(hk,·))` converge to the integral of a continuous function.
  have t2 : Tendsto (fun j => T (F.sum (h j))) atTop (𝓝 (∫ x, T (F.slice x))) := by
    have cg := F.continuous T
    have z (x : E) (hx : x ∉ K) : T (F.slice x) = 0 := by rw [F.slice_zero hx]; exact map_zero T.1
    have hc : HasCompactSupport fun x => T (F.slice x) := HasCompactSupport.intro F.cK z
    simp only [fun j => F.apply_sum T (hp j)]
    refine (RiemannSums.tendsto_riemann (Y := Unit) (g := fun _ x => T (F.slice x)) F.cK
      (fun _ => cg) (fun _ => z) fun η hη => ?_).tendsto_at ()
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous cg) η hη
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr x x' hx _
    rw [← dist_eq_norm]
    refine (hu ?_).le
    rw [dist_comm, dist_eq_norm]; exact hx.trans_lt hr.2
  exact tendsto_nhds_unique t2 t1

/-- Step 2 in the words of the text: `Φ` is smooth on `V × U` and `0` outside of a compact subset of
`V × U`. Then each `Φ(x,·)` with `x ∈ V` and `∫_V Φ(x,·) dx` are test functions on `U`, and `T` can be
exchanged with the integral. -/
theorem exchange {V : Opens E} (hs : ContDiffOn ℝ ∞ (fun p : E × E => Φ p.1 p.2) (V ×ˢ U : Set (E × E)))
    {C : Set (E × E)} (hC : IsCompact C) (hsub : C ⊆ (V ×ˢ U : Set (E × E)))
    (h0 : ∀ x y, (x, y) ∉ C → Φ x y = 0) (T : Distr U) :
    ∃ (h1 : ∀ x, Φ x ∈ testSpace U) (h2 : (fun y => ∫ x in V, Φ x y) ∈ testSpace U),
      ∫ x in V, T ⟨Φ x, h1 x⟩ = T ⟨_, h2⟩ := by
  have F : Family U (Prod.fst '' C) (Prod.snd '' C) Φ := by
    refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, hC.image continuous_fst, hC.image continuous_snd,
      ?_, fun x y h => h0 x y fun H => ?_⟩
    · by_cases hp : p ∈ C
      · exact hs.contDiffAt ((V.isOpen.prod U.isOpen).mem_nhds (hsub hp))
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hp) fun q hq => h0 _ _ hq)
    · rintro _ ⟨p, hp, rfl⟩; exact (hsub hp).2
    · exact h.elim (fun h => h ⟨_, H, rfl⟩) fun h => h ⟨_, H, rfl⟩
  have off (x : E) (hx : x ∉ (V : Set E)) : x ∉ Prod.fst '' C := by
    rintro ⟨p, hp, rfl⟩; exact hx (hsub hp).1
  have e : (fun y => ∫ x in V, Φ x y) = F.integral := funext fun y =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => F.zero x y (.inl (off x hx))
  refine ⟨fun x => (F.slice x).2, e ▸ F.integral.2, ?_⟩
  have e' : (⟨_, e ▸ F.integral.2⟩ : Test U) = F.integral := Subtype.ext e
  refine Eq.trans ?_ ((F.exchange T).trans (congrArg T e'.symm))
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    (congrArg T (F.slice_zero (off x hx))).trans (map_zero T.1)

end integral
end Arche.Lessons.Distributions.Exchange
