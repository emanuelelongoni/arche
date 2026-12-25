import Arche.Lessons.First.W5Operators.NotAttained
import Arche.Lessons.First.W5Operators.NullSequences
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.StickInTheDark

/-!
Certificates for the drills of `library/drills/dev.ana.operators.dual-norm.stick-in-the-dark.yaml`.

`StrongDual 𝕜 V` is the space `V*` of the bounded linear maps from `V` to the numbers, with the
norm of maps. The numbers `𝕜` are `ℝ` or `ℂ`, and `ℝ` where the drill speaks of the plane or of real
numbers. The plane `ℝ × ℝ` has the largest size of an entry as length, `WithLp 1 (ℝ × ℝ)` the sum of
the sizes, and `WithLp 2 (ℝ × ℝ)` the usual length.
-/

open Filter Topology WithLp
open Arche.Lessons.First.W5Operators
open scoped ZeroAtInfty

universe u v

/-! ### The plane with three lengths -/

/-- A bound that is reached at a vector of length at most `1` is the norm. -/
theorem norm_eq_of {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (f : V →L[𝕜] W) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : V) (hx : ‖x‖ ≤ 1) (hf : C ≤ ‖f x‖) : ‖f‖ = C :=
  le_antisymm (f.opNorm_le_bound hC h)
    (hf.trans ((f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg f) hx)))

/-- The map `a x + b y` on the plane with the largest size of an entry as length. -/
noncomputable def formMax (a b : ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The map `a x + b y` on the plane with the sum of the sizes of the entries as length. -/
noncomputable def formSum (a b : ℝ) : StrongDual ℝ (WithLp 1 (ℝ × ℝ)) :=
  (formMax a b).comp (prodContinuousLinearEquiv 1 ℝ ℝ ℝ : WithLp 1 (ℝ × ℝ) →L[ℝ] ℝ × ℝ)

/-- The map `a x + b y` on the plane with the usual length. -/
noncomputable def formUsual (a b : ℝ) : StrongDual ℝ (WithLp 2 (ℝ × ℝ)) :=
  (formMax a b).comp (prodContinuousLinearEquiv 2 ℝ ℝ ℝ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ)

theorem formMax_apply (a b x y : ℝ) : formMax a b (x, y) = a * x + b * y := rfl

theorem formSum_apply (a b x y : ℝ) : formSum a b (toLp 1 (x, y)) = a * x + b * y := rfl

theorem formUsual_apply (a b x y : ℝ) : formUsual a b (toLp 2 (x, y)) = a * x + b * y := rfl

theorem length_max (x y : ℝ) : ‖(x, y)‖ = max |x| |y| := rfl

theorem length_sum (x y : ℝ) : ‖toLp 1 (x, y)‖ = |x| + |y| := prod_norm_eq_of_L1 _

theorem length_usual (x y : ℝ) : ‖toLp 2 (x, y)‖ = √(x ^ 2 + y ^ 2) := by
  rw [prod_norm_eq_of_L2]
  simp

/-- For the largest size of an entry the norm of `a x + b y` is `|a| + |b|`. -/
theorem norm_formMax (a b : ℝ) : ‖formMax a b‖ = |a| + |b| := by
  refine norm_eq_of _ (by positivity) (fun p => ?_) (SignType.sign a, SignType.sign b) ?_ ?_
  · obtain ⟨x, y⟩ := p
    rw [formMax_apply, length_max, Real.norm_eq_abs, add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have h : ∀ c : ℝ, |((SignType.sign c : SignType) : ℝ)| ≤ 1 := fun c => by
      rcases lt_trichotomy c 0 with h | h | h <;> simp [h]
    exact max_le (h a) (h b)
  · rw [formMax_apply, self_mul_sign, self_mul_sign]
    exact le_abs_self _

/-- For the sum of the sizes the norm of `a x + b y` is the larger one of `|a|` and `|b|`. -/
theorem norm_formSum (a b : ℝ) : ‖formSum a b‖ = max |a| |b| := by
  have bound : ∀ p, ‖formSum a b p‖ ≤ max |a| |b| * ‖p‖ := by
    rintro ⟨x, y⟩
    rw [formSum_apply, length_sum, Real.norm_eq_abs, mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  rcases le_total |a| |b| with h | h
  · exact norm_eq_of _ (by positivity) bound (toLp 1 (0, 1)) (by simp)
      (by simp [formSum_apply, h])
  · exact norm_eq_of _ (by positivity) bound (toLp 1 (1, 0)) (by simp)
      (by simp [formSum_apply, h])

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/three-lengths`. The norm of
`f(x, y) = 3x - 4y` is `7` for the largest size of an entry, `4` for the sum of the sizes and `5` for
the usual length. The vectors `(1, -1)`, `(0, -1)` and `(3/5, -4/5)` of the explanation have the
length `1` and reach it. -/
theorem three_lengths :
    ((∀ x y : ℝ, ‖(x, y)‖ = max |x| |y| ∧ formMax 3 (-4) (x, y) = 3 * x - 4 * y) ∧
      ‖formMax 3 (-4)‖ = 7 ∧ ‖((1, -1) : ℝ × ℝ)‖ = 1 ∧ formMax 3 (-4) (1, -1) = 7) ∧
    ((∀ x y : ℝ, ‖toLp 1 (x, y)‖ = |x| + |y| ∧
        formSum 3 (-4) (toLp 1 (x, y)) = 3 * x - 4 * y) ∧
      ‖formSum 3 (-4)‖ = 4 ∧ ‖toLp 1 ((0, -1) : ℝ × ℝ)‖ = 1 ∧
      formSum 3 (-4) (toLp 1 (0, -1)) = 4) ∧
    ((∀ x y : ℝ, ‖toLp 2 (x, y)‖ = √(x ^ 2 + y ^ 2) ∧
        formUsual 3 (-4) (toLp 2 (x, y)) = 3 * x - 4 * y) ∧
      ‖formUsual 3 (-4)‖ = 5 ∧ ‖toLp 2 ((3 / 5, -(4 / 5)) : ℝ × ℝ)‖ = 1 ∧
      formUsual 3 (-4) (toLp 2 (3 / 5, -(4 / 5))) = 5) := by
  have h1 : ‖toLp 2 ((3 / 5, -(4 / 5)) : ℝ × ℝ)‖ = 1 := by
    rw [length_usual]; norm_num
  have h2 : formUsual 3 (-4) (toLp 2 (3 / 5, -(4 / 5))) = 5 := by
    rw [formUsual_apply]; norm_num
  refine ⟨⟨fun x y => ⟨length_max x y, by rw [formMax_apply]; ring⟩, ?_, ?_, ?_⟩,
    ⟨fun x y => ⟨length_sum x y, by rw [formSum_apply]; ring⟩, ?_, ?_, ?_⟩,
    ⟨fun x y => ⟨length_usual x y, by rw [formUsual_apply]; ring⟩, ?_, h1, h2⟩⟩
  · rw [norm_formMax]; norm_num
  · rw [length_max]; norm_num
  · rw [formMax_apply]; norm_num
  · rw [norm_formSum]; norm_num
  · rw [length_sum]; norm_num
  · rw [formSum_apply]; norm_num
  · refine norm_eq_of _ (by norm_num) ?_ _ h1.le (by rw [h2]; norm_num)
    rintro ⟨x, y⟩
    rw [formUsual_apply, length_usual, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (4 * x + 3 * y)]

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/many-honest-ones`. With the sum of the sizes
of the entries as length, `(0, 2)` has the length `2`, and the norm of `ax + by` is the larger one of
`|a|` and `|b|`. All four maps show `2` for `(0, 2)`. The norms of `y`, `x + y` and `-x + y` are `1`.
The norm of `2x + y` is `2`, so not at most `1`, and it shows `2` for `(1, 0)`, which has the
length `1`. -/
theorem many_honest_ones :
    (∀ x y : ℝ, ‖toLp 1 (x, y)‖ = |x| + |y|) ∧ ‖toLp 1 ((0, 2) : ℝ × ℝ)‖ = 2 ∧
    (∀ a b x y : ℝ, formSum a b (toLp 1 (x, y)) = a * x + b * y) ∧
    (∀ a b : ℝ, ‖formSum a b‖ = max |a| |b|) ∧
    (‖formSum 0 1‖ = 1 ∧ formSum 0 1 (toLp 1 (0, 2)) = 2) ∧
    (‖formSum 1 1‖ = 1 ∧ formSum 1 1 (toLp 1 (0, 2)) = 2) ∧
    (‖formSum (-1) 1‖ = 1 ∧ formSum (-1) 1 (toLp 1 (0, 2)) = 2) ∧
    (‖formSum 2 1‖ = 2 ∧ ¬ ‖formSum 2 1‖ ≤ 1 ∧ formSum 2 1 (toLp 1 (0, 2)) = 2 ∧
      formSum 2 1 (toLp 1 (1, 0)) = 2 ∧ ‖toLp 1 ((1, 0) : ℝ × ℝ)‖ = 1) := by
  refine ⟨length_sum, ?_, formSum_apply, norm_formSum, ?_⟩
  · rw [length_sum]; norm_num
  · simp only [norm_formSum, formSum_apply, length_sum]
    norm_num

/-! ### Extending -/

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/the-free-number`. The values at `(1, 0)` of
the linear maps `f` of the plane with `f(t, t) = 2t` and `|f(v)| ≤ 2‖v‖`, for the largest size of an
entry as length, are exactly the numbers from `0` to `2`. So `0` is the smallest and `2` the largest.
The two ends belong to `f = 2y` and to `f = 2x`, and to no other such map. For `f = ax + by` the
conditions say `a + b = 2` and `|a| + |b| ≤ 2`. -/
theorem the_free_number :
    let F : Set ((ℝ × ℝ) →ₗ[ℝ] ℝ) := {f | (∀ t : ℝ, f (t, t) = 2 * t) ∧ ∀ v, |f v| ≤ 2 * ‖v‖}
    IsLeast ((fun f => f (1, 0)) '' F) 0 ∧ IsGreatest ((fun f => f (1, 0)) '' F) 2 ∧
    (fun f => f (1, 0)) '' F = Set.Icc 0 2 ∧
    (∀ f ∈ F, (f (1, 0) = 0 ↔ ∀ x y, f (x, y) = 2 * y) ∧
      (f (1, 0) = 2 ↔ ∀ x y, f (x, y) = 2 * x)) ∧
    ∀ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (a b : ℝ), (∀ x y, f (x, y) = a * x + b * y) →
      (f ∈ F ↔ a + b = 2 ∧ |a| + |b| ≤ 2) := by
  intro F
  have key : ∀ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (a b : ℝ), (∀ x y, f (x, y) = a * x + b * y) →
      (f ∈ F ↔ a + b = 2 ∧ |a| + |b| ≤ 2) := by
    intro f a b hf
    have e : ∀ v, f v = formMax a b v := fun v => hf v.1 v.2
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by have := h1 1; rw [hf] at this; linarith, ?_⟩
      rw [← norm_formMax]
      exact (formMax a b).opNorm_le_bound (by norm_num) fun v => by rw [← e]; exact h2 v
    · rintro ⟨h1, h2⟩
      refine ⟨fun t => by rw [hf, ← add_mul, h1], fun v => ?_⟩
      rw [e]
      refine ((formMax a b).le_opNorm v).trans ?_
      rw [norm_formMax]
      gcongr
  have form : ∀ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (x y : ℝ), f (x, y) = f (1, 0) * x + f (0, 1) * y := by
    intro f x y
    have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have image : (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f (1, 0)) '' F = Set.Icc 0 2 := by
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨h1, h2⟩ := (key f _ _ (form f)).1 hf
      have h3 := le_abs_self (f (1, 0))
      have h4 := neg_abs_le (f (1, 0))
      have h5 := le_abs_self (f (0, 1))
      have h6 := abs_nonneg (f (0, 1))
      constructor <;> dsimp only <;> linarith
    · rintro ⟨h0, h2⟩
      refine ⟨(formMax a (2 - a)).toLinearMap, (key _ a (2 - a) fun x y => rfl).2 ⟨by ring, ?_⟩, ?_⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith
      · change a * 1 + (2 - a) * 0 = a
        ring
  refine ⟨?_, ?_, image, fun f hf => ?_, key⟩
  · rw [image]; exact isLeast_Icc (by norm_num)
  · rw [image]; exact isGreatest_Icc (by norm_num)
  · have h1 := ((key f _ _ (form f)).1 hf).1
    refine ⟨⟨fun h x y => ?_, fun h => by rw [h]; ring⟩, ⟨fun h x y => ?_, fun h => by rw [h]; ring⟩⟩
    · rw [form f, h, show f (0, 1) = 2 by linarith]; ring
    · rw [form f, h, show f (0, 1) = 0 by linarith]; ring

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/same-sizes`. In every real normed space:
if `|f(x)| = |f(y)|` for every bounded linear map `f` to the numbers, then `‖x‖ = ‖y‖`, and `x = y` or
`x = -y`. The converse of the second statement holds too, so that nothing more follows. In every real
normed space but `{0}` there are such `x` and `y` with `x ≠ y`, namely `y = -x`; and there are vectors
without the property, so that something does follow. The length is the largest `|f(x)|` with
`‖f‖ ≤ 1`, and for each `f` one of the numbers `f(x - y)` and `f(x + y)` is `0`. -/
theorem same_sizes :
    (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V),
      ((∀ f : StrongDual ℝ V, |f x| = |f y|) ↔ x = y ∨ x = -y) ∧
      ((∀ f : StrongDual ℝ V, |f x| = |f y|) →
        ‖x‖ = ‖y‖ ∧ ∀ f : StrongDual ℝ V, f (x - y) = 0 ∨ f (x + y) = 0) ∧
      IsGreatest {c : ℝ | ∃ f : StrongDual ℝ V, ‖f‖ ≤ 1 ∧ |f x| = c} ‖x‖) ∧
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V],
      (∃ x y : V, (∀ f : StrongDual ℝ V, |f x| = |f y|) ∧ y = -x ∧ x ≠ y) ∧
      ∃ x y : V, ¬ ∀ f : StrongDual ℝ V, |f x| = |f y| := by
  have main : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V),
      (∀ f : StrongDual ℝ V, |f x| = |f y|) ↔ x = y ∨ x = -y := by
    intro V _ _ x y
    constructor
    · intro h
      have zero : ∀ f : StrongDual ℝ V, f (x - y) = 0 ∨ f (x + y) = 0 := fun f => by
        rw [map_sub, map_add, sub_eq_zero, add_eq_zero_iff_eq_neg]
        exact abs_eq_abs.1 (h f)
      by_contra hne
      rw [not_or, ← sub_eq_zero, ← add_eq_zero_iff_eq_neg] at hne
      obtain ⟨f, -, hf⟩ := DualNorm.exists_functional (𝕜 := ℝ) hne.1
      obtain ⟨g, -, hg⟩ := DualNorm.exists_functional (𝕜 := ℝ) hne.2
      have hf0 : f (x - y) ≠ 0 := by rw [hf]; exact norm_ne_zero_iff.2 hne.1
      have hg0 : g (x + y) ≠ 0 := by rw [hg]; exact norm_ne_zero_iff.2 hne.2
      have hf1 := (zero f).resolve_left hf0
      have hg1 := (zero g).resolve_right hg0
      rcases zero (f + g) with h | h <;> rw [add_apply] at h
      · exact hf0 (by rwa [hg1, add_zero] at h)
      · exact hg0 (by rwa [hf1, zero_add] at h)
    · rintro (rfl | rfl) f
      · rfl
      · rw [map_neg, abs_neg]
  refine ⟨fun V _ _ x y => ⟨main V x y, fun h => ⟨?_, fun f => ?_⟩,
    DualNorm.norm_isGreatest (𝕜 := ℝ) x⟩, fun V _ _ _ => ?_⟩
  · rcases (main V x y).1 h with rfl | rfl
    · rfl
    · exact norm_neg y
  · rw [map_sub, map_add, sub_eq_zero, add_eq_zero_iff_eq_neg]
    exact abs_eq_abs.1 (h f)
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    refine ⟨⟨x, -x, (main V _ _).2 (Or.inr (neg_neg x).symm), rfl, fun h => hx ?_⟩, x, 0, fun h => ?_⟩
    · have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · rcases (main V _ _).1 h with h | h
      · exact hx h
      · exact hx (by rw [h, neg_zero])

/-! ### Is there a best vector? -/

section Null

variable {𝕜 : Type*} [RCLike 𝕜]

theorem entry_le (x : C₀(ℕ, 𝕜)) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := x.toBCF.norm_coe_le_norm n

theorem tendsto_zero (x : C₀(ℕ, 𝕜)) : Tendsto (fun n => x n) atTop (𝓝 0) := by
  have h := x.zero_at_infty'
  rwa [cocompact_eq_atTop] at h

theorem length_le {x : C₀(ℕ, 𝕜)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖x n‖ ≤ C) : ‖x‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := x.toBCF) hC).2 h

/-- The length is the largest size of an entry. -/
theorem length_isGreatest (x : C₀(ℕ, 𝕜)) : IsGreatest (Set.range fun n => ‖x n‖) ‖x‖ := by
  refine ⟨?_, by rintro _ ⟨n, rfl⟩; exact entry_le x n⟩
  by_cases h0 : ∀ n, x n = 0
  · exact ⟨0, le_antisymm (entry_le x 0) (length_le (norm_nonneg _) fun n => by simp [h0])⟩
  push Not at h0
  obtain ⟨k, hk⟩ := h0
  have ev : ∀ᶠ n in atTop, ‖x n‖ < ‖x k‖ := by
    have := (tendsto_zero x).norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (norm_pos_iff.2 hk)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  obtain ⟨m, -, hm⟩ := (Finset.range (N + k + 1)).exists_max_image (fun n => ‖x n‖) ⟨0, by simp⟩
  refine ⟨m, le_antisymm (entry_le x m) (length_le (norm_nonneg _) fun n => ?_)⟩
  by_cases hn : n < N + k + 1
  · exact hm n (Finset.mem_range.2 hn)
  · exact (hN n (by omega)).le.trans (hm k (Finset.mem_range.2 (by omega)))

theorem term_le (c : ℕ → 𝕜) (x : C₀(ℕ, 𝕜)) (n : ℕ) : ‖c n * x n‖ ≤ ‖c n‖ * ‖x‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (entry_le x n) (norm_nonneg _)

theorem summable_norm {c : ℕ → 𝕜} (hc : Summable fun n => ‖c n‖) (x : C₀(ℕ, 𝕜)) :
    Summable fun n => ‖c n * x n‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (term_le c x) (hc.mul_right _)

/-- The map `f(x) = c₀ x₀ + c₁ x₁ + ⋯` on the sequences that go to `0`, for factors `cₙ` whose sizes
have a finite sum. -/
noncomputable def series (c : ℕ → 𝕜) (hc : Summable fun n => ‖c n‖) : StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n, c n * x n
      map_add' := fun x y => by
        rw [← (summable_norm hc x).of_norm.tsum_add (summable_norm hc y).of_norm]
        exact tsum_congr fun n => mul_add _ _ _
      map_smul' := fun t x => by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun n => mul_left_comm _ _ _ }
    (∑' n, ‖c n‖) fun x => by
      refine (norm_tsum_le_tsum_norm (summable_norm hc x)).trans ?_
      rw [← tsum_mul_right]
      exact (summable_norm hc x).tsum_le_tsum (term_le c x) (hc.mul_right _)

theorem series_apply (c : ℕ → 𝕜) (hc : Summable fun n => ‖c n‖) (x : C₀(ℕ, 𝕜)) :
    series c hc x = ∑' n, c n * x n := rfl

/-- The entries of size `1` that make the terms at the places in `S` help each other, and `0` at all
other places and where the factor is `0`. -/
noncomputable def signs (c : ℕ → 𝕜) (S : Finset ℕ) : C₀(ℕ, 𝕜) where
  toFun n := if n ∈ S then (‖c n‖ : 𝕜) / c n else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (S.sup id)] with n hn
    exact (ite_eq_right fun h => absurd (Finset.le_sup (f := id) h) (not_le.2 hn)).symm

theorem signs_apply (c : ℕ → 𝕜) (S : Finset ℕ) (n : ℕ) :
    signs c S n = if n ∈ S then (‖c n‖ : 𝕜) / c n else 0 := rfl

theorem length_signs (c : ℕ → 𝕜) (S : Finset ℕ) : ‖signs c S‖ ≤ 1 := by
  refine length_le zero_le_one fun n => ?_
  rw [signs_apply]
  split_ifs
  · rw [norm_div, RCLike.norm_ofReal, abs_norm]; exact div_self_le_one _
  · simp

theorem series_signs (c : ℕ → 𝕜) (hc : Summable fun n => ‖c n‖) (S : Finset ℕ) :
    ‖series c hc (signs c S)‖ = ∑ n ∈ S, ‖c n‖ := by
  have : series c hc (signs c S) = ((∑ n ∈ S, ‖c n‖ : ℝ) : 𝕜) := by
    rw [series_apply, tsum_eq_sum (s := S) fun n hn => by
      rw [signs_apply, ite_eq_right hn, mul_zero], RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [signs_apply, ite_eq_left hn]
    by_cases h : c n = 0
    · simp [h]
    · exact mul_div_cancel₀ _ h
  rw [this, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

/-- The norm is the sum of the sizes of the factors. -/
theorem norm_series (c : ℕ → 𝕜) (hc : Summable fun n => ‖c n‖) :
    ‖series c hc‖ = ∑' n, ‖c n‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (tsum_nonneg fun _ => norm_nonneg _) _)
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N => ?_)
  rw [← series_signs c hc]
  exact ((series c hc).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (length_signs _ _))

/-- A vector of length at most `1` that reaches the norm has an entry of size `1` wherever the factor
is not `0`. -/
theorem size_one {c : ℕ → 𝕜} (hc : Summable fun n => ‖c n‖) {x : C₀(ℕ, 𝕜)} (hx : ‖x‖ ≤ 1)
    (h : ‖series c hc x‖ = ‖series c hc‖) (n : ℕ) (hn : c n ≠ 0) : ‖x n‖ = 1 := by
  by_contra hne
  have lt : ‖x n‖ < 1 := lt_of_le_of_ne ((entry_le x n).trans hx) hne
  refine absurd h (ne_of_lt ?_)
  rw [norm_series]
  refine (norm_tsum_le_tsum_norm (summable_norm hc x)).trans_lt ?_
  refine (summable_norm hc x).tsum_lt_tsum (i := n) (fun k => ?_) ?_ hc
  · exact (term_le c x k).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  · rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hn) lt

/-- The norm is reached exactly if only finitely many factors are not `0`. -/
theorem reached_iff (c : ℕ → 𝕜) (hc : Summable fun n => ‖c n‖) :
    (∃ x, ‖x‖ ≤ 1 ∧ ‖series c hc x‖ = ‖series c hc‖) ↔ (Function.support c).Finite := by
  constructor
  · rintro ⟨x, hx, h⟩
    have ev : ∀ᶠ n in atTop, ‖x n‖ < 1 := by
      have := (tendsto_zero x).norm
      rw [norm_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 ev
    refine (Set.finite_lt_nat N).subset fun n hn => ?_
    by_contra hlt
    exact (hN n (not_lt.1 hlt)).ne (size_one hc hx h n hn)
  · intro hS
    refine ⟨signs c hS.toFinset, length_signs _ _, ?_⟩
    rw [series_signs, norm_series, tsum_eq_sum fun n hn => ?_]
    simpa using hn

end Null

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/who-reaches-it`. The sequences go to `0`, are
real or complex and are numbered from `0`, so that `x₁` is `x 0`; the length is the largest size of
an entry. Every bounded linear map with the values `x₁` or `x₁ - x₂` reaches its norm, `1` or `2`, at
the vector `(1, 0, 0, …)` or `(1, -1, 0, …)`. A bounded linear map whose values are the sums
`x₁ + x₂/3 + x₃/9 + ⋯` or `x₁ - x₂/2 + x₃/4 - ⋯` has the norm `3/2` or `2` and does not reach it. All four
maps exist. A vector of length at most `1` that reaches the norm of one of the last two would have
only entries of size `1`; more generally a map `∑ cₙ xₙ` reaches its norm exactly if only finitely
many `cₙ` are not `0`. -/
theorem who_reaches_it (𝕜 : Type u) [RCLike 𝕜] :
    (∀ x : C₀(ℕ, 𝕜), Tendsto (fun n => x n) atTop (𝓝 0) ∧
      IsGreatest (Set.range fun n => ‖x n‖) ‖x‖) ∧
    (∀ u : ℕ → 𝕜, Tendsto u atTop (𝓝 0) → ∃ x : C₀(ℕ, 𝕜), ⇑x = u) ∧
    ((∃ f : StrongDual 𝕜 C₀(ℕ, 𝕜), ∀ x, f x = x 0) ∧
      ∀ f : StrongDual 𝕜 C₀(ℕ, 𝕜), (∀ x, f x = x 0) → ‖f‖ = 1 ∧
        ∃ x : C₀(ℕ, 𝕜), (⇑x = fun n => if n = 0 then 1 else 0) ∧ ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖) ∧
    ((∃ f : StrongDual 𝕜 C₀(ℕ, 𝕜), ∀ x, f x = x 0 - x 1) ∧
      ∀ f : StrongDual 𝕜 C₀(ℕ, 𝕜), (∀ x, f x = x 0 - x 1) → ‖f‖ = 2 ∧
        ∃ x : C₀(ℕ, 𝕜), (⇑x = fun n => if n = 0 then 1 else if n = 1 then -1 else 0) ∧
          ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖) ∧
    ((∃ f : StrongDual 𝕜 C₀(ℕ, 𝕜), ∀ x, HasSum (fun n => (1 / 3 : 𝕜) ^ n * x n) (f x)) ∧
      ∀ f : StrongDual 𝕜 C₀(ℕ, 𝕜), (∀ x, HasSum (fun n => (1 / 3 : 𝕜) ^ n * x n) (f x)) →
        ‖f‖ = 3 / 2 ∧ ¬ ∃ x : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖) ∧
    ((∃ f : StrongDual 𝕜 C₀(ℕ, 𝕜), ∀ x, HasSum (fun n => (-1 / 2 : 𝕜) ^ n * x n) (f x)) ∧
      ∀ f : StrongDual 𝕜 C₀(ℕ, 𝕜), (∀ x, HasSum (fun n => (-1 / 2 : 𝕜) ^ n * x n) (f x)) →
        ‖f‖ = 2 ∧ ¬ ∃ x : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖) ∧
    (∀ (c : ℕ → 𝕜) (hc : Summable fun n => ‖c n‖),
      (∀ x, HasSum (fun n => c n * x n) (series c hc x)) ∧ ‖series c hc‖ = ∑' n, ‖c n‖ ∧
      (∀ x : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 → ‖series c hc x‖ = ‖series c hc‖ → ∀ n, c n ≠ 0 → ‖x n‖ = 1) ∧
      ((∃ x, ‖x‖ ≤ 1 ∧ ‖series c hc x‖ = ‖series c hc‖) ↔ (Function.support c).Finite)) := by
  have mk : ∀ u : ℕ → 𝕜, Tendsto u atTop (𝓝 0) → ∃ x : C₀(ℕ, 𝕜), ⇑x = u := fun u h =>
    ⟨{ toFun := u
       continuous_toFun := continuous_of_discreteTopology
       zero_at_infty' := by rwa [cocompact_eq_atTop] }, rfl⟩
  have sums : ∀ (c : ℕ → 𝕜) (hc : Summable fun n => ‖c n‖) (x : C₀(ℕ, 𝕜)),
      HasSum (fun n => c n * x n) (series c hc x) := fun c hc x =>
    (summable_norm hc x).of_norm.hasSum
  -- the maps with a geometric series
  have geo : ∀ (q : 𝕜) (r : ℝ), ‖q‖ = r → 0 < r → r < 1 →
      (∃ f : StrongDual 𝕜 C₀(ℕ, 𝕜), ∀ x, HasSum (fun n => q ^ n * x n) (f x)) ∧
      ∀ f : StrongDual 𝕜 C₀(ℕ, 𝕜), (∀ x, HasSum (fun n => q ^ n * x n) (f x)) →
        ‖f‖ = (1 - r)⁻¹ ∧ ¬ ∃ x : C₀(ℕ, 𝕜), ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖ := by
    intro q r hq h0 h1
    have hs : HasSum (fun n => ‖q ^ n‖) (1 - r)⁻¹ := by
      simpa only [norm_pow, hq] using hasSum_geometric_of_lt_one h0.le h1
    refine ⟨⟨series _ hs.summable, sums _ _⟩, fun f hf => ?_⟩
    obtain rfl : f = series _ hs.summable :=
      ContinuousLinearMap.ext fun x => (hf x).unique (sums _ _ x)
    refine ⟨(norm_series _ _).trans hs.tsum_eq, fun h => ?_⟩
    have hq0 : q ≠ 0 := norm_pos_iff.1 (hq ▸ h0)
    have : Function.support (fun n => q ^ n) = Set.univ :=
      Set.eq_univ_of_forall fun n => pow_ne_zero n hq0
    have hfin := (reached_iff _ _).1 h
    rw [this] at hfin
    exact Set.infinite_univ hfin
  -- showing the entry at one place
  let e (n : ℕ) : StrongDual 𝕜 C₀(ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := fun x => x n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun x => by simpa using entry_le x n
  have finite : ∀ (u : ℕ → 𝕜) (N : ℕ), (∀ n ≥ N, u n = 0) → Tendsto u atTop (𝓝 0) := by
    intro u N h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (h n hn).symm
  refine ⟨fun x => ⟨tendsto_zero x, length_isGreatest x⟩, mk, ⟨⟨e 0, fun _ => rfl⟩, fun f hf => ?_⟩,
    ⟨⟨e 0 - e 1, fun _ => rfl⟩, fun f hf => ?_⟩, ?_, ?_, fun c hc =>
      ⟨sums c hc, norm_series c hc, fun x hx h n hn => size_one hc hx h n hn, reached_iff c hc⟩⟩
  · obtain ⟨x, hx⟩ := mk (fun n => if n = 0 then 1 else 0) (finite _ 1 fun n hn => by
      rw [ite_eq_right (by omega)])
    have hl : ‖x‖ ≤ 1 := length_le zero_le_one fun n => by
      rw [hx]; dsimp only; split_ifs <;> simp
    have hv : ‖f x‖ = 1 := by rw [hf, hx]; simp
    have hn : ‖f‖ = 1 := norm_eq_of f zero_le_one
      (fun y => by rw [hf, one_mul]; exact entry_le y 0) x hl hv.ge
    exact ⟨hn, x, hx, hl, hv.trans hn.symm⟩
  · obtain ⟨x, hx⟩ := mk (fun n => if n = 0 then 1 else if n = 1 then -1 else 0)
      (finite _ 2 fun n hn => by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have hl : ‖x‖ ≤ 1 := length_le zero_le_one fun n => by
      rw [hx]; dsimp only; split_ifs <;> simp
    have hv : ‖f x‖ = 2 := by
      rw [hf, hx]
      norm_num
    have hn : ‖f‖ = 2 := norm_eq_of f zero_le_two (fun y => by
      rw [hf]
      linarith [norm_sub_le (y 0) (y 1), entry_le y 0, entry_le y 1]) x hl hv.ge
    exact ⟨hn, x, hx, hl, hv.trans hn.symm⟩
  · have := geo (1 / 3) (1 / 3) (by simp) (by norm_num) (by norm_num)
    rwa [show (1 - 1 / 3 : ℝ)⁻¹ = 3 / 2 by norm_num] at this
  · have := geo (-1 / 2) (1 / 2) (by simp) (by norm_num) (by norm_num)
    rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at this

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/finite-basis`. Let `V` be a real or complex
normed space with a finite basis (the empty one included) and `f` any linear map from `V` to the
numbers. Then `f` is bounded, that is, it is a member `F` of `V*`, and some `x` with `‖x‖ ≤ 1` has
`|f(x)| = ‖F‖`. The steps of the explanation: there are vectors `xₙ` of length at most `1` for which
`|f(xₙ)|` goes to the norm, and for all such vectors some subsequence converges to a vector of length
at most `1` that reaches the norm. -/
theorem finite_basis (𝕜 : Type u) [RCLike 𝕜] (V : Type v) [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {n : ℕ} (b : Module.Basis (Fin n) 𝕜 V) (f : V →ₗ[𝕜] 𝕜) :
    ∃ F : StrongDual 𝕜 V, (∀ x, F x = f x) ∧ (∃ x, ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖F‖) ∧
      (∃ x : ℕ → V, (∀ k, ‖x k‖ ≤ 1) ∧ Tendsto (fun k => ‖f (x k)‖) atTop (𝓝 ‖F‖)) ∧
      ∀ x : ℕ → V, (∀ k, ‖x k‖ ≤ 1) → Tendsto (fun k => ‖f (x k)‖) atTop (𝓝 ‖F‖) →
        ∃ (y : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k => x (φ k)) atTop (𝓝 y) ∧
          ‖y‖ ≤ 1 ∧ ‖f y‖ = ‖F‖ := by
  have : FiniteDimensional 𝕜 V := b.finiteDimensional_of_finite
  have : ProperSpace V := FiniteDimensional.proper 𝕜 V
  let F : StrongDual 𝕜 V := LinearMap.toContinuousLinearMap f
  have hF : ∀ x, F x = f x := fun _ => rfl
  obtain ⟨x, hx, h⟩ := NotAttained.attained_of_finiteDimensional F
  refine ⟨F, hF, ⟨x, hx, h⟩, ⟨fun _ => x, fun _ => hx, ?_⟩, fun x hx hlim => ?_⟩
  · rw [← h]; exact tendsto_const_nhds
  · obtain ⟨y, hy, φ, hφ, ht⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq
      (x := x) fun k => by simpa using hx k
    exact ⟨y, φ, hφ, ht, by simpa using hy, tendsto_nhds_unique
      ((F.continuous.norm.tendsto y).comp ht) (hlim.comp hφ.tendsto_atTop)⟩

/-! ### Backwards -/

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/one-map-back`. The plane has the largest size
of an entry as length. For the bounded linear map `T(x, y) = (2x - y, 5x)`, the map `g(x, y) = x + y`
and the bounded linear map `T*` with `T* h = h ∘ T` for all `h`, the norms of `g`, `T* g` and `T*` are
`2`, `8` and `5`, and such `T`, `g` and `T*` exist. Also `T* g` takes `(x, y)` to `7x - y`; `g` shows `2`
for `(1, 1)` and `T* g` shows `8` for `(1, -1)`; the entries of `T(x, y)` have at most the sizes `3` and
`5` if `(x, y)` has at most the length `1`; and `‖T‖ = 5`. -/
theorem one_map_back :
    (∃ (T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (g : StrongDual ℝ (ℝ × ℝ))
      (T' : StrongDual ℝ (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ)),
      (∀ x y, T (x, y) = (2 * x - y, 5 * x)) ∧ (∀ x y, g (x, y) = x + y) ∧
        ∀ h, T' h = h.comp T) ∧
    ∀ (T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (g : StrongDual ℝ (ℝ × ℝ))
      (T' : StrongDual ℝ (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ)),
      (∀ x y, T (x, y) = (2 * x - y, 5 * x)) → (∀ x y, g (x, y) = x + y) →
      (∀ h, T' h = h.comp T) →
      ‖g‖ = 2 ∧ ‖T' g‖ = 8 ∧ ‖T'‖ = 5 ∧ ‖T‖ = 5 ∧
      (∀ x y, T' g (x, y) = 7 * x - y) ∧
      ‖((1, 1) : ℝ × ℝ)‖ = 1 ∧ g (1, 1) = 2 ∧ ‖((1, -1) : ℝ × ℝ)‖ = 1 ∧ T' g (1, -1) = 8 ∧
      ∀ x y : ℝ, ‖(x, y)‖ ≤ 1 → |2 * x - y| ≤ 3 ∧ |5 * x| ≤ 5 := by
  constructor
  · let T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (formMax 2 (-1)).prod (formMax 5 0)
    refine ⟨T, formMax 1 1, (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).flip T,
      fun x y => ?_, fun x y => ?_, fun _ => rfl⟩
    · change (formMax 2 (-1) (x, y), formMax 5 0 (x, y)) = _
      rw [formMax_apply, formMax_apply]
      ext <;> dsimp only <;> ring
    · rw [formMax_apply]; ring
  intro T g T' hT hg hT'
  have hback : ∀ x y, T' g (x, y) = 7 * x - y := fun x y => by
    rw [hT', ContinuousLinearMap.comp_apply, hT, hg]; ring
  have e1 : g = formMax 1 1 := ContinuousLinearMap.ext fun p => by
    obtain ⟨x, y⟩ := p; rw [hg, formMax_apply]; ring
  have e2 : T' g = formMax 7 (-1) := ContinuousLinearMap.ext fun p => by
    obtain ⟨x, y⟩ := p; rw [hback, formMax_apply]; ring
  have l1 : ‖((1, 1) : ℝ × ℝ)‖ = 1 := by rw [length_max]; norm_num
  have l2 : ‖((1, -1) : ℝ × ℝ)‖ = 1 := by rw [length_max]; norm_num
  have sizes : ∀ x y r : ℝ, ‖(x, y)‖ ≤ r → |2 * x - y| ≤ 3 * r ∧ |5 * x| ≤ 5 * r := by
    intro x y r h
    rw [length_max, max_le_iff, abs_le, abs_le] at h
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have nT : ‖T‖ = 5 := by
    refine norm_eq_of T (by norm_num) ?_ (1, 1) l1.le ?_
    · rintro ⟨x, y⟩
      obtain ⟨h1, h2⟩ := sizes x y _ le_rfl
      rw [hT, length_max]
      exact max_le (h1.trans (by linarith [norm_nonneg (x, y)])) h2
    · rw [hT, length_max]; norm_num
  have n2 : ‖formMax 0 1‖ = 1 := by rw [norm_formMax]; norm_num
  have back : T' (formMax 0 1) = formMax 5 0 := ContinuousLinearMap.ext fun p => by
    obtain ⟨x, y⟩ := p
    rw [hT', ContinuousLinearMap.comp_apply, hT, formMax_apply, formMax_apply]; ring
  refine ⟨?_, ?_, ?_, nT, hback, l1, by rw [hg]; norm_num, l2, by rw [hback]; norm_num,
    fun x y h => by simpa using sizes x y 1 h⟩
  · rw [e1, norm_formMax]; norm_num
  · rw [e2, norm_formMax]; norm_num
  · refine norm_eq_of T' (by norm_num) (fun h => ?_) (formMax 0 1) n2.le ?_
    · rw [hT', mul_comm, ← nT]
      exact h.opNorm_comp_le T
    · rw [back, norm_formMax]; norm_num

/-- Drill `dev.ana.operators.dual-norm.stick-in-the-dark/the-copy`. `V` is the space of the sequences,
real or complex, with only finitely many entries that are not `0`, with the largest size of an entry
as length; `V**` is the dual space of `V*`, and `J(x)` takes `f` to `f(x)`. Then `‖J(x)‖ = ‖x‖` for all
`x`, and `V**` is complete. But the `J(x)` are not closed in `V**`, and some member of `V**` is no `J(x)`.
The reason: `V` is not complete. The sequences `(1, 1/2, …, 1/n, 0, …)` are a Cauchy sequence in `V`
without a limit in `V`. -/
theorem the_copy (𝕜 : Type u) [RCLike 𝕜] :
    let V := NullSequences.c00 𝕜
    let J := DualNorm.J 𝕜 V
    (∀ x : V, (Function.support fun n => x.1 n).Finite ∧
      IsGreatest (Set.range fun n => ‖x.1 n‖) ‖x‖) ∧
    (∀ u : ℕ → 𝕜, (Function.support u).Finite → ∃ x : V, ∀ n, x.1 n = u n) ∧
    (∀ (x : V) (f : StrongDual 𝕜 V), J x f = f x) ∧
    (∀ x : V, ‖J x‖ = ‖x‖) ∧
    ¬ IsClosed (Set.range J) ∧
    CompleteSpace (DualNorm.Bidual 𝕜 V) ∧
    (¬ ∀ z : DualNorm.Bidual 𝕜 V, ∃ x : V, J x = z) ∧
    ¬ CompleteSpace V ∧
    ∃ s : ℕ → V, (∀ n k, (s n).1 k = if k < n then 1 / ((k : 𝕜) + 1) else 0) ∧ CauchySeq s ∧
      ¬ ∃ x : V, Tendsto s atTop (𝓝 x) := by
  intro V J
  have iso : Isometry J := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, ← map_sub, DualNorm.norm_J, ← dist_eq_norm]
  have hV : ¬ CompleteSpace V := NullSequences.not_complete_c00
  have closed : ¬ IsClosed (Set.range J) := fun h =>
    hV ((completeSpace_iff_isComplete_range iso.isUniformInducing).2 h.isComplete)
  have supp : ∀ x : V, (Function.support fun n => x.1 n).Finite := fun x => by
    obtain ⟨N, hN⟩ := x.2
    refine (Set.finite_lt_nat N).subset fun n hn => ?_
    by_contra h
    exact hn (hN n (not_lt.1 h))
  have lim := NullSequences.cut_tendsto (NullSequences.harmonic_mem (𝕜 := 𝕜))
  refine ⟨fun x => ⟨supp x, ?_, ?_⟩, fun u hu => ?_, DualNorm.J_apply, DualNorm.norm_J, closed,
    inferInstance, fun h => closed ?_, hV,
    fun n => ⟨NullSequences.cut (NullSequences.harmonic 𝕜) n, NullSequences.cut_mem _ n⟩,
    fun n k => rfl, ?_, ?_⟩
  · -- the largest entry
    obtain ⟨m, hm⟩ : ∃ m, ∀ n, ‖x.1 n‖ ≤ ‖x.1 m‖ := by
      obtain ⟨N, hN⟩ := x.2
      obtain ⟨m, -, hm⟩ := (Finset.range (N + 1)).exists_max_image (fun n => ‖x.1 n‖) ⟨0, by simp⟩
      refine ⟨m, fun n => ?_⟩
      by_cases hn : n < N + 1
      · exact hm n (Finset.mem_range.2 hn)
      · rw [hN n (by omega), norm_zero]; exact norm_nonneg _
    exact ⟨m, le_antisymm (NullSequences.apply_le x.1 m)
      (lp.norm_le_of_forall_le (norm_nonneg _) hm)⟩
  · rintro _ ⟨n, rfl⟩
    exact NullSequences.apply_le x.1 n
  · obtain ⟨C, hC⟩ := (hu.image fun n => ‖u n‖).bddAbove
    obtain ⟨N, hN⟩ := hu.bddAbove
    refine ⟨⟨⟨u, memℓp_infty ⟨max C 0, ?_⟩⟩, N + 1, fun n hn => ?_⟩, fun n => rfl⟩
    · rintro _ ⟨n, rfl⟩
      by_cases h : u n = 0
      · simp [h]
      · exact (hC ⟨n, h, rfl⟩).trans (le_max_left _ _)
    · by_contra h
      have := hN (show n ∈ Function.support u from h)
      omega
  · rw [Set.range_eq_univ.2 h]; exact isClosed_univ
  · refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    exact Metric.cauchySeq_iff.1 lim.cauchySeq ε hε
  · rintro ⟨x, hx⟩
    have := (continuous_subtypeVal.tendsto x).comp hx
    exact NullSequences.harmonic_notMem ((tendsto_nhds_unique lim this) ▸ x.2)

end Arche.Drills.Items.StickInTheDark
