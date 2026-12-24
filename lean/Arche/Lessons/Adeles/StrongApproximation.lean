import Arche.Lessons.Adeles.Ideles
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Strong approximation

If one place `v₀` is left out, a number of the field that is small at all other places makes the
compact set for the quotient small. So the field is dense in the adeles without `v₀`, and
elementary matrices carry the result to the matrices of determinant one.
-/

open Set Filter Topology IsDedekindDomain NumberField Matrix
open scoped RestrictedProduct NumberField.AdeleRing
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.Adeles Arche.Lessons.Adeles.Minkowski Arche.Lessons.Adeles.Ideles
noncomputable section
namespace Arche.Lessons.Adeles.StrongApproximation

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The places of the field: the infinite ones and the finite ones. -/
abbrev Place := InfinitePlace K ⊕ FinPlace K

/-- The infinite places different from `v₀`. -/
abbrev InfAway (v₀ : Place K) := {v : InfinitePlace K // Sum.inl v ≠ v₀}

/-- The finite places different from `v₀`. -/
abbrev FinAway (v₀ : Place K) := {v : FinPlace K // Sum.inr v ≠ v₀}

/-- The ring `𝔸^{v₀}` of the adeles without the component at `v₀`: the product of the completions
at the other infinite places and of the restricted product of the completions at the other finite
places, with the restricted product topology. -/
abbrev Away (v₀ : Place K) := (∀ v : InfAway v₀, v.1.Completion) ×
  Πʳ v : FinAway v₀, [v.1.adicCompletion K, v.1.adicCompletionIntegers K]

variable (v₀ : Place K)

instance : Fact (∀ v : FinAway v₀,
    IsOpen (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K))) :=
  ⟨fun v => isOpen_integers v.1⟩

/-- Leave out the component at `v₀`. -/
def away : 𝔸[K] →+* Away v₀ where
  toFun x := (fun v => x.1 v.1, ⟨fun v => x.2 v.1,
    Subtype.val_injective.tendsto_cofinite.eventually x.2.2⟩)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The field in the adeles without `v₀`. -/
def diag : K →+* Away v₀ := (away v₀).comp (algebraMap K 𝔸[K])

/-- Every element of `𝔸^{v₀}` becomes an adele with the component `0` at `v₀`. -/
theorem away_surjective : Function.Surjective (away v₀) := by
  classical
  intro a
  have fin : {v : FinAway v₀ | ¬ a.2 v ∈ v.1.adicCompletionIntegers K}.Finite := a.2.2
  let y (v : FinPlace K) : v.adicCompletion K := if h : Sum.inr v ≠ v₀ then a.2 ⟨v, h⟩ else 0
  have hy : ∀ᶠ v in cofinite, y v ∈ v.adicCompletionIntegers K := by
    refine (fin.image Subtype.val).subset fun v hv => ?_
    by_cases h : Sum.inr v ≠ v₀
    · refine ⟨⟨v, h⟩, fun h' => hv ?_, rfl⟩
      change y v ∈ v.adicCompletionIntegers K
      rw [show y v = a.2 ⟨v, h⟩ from dite_eq_left h]
      exact h'
    · refine absurd ?_ hv
      change y v ∈ v.adicCompletionIntegers K
      rw [show y v = 0 from dite_eq_right h]
      exact zero_mem _
  refine ⟨(fun v => if h : Sum.inl v ≠ v₀ then a.1 ⟨v, h⟩ else 0, ⟨y, hy⟩), ?_⟩
  exact Prod.ext (funext fun v => dite_eq_left v.2)
    (RestrictedProduct.ext _ _ fun v => dite_eq_left v.2)

/-- There are arbitrarily small nonzero elements at a finite place: powers of `N(P)`. -/
theorem exists_small_fin (v : FinPlace K) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : v.adicCompletion K, y ≠ 0 ∧ ‖y‖ ≤ ε := by
  let N := Ideal.absNorm v.asIdeal
  have hN : (N : K) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  have small : ‖((N : K) : v.adicCompletion K)‖ < 1 := by
    have := (FinitePlace.norm_lt_one_iff_mem K v (N : 𝓞 K)).2 (Ideal.absNorm_mem _)
    rwa [show algebraMap (𝓞 K) K (N : 𝓞 K) = (N : K) from map_natCast _ N] at this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε small
  exact ⟨((N : K) : v.adicCompletion K) ^ k,
    pow_ne_zero _ ((map_ne_zero (FinitePlace.embedding v)).2 hN), by rw [norm_pow]; exact hk.le⟩

omit [NumberField K] in
/-- There are arbitrarily small nonzero elements at an infinite place. -/
theorem exists_small_inf (v : InfinitePlace K) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : v.Completion, y ≠ 0 ∧ ‖y‖ ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have pos : (0 : ℝ) < n := (inv_pos.2 hε).trans hn
  have h : ‖((n : K) : v.Completion)‖ = n := norm_nat_inf v n
  refine ⟨((n : K) : v.Completion)⁻¹, inv_ne_zero (norm_pos_iff.1 (h ▸ pos)), ?_⟩
  rw [norm_inv, h]
  exact (inv_lt_of_inv_lt₀ hε hn).le

/-- An idele with the component `1` at all places different from `v₀` may have any size. -/
theorem exists_large_at (C : ℝ) : ∃ u : 𝔸[K]ˣ, (∀ v, Sum.inl v ≠ v₀ → u.1.1 v = 1) ∧
    (∀ v, Sum.inr v ≠ v₀ → u.1.2 v = 1) ∧ C ≤ ideleAbs u := by
  classical
  have hC : 0 < (max C 1)⁻¹ := inv_pos.2 (zero_lt_one.trans_le (le_max_right _ _))
  rcases v₀ with w | w
  · obtain ⟨y, hy, hle⟩ := exists_small_inf w hC
    obtain ⟨u, h1, h2⟩ := exists_idele (Function.update (fun v : InfinitePlace K => 1) w y⁻¹)
      (fun v : FinPlace K => 1) (fun v => by
        by_cases h : v = w
        · subst h; rw [Function.update_self]; exact inv_ne_zero hy
        · rw [Function.update_of_ne h]; exact one_ne_zero) (fun v => one_ne_zero)
      (Eventually.of_forall fun v => norm_one)
    refine ⟨u, fun v hv => (h1 v).trans (Function.update_of_ne (fun h => hv (congrArg _ h)) _ _),
      fun v _ => h2 v, ?_⟩
    have big : max C 1 ≤ ‖u.1.1 w‖ := by
      rw [h1, Function.update_self, norm_inv]
      exact (le_inv_comm₀ (norm_pos_iff.2 hy) (zero_lt_one.trans_le (le_max_right _ _))).1 hle
    rw [ideleAbs_apply, Finset.prod_eq_single w]
    · simp only [h2, norm_one, finprod_one, mul_one]
      exact ((le_max_left _ _).trans big).trans
        (le_self_pow₀ ((le_max_right _ _).trans big) w.mult_ne_zero)
    · intro v _ hv
      rw [h1, Function.update_of_ne hv, absInf, norm_one, one_pow]
    · exact fun h => absurd (Finset.mem_univ _) h
  · obtain ⟨y, hy, hle⟩ := exists_small_fin w hC
    obtain ⟨u, h1, h2⟩ := exists_idele (fun v : InfinitePlace K => 1)
      (Function.update (fun v : FinPlace K => 1) w y⁻¹) (fun v => one_ne_zero) (fun v => by
        by_cases h : v = w
        · subst h; rw [Function.update_self]; exact inv_ne_zero hy
        · rw [Function.update_of_ne h]; exact one_ne_zero)
      ((finite_singleton w).subset fun v hv => by
        by_contra h
        exact hv (by
          change ‖Function.update (fun v : FinPlace K => 1) w y⁻¹ v‖ = 1
          rw [Function.update_of_ne h, norm_one]))
    refine ⟨u, fun v _ => h1 v,
      fun v hv => (h2 v).trans (Function.update_of_ne (fun h => hv (congrArg _ h)) _ _), ?_⟩
    have big : max C 1 ≤ ‖u.1.2 w‖ := by
      rw [h2, Function.update_self, norm_inv]
      exact (le_inv_comm₀ (norm_pos_iff.2 hy) (zero_lt_one.trans_le (le_max_right _ _))).1 hle
    rw [ideleAbs_apply, finprod_eq_single _ w fun v hv => by
      rw [h2, Function.update_of_ne hv, norm_one]]
    simp only [h1, absInf, norm_one, one_pow, Finset.prod_const_one, one_mul]
    exact (le_max_left _ _).trans big

/-- Step 1. Given bounds `ε_v > 0` at finitely many places different from `v₀`, there is a number
`λ ≠ 0` of the field that satisfies them and is integral at the other finite places. -/
theorem exists_small_number (δ : InfAway v₀ → ℝ) (hδ : ∀ v, 0 < δ v) (T : Finset (FinAway v₀))
    (ε : FinAway v₀ → ℝ) (hε : ∀ v, 0 < ε v) :
    ∃ l : Kˣ, (∀ v : InfAway v₀, ‖((l : K) : v.1.Completion)‖ ≤ δ v) ∧
      (∀ v ∈ T, ‖((l : K) : v.1.adicCompletion K)‖ ≤ ε v) ∧
      ∀ v ∉ T, ‖((l : K) : v.1.adicCompletion K)‖ ≤ 1 := by
  classical
  choose x hx hx' using fun v : InfAway v₀ => exists_small_inf v.1 (hδ v)
  choose y hy hy' using fun v : FinAway v₀ => exists_small_fin v.1 (hε v)
  let X (v : InfinitePlace K) : v.Completion := if h : Sum.inl v ≠ v₀ then x ⟨v, h⟩ else 1
  let Y (v : FinPlace K) : v.adicCompletion K :=
    if h : ∃ h' : Sum.inr v ≠ v₀, (⟨v, h'⟩ : FinAway v₀) ∈ T then y ⟨v, h.1⟩ else 1
  have X1 (v : InfAway v₀) : X v.1 = x v := dite_eq_left v.2
  have Y1 (v : FinAway v₀) (hv : v ∈ T) : Y v.1 = y v := dite_eq_left ⟨v.2, hv⟩
  have Y2 (v : FinAway v₀) (hv : v ∉ T) : Y v.1 = 1 := dite_eq_right fun h => hv h.2
  obtain ⟨h, h1, h2⟩ := exists_idele X Y
    (fun v => by
      by_cases hv : Sum.inl v ≠ v₀
      · rw [X1 ⟨v, hv⟩]; exact hx _
      · rw [show X v = 1 from dite_eq_right hv]; exact one_ne_zero)
    (fun v => by
      by_cases hv : ∃ h' : Sum.inr v ≠ v₀, (⟨v, h'⟩ : FinAway v₀) ∈ T
      · rw [Y1 ⟨v, hv.1⟩ hv.2]; exact hy _
      · rw [show Y v = 1 from dite_eq_right hv]; exact one_ne_zero)
    ((T.finite_toSet.image Subtype.val).subset fun v hv => by
      by_contra hn
      refine hv ?_
      change ‖Y v‖ = 1
      rw [show Y v = 1 from dite_eq_right fun h => hn ⟨_, h.2, rfl⟩, norm_one])
  obtain ⟨u, u1, u2, hu⟩ := exists_large_at v₀ (bound K / ideleAbs h)
  have big : bound K ≤ ideleAbs (1⁻¹ * (h * u)) := by
    rw [inv_one, one_mul, map_mul]
    exact (div_le_iff₀' (ideleAbs_pos h)).1 hu
  obtain ⟨l, hl⟩ := exists_mul_mem_box 1 (h * u) big
  rw [mul_one] at hl
  have l1 (v : InfAway v₀) : ‖((l : K) : v.1.Completion)‖ ≤ ‖x v‖ := by
    have e := hl.1 v.1
    change ‖(algebraMap K 𝔸[K] l).1 v.1‖ ≤ ‖h.1.1 v.1 * u.1.1 v.1‖ at e
    rwa [coe_inf, u1 v.1 v.2, mul_one, h1, X1] at e
  have l2 (v : FinAway v₀) : ‖((l : K) : v.1.adicCompletion K)‖ ≤ ‖Y v.1‖ := by
    have e := hl.2 v.1
    change ‖((l : K) : v.1.adicCompletion K)‖ ≤ ‖h.1.2 v.1 * u.1.2 v.1‖ at e
    rwa [u2 v.1 v.2, mul_one, h2] at e
  exact ⟨l, fun v => (l1 v).trans (hx' v), fun v hv => (Y1 v hv ▸ l2 v).trans (hy' v),
    fun v hv => (l2 v).trans (by rw [Y2 v hv, norm_one])⟩

/-- Step 1, part (a). The field is dense in the adeles without `v₀`. -/
theorem dense_field : DenseRange (diag v₀) := by
  intro a
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 hU
  -- bounds at the infinite places
  rw [nhds_pi, Filter.mem_pi'] at hU₁
  obtain ⟨I, V, hV, hVU⟩ := hU₁
  choose δ hδ hδV using fun v => Metric.mem_nhds_iff.1 (hV v)
  -- bounds at finitely many finite places
  obtain ⟨T, V', hV', haT, hbox⟩ := exists_box (R := fun v : FinAway v₀ => v.1.adicCompletion K)
    (A := fun v => (v.1.adicCompletionIntegers K : Set _)) (fun v => isOpen_integers v.1) a.2 hU₂
  choose ε hε hεV using fun v => Metric.mem_nhds_iff.1 (hV' v)
  -- the compact set is bounded at the infinite places
  obtain ⟨D, hD, -, hC⟩ := exists_compact (K := K)
  have bd (v : InfinitePlace K) : ∃ M : ℝ, ∀ w ∈ D, ‖w v‖ ≤ M :=
    hD.exists_bound_of_continuousOn (continuous_apply v).continuousOn
  choose M hM using bd
  have pM (v) : 0 < max (M v) 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨l, l1, l2, l3⟩ := exists_small_number v₀ (fun v => δ v / 2 / max (M v.1) 1)
    (fun v => div_pos (half_pos (hδ v)) (pM v.1)) T (fun v => ε v / 2) (fun v => half_pos (hε v))
  obtain ⟨a', ha'⟩ := away_surjective v₀ a
  obtain ⟨x, hx1, hx2⟩ := hC (algebraMap K 𝔸[K] ((l⁻¹ : Kˣ) : K) * a')
  set w := algebraMap K 𝔸[K] ((l⁻¹ : Kˣ) : K) * a' - algebraMap K 𝔸[K] x with hw
  have key : a' - algebraMap K 𝔸[K] (l * x) = algebraMap K 𝔸[K] l * w := by
    rw [hw, mul_sub, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, ← map_mul]
  have k1 (v : InfAway v₀) : a.1 v - (diag v₀ (l * x)).1 v =
      ((l : K) : v.1.Completion) * w.1 v.1 := by
    have := congrArg (fun z : 𝔸[K] => z.1 v.1) key
    rw [← ha', ← coe_inf]
    exact this
  have k2 (v : FinAway v₀) : a.2 v - (diag v₀ (l * x)).2 v =
      ((l : K) : v.1.adicCompletion K) * w.2 v.1 := by
    have := congrArg (fun z : 𝔸[K] => z.2 v.1) key
    rw [← ha']
    exact this
  refine ⟨diag v₀ (l * x), hUU ⟨hVU fun v _ => hδV v ?_, hbox _ (fun v hv => hεV v ?_)
    fun v hv => ?_⟩, mem_range_self _⟩
  · rw [Metric.mem_ball', dist_eq_norm, k1, norm_mul]
    have h1 := hM v.1 _ hx1
    calc _ ≤ δ v / 2 / max (M v.1) 1 * max (M v.1) 1 := by
          gcongr
          · exact (div_pos (half_pos (hδ v)) (pM v.1)).le
          · exact l1 v
          · exact h1.trans (le_max_left _ _)
      _ = δ v / 2 := div_mul_cancel₀ _ (pM v.1).ne'
      _ < δ v := half_lt_self (hδ v)
  · rw [Metric.mem_ball', dist_eq_norm, k2, norm_mul]
    have h1 := (mem_integers_iff v.1 _).1 (hx2 v.1)
    calc _ ≤ ε v / 2 * 1 := by
          gcongr
          · exact (half_pos (hε v)).le
          · exact l2 v hv
      _ < ε v := by linarith [hε v]
  · have h1 := (mem_integers_iff v.1 _).1 (hx2 v.1)
    have h2 : a.2 v - (diag v₀ (l * x)).2 v ∈ v.1.adicCompletionIntegers K := by
      rw [k2, mem_integers_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (l3 v hv)).trans h1
    have h3 := sub_mem (haT v hv) h2
    rwa [sub_sub_cancel] at h3

section Matrices
variable {R F : Type*} [CommRing R] [Field F]

/-- The matrix with the rows `(1, r)` and `(0, 1)`. -/
def upper (r : R) : SpecialLinearGroup (Fin 2) R := ⟨!![1, r; 0, 1], by simp⟩

/-- The matrix with the rows `(1, 0)` and `(r, 1)`. -/
def lower (r : R) : SpecialLinearGroup (Fin 2) R := ⟨!![1, 0; r, 1], by simp⟩

theorem continuous_upper [TopologicalSpace R] :
    Continuous (upper : R → SpecialLinearGroup (Fin 2) R) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  exacts [continuous_const, continuous_id, continuous_const, continuous_const]

theorem continuous_lower [TopologicalSpace R] :
    Continuous (lower : R → SpecialLinearGroup (Fin 2) R) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  exacts [continuous_const, continuous_const, continuous_id, continuous_const]

theorem map_upper (f : F →+* R) (x : F) :
    SpecialLinearGroup.map f (upper x) = upper (f x) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change f (!![1, x; 0, 1] i j) = !![1, f x; 0, 1] i j
  fin_cases i <;> fin_cases j <;> simp

theorem map_lower (f : F →+* R) (x : F) :
    SpecialLinearGroup.map f (lower x) = lower (f x) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change f (!![1, 0; x, 1] i j) = !![1, 0; f x, 1] i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix with one component `g` and all other components equal to the identity matrix. The
map `s` puts an element of `F` into one component and zero into the others. -/
def embed (s : F →ₙ+* R) (g : SpecialLinearGroup (Fin 2) F) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1 + s (g 0 0 - 1), s (g 0 1); s (g 1 0), 1 + s (g 1 1 - 1)], by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
    have h2 : s (g 0 0 - 1) + s (g 1 1 - 1) + s (g 0 0 - 1) * s (g 1 1 - 1) -
        s (g 0 1) * s (g 1 0) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_add, ← map_sub, ← map_zero s]
      congr 1
      linear_combination h
    rw [Matrix.det_fin_two_of]
    linear_combination h2⟩

/-- Step 2. If the lower left entry is not zero, the matrix is a product of three elementary
matrices. -/
theorem embed_eq (s : F →ₙ+* R) (g : SpecialLinearGroup (Fin 2) F) (hg : g 1 0 ≠ 0) :
    embed s g = upper (s ((g 0 0 - 1) / g 1 0)) * lower (s (g 1 0)) *
      upper (s ((g 1 1 - 1) / g 1 0)) := by
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have e1 : s (g 0 0 - 1) = s ((g 0 0 - 1) / g 1 0) * s (g 1 0) := by
    rw [← map_mul, div_mul_cancel₀ _ hg]
  have e2 : s (g 1 1 - 1) = s (g 1 0) * s ((g 1 1 - 1) / g 1 0) := by
    rw [← map_mul, mul_div_cancel₀ _ hg]
  have e3 : s (g 0 1) = s ((g 1 1 - 1) / g 1 0) + s (g 0 0 - 1) * s ((g 1 1 - 1) / g 1 0) +
      s ((g 0 0 - 1) / g 1 0) := by
    rw [← map_mul, ← map_add, ← map_add]
    congr 1
    field_simp
    linear_combination -h
  apply Subtype.ext
  change !![_, _; _, _] = !![1, _; 0, 1] * !![1, 0; _, 1] * !![1, _; 0, 1]
  rw [e3, e1, e2, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Step 2. A group that contains the elementary matrices contains the matrices with one component
different from the identity. -/
theorem embed_mem (G : Subgroup (SpecialLinearGroup (Fin 2) R)) (hu : ∀ r, upper r ∈ G)
    (hl : ∀ r, lower r ∈ G) (s : F →ₙ+* R) (g : SpecialLinearGroup (Fin 2) F) : embed s g ∈ G := by
  have first (g : SpecialLinearGroup (Fin 2) F) (hg : g 1 0 ≠ 0) : embed s g ∈ G := by
    rw [embed_eq s g hg]
    exact mul_mem (mul_mem (hu _) (hl _)) (hu _)
  by_cases hg : g 1 0 = 0
  · -- multiply by an elementary matrix from the left
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
    have ha : g 0 0 ≠ 0 := by
      intro h0
      rw [h0, hg] at h
      simp at h
    have m (i : Fin 2) : (lower 1 * g : SpecialLinearGroup (Fin 2) F) 0 i = g 0 i ∧
        (lower 1 * g : SpecialLinearGroup (Fin 2) F) 1 i = g 0 i + g 1 i := by
      rw [SpecialLinearGroup.coe_mul]
      constructor <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]
    have e : embed s (lower 1 * g) = lower (s 1) * embed s g := by
      have t (x : F) : s 1 * s x = s x := by rw [← map_mul, one_mul]
      apply Subtype.ext
      change !![_, _; _, _] = !![1, 0; s 1, 1] * !![_, _; _, _]
      rw [Matrix.mul_fin_two, (m 0).1, (m 1).1, (m 0).2, (m 1).2]
      have t1 : s (g 0 0) = s (g 0 0 - 1) + s 1 := by rw [← map_add, sub_add_cancel]
      have t2 : s (g 0 1 + g 1 1 - 1) = s (g 0 1) + s (g 1 1 - 1) := by
        rw [← map_add, add_sub_assoc]
      rw [map_add, t1, t2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_add, t]
      · linear_combination -(t (g 0 0)) + t 1
      · ring
    have h1 : embed s (lower 1 * g) ∈ G := first _ (by
      rw [(m 0).2, hg, add_zero]; exact ha)
    rw [e] at h1
    exact (Subgroup.mul_mem_cancel_left G (hl _)).1 h1
  · exact first g hg

/-- Step 2, for a family of components. A group that contains the elementary matrices contains
every matrix with only finitely many components different from the identity matrix. -/
theorem finite_mem {I : Type*} {F : I → Type*} [∀ i, Field (F i)] (π : ∀ i, R →+* F i)
    (s : ∀ i, F i →ₙ+* R) (h1 : ∀ i x, π i (s i x) = x) (h0 : ∀ i j, j ≠ i → ∀ x, π j (s i x) = 0)
    (hπ : ∀ x y : R, (∀ i, π i x = π i y) → x = y)
    (G : Subgroup (SpecialLinearGroup (Fin 2) R)) (hu : ∀ r, upper r ∈ G)
    (hl : ∀ r, lower r ∈ G) (T : Finset I) :
    ∀ g : SpecialLinearGroup (Fin 2) R, (∀ i ∉ T, SpecialLinearGroup.map (π i) g = 1) → g ∈ G := by
  classical
  have same (i) (g : SpecialLinearGroup (Fin 2) (F i)) :
      SpecialLinearGroup.map (π i) (embed (s i) g) = g := by
    apply Subtype.ext
    ext a b
    change π i (!![_, _; _, _] a b) = _
    fin_cases a <;> fin_cases b <;> simp [h1]
  have other (i j) (hj : j ≠ i) (g : SpecialLinearGroup (Fin 2) (F i)) :
      SpecialLinearGroup.map (π j) (embed (s i) g) = 1 := by
    apply Subtype.ext
    ext a b
    change π j (!![_, _; _, _] a b) = _
    fin_cases a <;> fin_cases b <;> simp [h0 i j hj]
  induction T using Finset.induction_on with
  | empty =>
    intro g hg
    have : g = 1 := by
      apply Subtype.ext
      ext a b
      refine hπ _ _ fun i => ?_
      have h := congrArg (fun m : SpecialLinearGroup (Fin 2) (F i) => m a b)
        ((hg i (Finset.notMem_empty i)).trans (map_one (SpecialLinearGroup.map (π i))).symm)
      exact h
    rw [this]; exact one_mem G
  | insert i T hi ih =>
    intro g hg
    set u := embed (s i) (SpecialLinearGroup.map (π i) g)
    have hug : u⁻¹ * g ∈ G := ih _ fun j hj => by
      rw [map_mul, map_inv]
      by_cases h : j = i
      · subst h; rw [same, inv_mul_cancel]
      · rw [other i j h, inv_one, one_mul]
        exact hg j fun h' => (Finset.mem_insert.1 h').elim h hj
    have := mul_mem (embed_mem G hu hl (s i) (SpecialLinearGroup.map (π i) g)) hug
    rwa [mul_inv_cancel_left] at this

end Matrices

/-- The completions at the places different from `v₀`. -/
abbrev Comp : InfAway v₀ ⊕ FinAway v₀ → Type _
  | .inl v => v.1.Completion
  | .inr v => v.1.adicCompletion K

instance : ∀ i, Field (Comp v₀ i)
  | .inl v => inferInstanceAs (Field v.1.Completion)
  | .inr v => inferInstanceAs (Field (v.1.adicCompletion K))

/-- The components of an element of `𝔸^{v₀}`. -/
def comp : ∀ i, Away v₀ →+* Comp v₀ i
  | .inl v => (Pi.evalRingHom (fun v : InfAway v₀ => v.1.Completion) v).comp (RingHom.fst _ _)
  | .inr v => (RestrictedProduct.evalRingHom (fun v : FinAway v₀ => v.1.adicCompletion K) v).comp
      (RingHom.snd _ _)

open scoped Classical in
/-- The element with one component `x`, at an infinite place, and all other components `0`. -/
def singleInf (v : InfAway v₀) (x : v.1.Completion) : Away v₀ :=
  (fun w => if h : v = w then h ▸ x else 0, 0)

open scoped Classical in
/-- The element with one component `x`, at a finite place, and all other components `0`. -/
def singleFin (v : FinAway v₀) (x : v.1.adicCompletion K) : Away v₀ :=
  let f (w : FinAway v₀) : w.1.adicCompletion K := if h : v = w then h ▸ x else 0
  (0, ⟨f, (finite_singleton v).subset fun w hw => by
    by_contra h
    refine hw ?_
    change f w ∈ w.1.adicCompletionIntegers K
    rw [show f w = 0 from dite_eq_right fun e => h e.symm]
    exact zero_mem _⟩)

/-- The element with one component `x` and all other components `0`. -/
def single₀ : ∀ i, Comp v₀ i → Away v₀
  | .inl v => singleInf v₀ v
  | .inr v => singleFin v₀ v

theorem comp_same₀ : ∀ i x, comp v₀ i (single₀ v₀ i x) = x
  | .inl v, x => by classical exact dite_eq_left (rfl : v = v)
  | .inr v, x => by classical exact dite_eq_left (rfl : v = v)

theorem comp_other₀ : ∀ i j, j ≠ i → ∀ x, comp v₀ j (single₀ v₀ i x) = 0
  | .inl v, .inl w, h, x => by classical exact dite_eq_right fun e : v = w => h (congrArg _ e.symm)
  | .inr v, .inr w, h, x => by classical exact dite_eq_right fun e : v = w => h (congrArg _ e.symm)
  | .inl v, .inr w, h, x => rfl
  | .inr v, .inl w, h, x => rfl

theorem comp_ext (x y : Away v₀) (h : ∀ i, comp v₀ i x = comp v₀ i y) : x = y :=
  Prod.ext (funext fun v => h (.inl v)) (RestrictedProduct.ext _ _ fun v => h (.inr v))

/-- The elements with one component form a copy of the completion in `𝔸^{v₀}`. -/
def single (i) : Comp v₀ i →ₙ+* Away v₀ where
  toFun := single₀ v₀ i
  map_mul' x y := comp_ext v₀ _ _ fun j => by
    by_cases h : j = i
    · subst h; rw [map_mul, comp_same₀, comp_same₀, comp_same₀]
    · rw [map_mul, comp_other₀ v₀ i j h, comp_other₀ v₀ i j h, zero_mul]
  map_zero' := comp_ext v₀ _ _ fun j => by
    by_cases h : j = i
    · subst h; rw [comp_same₀, map_zero]
    · rw [comp_other₀ v₀ i j h, map_zero]
  map_add' x y := comp_ext v₀ _ _ fun j => by
    by_cases h : j = i
    · subst h; rw [map_add, comp_same₀, comp_same₀, comp_same₀]
    · rw [map_add, comp_other₀ v₀ i j h, comp_other₀ v₀ i j h, comp_other₀ v₀ i j h, add_zero]

/-- The matrices of determinant one with entries in the field. -/
def diagSL : SpecialLinearGroup (Fin 2) K →* SpecialLinearGroup (Fin 2) (Away v₀) :=
  SpecialLinearGroup.map (diag v₀)

/-- The closure `G` of `SL₂(K)` in `SL₂(𝔸^{v₀})`. It is a subgroup, since products and inverses
are given by polynomials in the entries. -/
def G : Subgroup (SpecialLinearGroup (Fin 2) (Away v₀)) := (diagSL v₀).range.topologicalClosure

/-- Step 2. By the first step `G` contains the elementary matrices. -/
theorem elementary_mem (f : Away v₀ → SpecialLinearGroup (Fin 2) (Away v₀)) (hf : Continuous f)
    (h : ∀ x : K, f (diag v₀ x) ∈ (diagSL v₀).range) (r : Away v₀) : f r ∈ G v₀ := by
  have hc : IsClosed (f ⁻¹' (G v₀ : Set _)) :=
    ((diagSL v₀).range.isClosed_topologicalClosure).preimage hf
  exact hc.closure_subset_iff.2 (by
    rintro _ ⟨x, rfl⟩
    exact Subgroup.le_topologicalClosure _ (h x)) (dense_field v₀ r)

theorem upper_mem (r : Away v₀) : upper r ∈ G v₀ :=
  elementary_mem v₀ upper continuous_upper (fun x => ⟨upper x, map_upper _ x⟩) r

theorem lower_mem (r : Away v₀) : lower r ∈ G v₀ :=
  elementary_mem v₀ lower continuous_lower (fun x => ⟨lower x, map_lower _ x⟩) r

/-- The element with the components of `x` at the infinite places and in `T`, and those of `y`
at the other places. -/
theorem exists_mix (T : Finset (FinAway v₀)) (x y : Away v₀) : ∃ z : Away v₀, z.1 = x.1 ∧
    (∀ v ∈ T, z.2 v = x.2 v) ∧ ∀ v ∉ T, z.2 v = y.2 v := by
  classical
  let f (v : FinAway v₀) : v.1.adicCompletion K := if v ∈ T then x.2 v else y.2 v
  have f1 (v) (h : v ∈ T) : f v = x.2 v := ite_eq_left h
  have f2 (v) (h : v ∉ T) : f v = y.2 v := ite_eq_right h
  refine ⟨(x.1, ⟨f, ?_⟩), rfl, f1, f2⟩
  filter_upwards [x.2.2, y.2.2] with v h1 h2
  by_cases h : v ∈ T
  · rw [f1 v h]; exact h1
  · rw [f2 v h]; exact h2

/-- Step 3, part (b). The matrices of determinant one over the field are dense. -/
theorem dense_SL : DenseRange (diagSL v₀) := by
  classical
  intro g
  suffices h : g ∈ G v₀ from h
  have hcl : IsClosed (G v₀ : Set (SpecialLinearGroup (Fin 2) (Away v₀))) :=
    (diagSL v₀).range.isClosed_topologicalClosure
  refine hcl.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
  -- a condition at finitely many places for each of the four entries
  obtain ⟨W, hW, hWU⟩ := mem_comap.1 (nhds_induced (Subtype.val :
    SpecialLinearGroup (Fin 2) (Away v₀) → Matrix (Fin 2) (Fin 2) (Away v₀)) g ▸ hU)
  have ent : ∃ E : Fin 2 → Fin 2 → Set (Away v₀), (∀ i j, E i j ∈ 𝓝 (g i j)) ∧
      ∀ m : Matrix (Fin 2) (Fin 2) (Away v₀), (∀ i j, m i j ∈ E i j) → m ∈ W := by
    let W' : Set (Fin 2 → Fin 2 → Away v₀) := W
    have h : W' ∈ 𝓝 (fun i j => g i j : Fin 2 → Fin 2 → Away v₀) := hW
    rw [nhds_pi, Filter.mem_pi'] at h
    obtain ⟨I, V, hV, hVW⟩ := h
    have h' (i) := Filter.mem_pi'.1 (nhds_pi (a := fun j => g i j) ▸ hV i)
    choose I' E hE hE' using h'
    exact ⟨E, hE, fun m hm => hVW fun i _ => hE' i fun j _ => hm i j⟩
  obtain ⟨E, hE, hEW⟩ := ent
  have loc (i j) : ∃ T : Finset (FinAway v₀),
      (∀ v ∉ T, (g i j).2 v ∈ v.1.adicCompletionIntegers K) ∧ ∀ b : Away v₀, b.1 = (g i j).1 →
      (∀ v ∈ T, b.2 v = (g i j).2 v) → (∀ v ∉ T, b.2 v ∈ v.1.adicCompletionIntegers K) →
      b ∈ E i j := by
    obtain ⟨U₁, h1, U₂, h2, h12⟩ := mem_nhds_prod_iff.1 (hE i j)
    obtain ⟨T, V, hV, hint, hbox⟩ := exists_box (R := fun v : FinAway v₀ => v.1.adicCompletion K)
      (A := fun v => (v.1.adicCompletionIntegers K : Set _)) (fun v => isOpen_integers v.1)
      (g i j).2 h2
    refine ⟨T, hint, fun b b1 b2 b3 => h12 ⟨b1 ▸ mem_of_mem_nhds h1, hbox _ (fun v hv => ?_) b3⟩⟩
    rw [b2 v hv]
    exact mem_of_mem_nhds (hV v)
  choose Tij hgT hTij using loc
  let T : Finset (FinAway v₀) := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => Tij i j
  have hT (i j) : Tij i j ⊆ T := fun v hv =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hv⟩⟩
  -- the matrix `h` with the components of `g` in `T` and at the infinite places, and with the
  -- identity matrix as component at the other places
  choose h h1 h2 h3 using fun i j : Fin 2 =>
    exists_mix v₀ T (g i j) ((1 : Matrix (Fin 2) (Fin 2) (Away v₀)) i j)
  have hin (v : FinAway v₀) (hv : v ∈ T) (i j) :
      comp v₀ (.inr v) (h i j) = comp v₀ (.inr v) (g i j) := h2 i j v hv
  have hout (v : FinAway v₀) (hv : v ∉ T) (i j) : comp v₀ (.inr v) (h i j) =
      comp v₀ (.inr v) ((1 : Matrix (Fin 2) (Fin 2) (Away v₀)) i j) := h3 i j v hv
  have hinf (v : InfAway v₀) (i j) :
      comp v₀ (.inl v) (h i j) = comp v₀ (.inl v) (g i j) := congrFun (h1 i j) v
  have hdet : Matrix.det (Matrix.of h) = 1 := by
    have dg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
    rw [Matrix.det_fin_two]
    refine comp_ext v₀ _ _ fun i => ?_
    simp only [Matrix.of_apply]
    rcases i with v | v
    · rw [← dg]; simp only [map_sub, map_mul, hinf]
    · by_cases hv : v ∈ T
      · rw [← dg]; simp only [map_sub, map_mul, hin v hv]
      · simp only [map_sub, map_mul, hout v hv]
        simp
  let m : SpecialLinearGroup (Fin 2) (Away v₀) := ⟨Matrix.of h, hdet⟩
  refine ⟨m, hWU (hEW _ fun i j => hTij i j _ (h1 i j) (fun v hv => h2 i j v (hT i j hv))
    fun v hv => ?_), ?_⟩
  · change (h i j).2 v ∈ v.1.adicCompletionIntegers K
    by_cases hvT : v ∈ T
    · rw [h2 i j v hvT]; exact hgT i j v hv
    · rw [h3 i j v hvT, Matrix.one_apply]
      split_ifs
      · exact one_mem (v.1.adicCompletionIntegers K)
      · exact zero_mem (v.1.adicCompletionIntegers K)
  · refine finite_mem (comp v₀) (single v₀) (comp_same₀ v₀) (comp_other₀ v₀) (comp_ext v₀)
      (G v₀) (upper_mem v₀) (lower_mem v₀)
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ T.map ⟨Sum.inr, Sum.inr_injective⟩) m ?_
    rintro (v | v) hv
    · exact absurd (Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ v))) hv
    · have hv' : v ∉ T := fun h => hv (Finset.mem_union_right _ (Finset.mem_map_of_mem _ h))
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      change comp v₀ (.inr v) (h i j) = (1 : Matrix (Fin 2) (Fin 2) _) i j
      rw [hout v hv', Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp

/-- nt.adeles.strong-approximation.proof. Let `v₀` be any place of a number field `K`. (a) `K` is
dense in the ring `𝔸^{v₀}` of the adeles without the component at `v₀`. (b) `SL₂(K)` is dense in
`SL₂(𝔸^{v₀})`, with the topology of a subset of the space of matrices. -/
theorem strongApproximation (K : Type*) [Field K] [NumberField K] (v₀ : Place K) :
    DenseRange (diag v₀) ∧
    DenseRange (SpecialLinearGroup.map (diag v₀) :
      SpecialLinearGroup (Fin 2) K → SpecialLinearGroup (Fin 2) (Away v₀)) :=
  ⟨dense_field v₀, dense_SL v₀⟩

end Arche.Lessons.Adeles.StrongApproximation
