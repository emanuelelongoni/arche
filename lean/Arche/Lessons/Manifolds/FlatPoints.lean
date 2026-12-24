import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Arche.Lessons.Derivatives.Taylor

/-! Points where many derivatives vanish have a small image (`geo.manifolds.flat-points`):
Taylor's theorem and a count of small cubes. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace Arche.Lessons.Manifolds.FlatPoints

variable {m n k : ℕ}

/-- All partial derivatives of `f` of the orders `1, …, k` vanish at `x`. -/
def Flat (k : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ k → ∀ i : Fin l → Fin m,
    iteratedFDeriv ℝ l f x (fun a => Pi.single (i a) (1 : ℝ)) = 0

/-- The derivatives of higher order are sums of partial derivatives, multiplied by coordinates. -/
lemma eq_zero_of_partials {l : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)} {x : Fin m → ℝ}
    (h : ∀ i : Fin l → Fin m, iteratedFDeriv ℝ l f x (fun a => Pi.single (i a) (1 : ℝ)) = 0) :
    iteratedFDeriv ℝ l f x = 0 := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℝ (Fin m)) fun i => ?_
  simpa using h i

/-- Step 1. The bound of order `k + 1`. -/
theorem bound {U Q : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin n → ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hQ : IsCompact Q) (hc : Convex ℝ Q) (hQU : Q ⊆ U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Q, Flat k f x → ∀ y ∈ Q, ‖f y - f x‖ ≤ A * ‖y - x‖ ^ (k + 1) := by
  have hat : ∀ z ∈ Q, ContDiffAt ℝ ∞ f z := fun z hz => hf.contDiffAt (hU.mem_nhds (hQU hz))
  -- the derivatives of order `k + 1` are bounded on the compact cube
  have hcont : ContinuousOn (fun z => iteratedFDeriv ℝ (k + 1) f z) Q := fun z hz =>
    ((hat z hz).iteratedFDeriv_right (m := 0) (i := k + 1)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := hQ.exists_bound_of_continuousOn hcont
  refine ⟨max A 0, le_max_right _ _, fun x hx hflat y hy => ?_⟩
  have hnn : 0 ≤ max A 0 * ‖y - x‖ ^ (k + 1) := by positivity
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun i => ?_
  -- the derivatives of `g t = f_i (x + t (y - x))`
  let D : ℕ → ℝ → ℝ := fun l t => iteratedFDeriv ℝ l f (x + t • (y - x)) (fun _ => y - x) i
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Q := fun t ht => by
    simpa [AffineMap.lineMap_apply, add_comm] using hc.lineMap_mem hx hy ht
  have hD : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ l ≤ k, HasDerivAt (D l) (D (l + 1) t) t := by
    intro t ht l _
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasFDerivAt (iteratedFDeriv ℝ l f)
        (fderiv ℝ (iteratedFDeriv ℝ l f) (x + t • (y - x))) (x + t • (y - x)) :=
      (((hat _ (hseg t ht)).iteratedFDeriv_right (m := 1) (i := l)
        (by exact_mod_cast le_top)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h3 := h1.comp_hasDerivAt t h2
    have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Fin m → ℝ) (Fin n → ℝ)
      (fun _ => y - x)).hasFDerivAt.comp_hasDerivAt t h3
    have h5 := (hasDerivAt_pi.1 h4) i
    have h6 : D (l + 1) t = (fderiv ℝ (iteratedFDeriv ℝ l f) (x + t • (y - x)) (y - x))
        (fun _ => y - x) i := by
      change iteratedFDeriv ℝ (l + 1) f _ _ i = _
      rw [iteratedFDeriv_succ_apply_left]; rfl
    rw [h6]; exact h5
  obtain ⟨u, hu, hT⟩ := Arche.Lessons.Derivatives.Taylor.remainder D k zero_ne_one hD
  have hu' : u ∈ Icc (0 : ℝ) 1 := by simpa using Ioo_subset_Icc_self hu
  -- those of the orders `1, …, k` vanish at `t = 0`
  have hpoly : Arche.Lessons.Derivatives.Taylor.poly D k 1 0 = f x i := by
    unfold Arche.Lessons.Derivatives.Taylor.poly
    rw [Finset.sum_eq_single 0]
    · simp [D]
    · intro l hl hl0
      have : iteratedFDeriv ℝ l f x = 0 := eq_zero_of_partials
        (hflat l (Nat.one_le_iff_ne_zero.2 hl0) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))
      simp [D, this]
    · simp
  have h1 : D 0 1 = f y i := by simp [D]
  rw [hpoly, h1] at hT
  have h2 : (f y - f x) i = D (k + 1) u / ((k + 1).factorial : ℝ) := by
    rw [Pi.sub_apply, hT]; simp
  rw [h2, norm_div, Real.norm_natCast]
  have h3 : ‖D (k + 1) u‖ ≤ max A 0 * ‖y - x‖ ^ (k + 1) := by
    have h4 := (iteratedFDeriv ℝ (k + 1) f (x + u • (y - x))).le_opNorm (fun _ => y - x)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
    have h5 : ‖D (k + 1) u‖ ≤
        ‖iteratedFDeriv ℝ (k + 1) f (x + u • (y - x)) (fun _ => y - x)‖ :=
      norm_le_pi_norm (iteratedFDeriv ℝ (k + 1) f (x + u • (y - x)) (fun _ => y - x)) i
    have h6 := (hA _ (hseg u hu')).trans (le_max_left A 0)
    exact h5.trans (h4.trans (mul_le_mul_of_nonneg_right h6 (by positivity)))
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast (k + 1).factorial_pos)).trans h3

/-- The cube with the corner `a` and the side `s`. -/
def cube (a : Fin m → ℝ) (s : ℝ) : Set (Fin m → ℝ) := Icc a (fun i => a i + s)

/-- A closed ball for the greatest coordinate is a cube. -/
lemma closedBall_eq_cube (p : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall p r = cube (fun i => p i - r) (2 * r) := by
  ext x
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := abs_le.1 (h i) <;> simp only <;> linarith
  · intro h i
    have h1 := h.1 i; have h2 := h.2 i
    simp only at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The small cube with the number `j`, of side `s / ν`. -/
def small (a : Fin m → ℝ) (s : ℝ) (ν : ℕ) (j : Fin m → Fin ν) : Set (Fin m → ℝ) :=
  cube (fun i => a i + s / ν * j i) (s / ν)

/-- The `ν ^ m` small cubes cover the cube. -/
lemma cube_subset (a : Fin m → ℝ) {s : ℝ} (hs : 0 < s) {ν : ℕ} (hν : 0 < ν) :
    cube a s ⊆ ⋃ j, small a s ν j := by
  intro x hx
  have hν' : (0 : ℝ) < ν := Nat.cast_pos.2 hν
  have key : ∀ i, ∃ j : Fin ν, a i + s / ν * j ≤ x i ∧ x i ≤ a i + s / ν * j + s / ν := by
    intro i
    have h1 : a i ≤ x i := hx.1 i
    have h2 : x i ≤ a i + s := hx.2 i
    have hd : 0 < s / ν := by positivity
    have hsν : s / ν * ν = s := by field_simp
    rcases h2.eq_or_lt with h | h
    · refine ⟨⟨ν - 1, by omega⟩, ?_⟩
      have : ((ν - 1 : ℕ) : ℝ) = ν - 1 := by rw [Nat.cast_sub hν, Nat.cast_one]
      simp only [this, h]
      constructor <;> nlinarith
    · have h3 : 0 ≤ (x i - a i) / (s / ν) := div_nonneg (by linarith) hd.le
      have h4 : (x i - a i) / (s / ν) < ν := by rw [div_lt_iff₀ hd]; nlinarith
      refine ⟨⟨⌊(x i - a i) / (s / ν)⌋₊, (Nat.floor_lt h3).2 h4⟩, ?_⟩
      have h5 := Nat.floor_le h3
      have h6 := (Nat.lt_floor_add_one ((x i - a i) / (s / ν))).le
      rw [le_div_iff₀ hd] at h5
      rw [div_le_iff₀ hd] at h6
      constructor <;> simp only <;> nlinarith
  choose j hj using key
  exact mem_iUnion.2 ⟨j, fun i => (hj i).1, fun i => (hj i).2⟩

/-- Two points of a cube of side `s` have at most the distance `s` in each coordinate. -/
lemma dist_cube {a x y : Fin m → ℝ} {s : ℝ} (hs : 0 ≤ s) (hx : x ∈ cube a s) (hy : y ∈ cube a s) :
    ‖y - x‖ ≤ s := by
  refine (pi_norm_le_iff_of_nonneg hs).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h1 := hx.1 i; have h2 := hx.2 i; have h3 := hy.1 i; have h4 := hy.2 i
  simp only at h2 h4
  constructor <;> linarith

/-- Step 2. Add the volumes of the small cubes that contain the images. -/
theorem add_volumes {C : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin n → ℝ)} {a : Fin m → ℝ}
    {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hdim : m < (k + 1) * n)
    (h : ∀ x ∈ C ∩ cube a s, ∀ y ∈ cube a s, ‖f y - f x‖ ≤ A * ‖y - x‖ ^ (k + 1)) :
    volume (f '' (C ∩ cube a s)) = 0 := by
  let K : ℝ := (2 * A) ^ n * s ^ ((k + 1) * n)
  have hK : 0 ≤ K := by positivity
  have main : ∀ ν : ℕ, 0 < ν → volume (f '' (C ∩ cube a s)) ≤ ENNReal.ofReal (K / ν) := by
    intro ν hν
    have hν' : (0 : ℝ) < ν := Nat.cast_pos.2 hν
    let r : ℝ := A * (s / ν) ^ (k + 1)
    have hr : 0 ≤ r := by positivity
    have one : ∀ j : Fin m → Fin ν, volume (f '' (C ∩ cube a s ∩ small a s ν j)) ≤
        ENNReal.ofReal ((2 * r) ^ n) := by
      intro j
      rcases (C ∩ cube a s ∩ small a s ν j).eq_empty_or_nonempty with h0 | ⟨x, hx, hxj⟩
      · rw [h0]; simp
      · -- the image lies in the cube with the centre `f x`
        have hsub : f '' (C ∩ cube a s ∩ small a s ν j) ⊆ Metric.closedBall (f x) r := by
          rintro _ ⟨y, ⟨hy, hyj⟩, rfl⟩
          rw [mem_closedBall_iff_norm]
          refine (h x hx y hy.2).trans ?_
          have := dist_cube (by positivity) hxj hyj
          change _ ≤ A * (s / ν) ^ (k + 1)
          gcongr
        refine (measure_mono hsub).trans_eq ?_
        rw [Real.volume_pi_closedBall _ hr, Fintype.card_fin]
    have hcov : f '' (C ∩ cube a s) ⊆ ⋃ j, f '' (C ∩ cube a s ∩ small a s ν j) := by
      rw [← image_iUnion, ← inter_iUnion]
      exact image_mono fun x hx => ⟨hx, cube_subset a hs hν hx.2⟩
    calc volume (f '' (C ∩ cube a s))
        ≤ ∑ j : Fin m → Fin ν, volume (f '' (C ∩ cube a s ∩ small a s ν j)) :=
          (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _j : Fin m → Fin ν, ENNReal.ofReal ((2 * r) ^ n) := Finset.sum_le_sum fun j _ => one j
      _ = ENNReal.ofReal ((ν : ℝ) ^ m * (2 * r) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hν'.le, ENNReal.ofReal_natCast, Nat.cast_pow]
      _ ≤ ENNReal.ofReal (K / ν) := by
          apply ENNReal.ofReal_le_ofReal
          have e : (ν : ℝ) ^ m * (2 * r) ^ n = K * (ν : ℝ) ^ m / (ν : ℝ) ^ ((k + 1) * n) := by
            simp only [r, K]
            rw [← mul_assoc, mul_pow, ← pow_mul, div_pow]; ring
          rw [e, div_le_div_iff₀ (by positivity) hν', mul_assoc, ← pow_succ]
          gcongr
          · exact_mod_cast hν
          · exact hdim
  have hlim : Tendsto (fun ν : ℕ => ENNReal.ofReal (K / ν)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat K)
  exact le_antisymm (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun ν hν => main ν hν⟩)) bot_le

/-- If each point of `S` has a neighbourhood whose part of `S` has an image of measure zero, then
the image of `S` has measure zero: countably many of the neighbourhoods are enough. -/
lemma null_image_of_local {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace Y] {μ : Measure Y} {f : X → Y} {S : Set X}
    (h : ∀ p ∈ S, ∃ V ∈ 𝓝 p, μ (f '' (S ∩ V)) = 0) : μ (f '' S) = 0 := by
  classical
  choose! V hV h0 using h
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := V) (s := S) fun p hp => mem_nhdsWithin_of_mem_nhds (hV p hp)
  refine measure_mono_null (t := ⋃ p ∈ t, f '' (S ∩ V p)) ?_
    ((measure_biUnion_null_iff htc).2 fun p hp => h0 p (htS hp))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion₂.2 ⟨p, hp, x, ⟨hx, hxp⟩, rfl⟩

/-- A set has Lebesgue measure zero if and only if for each `ε` it is covered by countably many
cubes whose volumes have a sum less than `ε`. -/
theorem null_iff_cubes (S : Set (Fin n → ℝ)) :
    volume S = 0 ↔ ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ (T : Set (Fin n → ℝ)) (a : T → Fin n → ℝ) (s : T → ℝ),
      T.Countable ∧ (∀ i, 0 ≤ s i) ∧ S ⊆ ⋃ i, cube (a i) (s i) ∧
      ∑' i, ENNReal.ofReal (s i ^ n) < ε := by
  have hvol : ∀ (a : Fin n → ℝ) {s : ℝ}, 0 ≤ s → volume (cube a s) = ENNReal.ofReal (s ^ n) := by
    intro a s hs
    simp [cube, Real.volume_Icc_pi, ENNReal.ofReal_pow hs]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between (pos_iff_ne_zero.2 hε)
    obtain ⟨t, r, htc, -, hr, hcov, hsum⟩ := Besicovitch.exists_closedBall_covering_tsum_measure_le
      (volume : Measure (Fin n → ℝ)) hδ.ne' (fun _ => Ioi 0) S
      (fun x _ δ hδ => ⟨δ / 2, by simp [hδ], by simp [hδ]⟩)
    rw [h, zero_add] at hsum
    have hb : ∀ x : t, Metric.closedBall (x : Fin n → ℝ) (r x) =
        cube (fun i => (x : Fin n → ℝ) i - r x) (2 * r x) := fun x =>
      closedBall_eq_cube _ (le_of_lt (hr x x.2))
    refine ⟨t, fun x i => (x : Fin n → ℝ) i - r x, fun x => 2 * r x, htc,
      fun x => mul_nonneg two_pos.le (le_of_lt (hr x x.2)), ?_, ?_⟩
    · simp_rw [← hb]
      rwa [iUnion_coe_set t fun x => Metric.closedBall (x : Fin n → ℝ) (r x)]
    · refine lt_of_le_of_lt (le_of_eq_of_le (tsum_congr fun x => ?_) hsum) hδε
      rw [hb x, hvol _ (mul_nonneg two_pos.le (le_of_lt (hr x x.2)))]
  · intro h
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
    obtain ⟨T, a, s, hT, hs, hcov, hlt⟩ := h ε hε.ne'
    have := hT.to_subtype
    rw [zero_add]
    refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
    simp_rw [hvol _ (hs _)]
    exact hlt.le

/-- `geo.manifolds.flat-points.proof`. If `(k + 1) n > m`, the set of the points at which all
partial derivatives of the orders `1, …, k` vanish has an image of measure zero. -/
theorem flat_points {U : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin n → ℝ)}
    (hdim : m < (k + 1) * n) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x ∈ U | Flat k f x}) = 0 := by
  -- countably many cubes in `U` are enough
  apply null_image_of_local
  rintro p ⟨hp, -⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)
  obtain ⟨A, hA, hb⟩ := bound (k := k) hU hf (isCompact_closedBall p r) (convex_closedBall p r) hrU
  refine ⟨_, Metric.closedBall_mem_nhds p hr, ?_⟩
  rw [closedBall_eq_cube p hr.le] at hb ⊢
  exact add_volumes (by positivity) hA hdim fun x hx y hy => hb x hx.2 hx.1.2 y hy

end Arche.Lessons.Manifolds.FlatPoints
