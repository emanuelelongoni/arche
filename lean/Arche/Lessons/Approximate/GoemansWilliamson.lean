import Arche.Lessons.Approximate.RandomPlane
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
A cut from vectors: the relaxation of the largest cut by unit vectors, and the random hyperplane.
Step 2 of the proof is in `RandomPlane.lean`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace Classical
namespace Arche.Lessons.Approximate.GoemansWilliamson
open RandomPlane

/-! ### Step 3: an inequality for angles -/

/-- The partial sums of the exponential series at `2.33 i` determine `cos` and `sin`. -/
lemma values : -0.6884 < cos 2.33 ∧ 0.7253 < sin 2.33 ∧ sin 2.33 < 0.7254 := by
  have n : ‖((2.33 : ℝ) : ℂ) * Complex.I‖ = 2.33 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; norm_num
  have h := Complex.exp_bound' (x := ((2.33 : ℝ) : ℂ) * Complex.I) (n := 16) (by
    rw [n]; norm_num)
  rw [n] at h
  have re := (Complex.abs_re_le_norm _).trans h
  have im := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re] at re
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at im
  have s : ∑ m ∈ Finset.range 16, (((2.33 : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ((∑ m ∈ Finset.range 8, (-1) ^ m * (2.33 : ℝ) ^ (2 * m) / (2 * m).factorial : ℝ) : ℂ) +
      ((∑ m ∈ Finset.range 8, (-1) ^ m * (2.33 : ℝ) ^ (2 * m + 1) / (2 * m + 1).factorial : ℝ) : ℂ)
        * Complex.I := by
    rw [show 16 = 2 * 8 from rfl]
    generalize 8 = N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N]
      have e : Complex.I ^ (2 * N) = (-1) ^ N := by rw [pow_mul, Complex.I_sq]
      rw [mul_pow, mul_pow, pow_succ Complex.I, e]
      push_cast; ring
  rw [s] at re im
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
    sub_zero] at re im
  rw [abs_le] at re im
  norm_num [Finset.sum_range_succ, Nat.factorial] at re im
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith [re.1, re.2, im.1, im.2]

/-- Step 3: `θ/π ≥ 0.878 (1 - cos θ)/2` for `0 ≤ θ ≤ π`. -/
theorem step3 {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : 0.878 * ((1 - cos θ) / 2) ≤ θ / π := by
  have p0 := pi_pos
  set c := 0.439 * π with hc
  have c1 : 1.3791 < c := by have := pi_gt_d6; rw [hc]; linarith
  have c2 : c < 1.3792 := by have := pi_lt_d6; rw [hc]; linarith
  let f : ℝ → ℝ := fun x => x - c * (1 - cos x)
  suffices 0 ≤ f θ by
    rw [le_div_iff₀ p0]
    have : θ - 0.439 * π * (1 - cos θ) = f θ := rfl
    linarith
  rcases le_total θ (π / 2) with h | h
  · -- `1 - cos θ` lies below the chord
    have chord := one_sub_mul_le_cos h0 h
    have : c * (1 - cos θ) ≤ c * (2 / π * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e : c * (2 / π * θ) = 0.878 * θ := by rw [hc]; field_simp; ring
    change 0 ≤ θ - c * (1 - cos θ)
    linarith
  -- `f` is convex on `[π/2, π]`
  have d (x : ℝ) : HasDerivAt f (1 - c * sin x) x := by
    have := (hasDerivAt_id x).sub (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)).const_mul c)
    convert! this using 1; ring
  have d2 (x : ℝ) : HasDerivAt (fun x => 1 - c * sin x) (-c * cos x) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_sin x).const_mul c)
    convert! this using 1; ring
  have conv : ConvexOn ℝ (Icc (π / 2) π) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt)
      (fun x _ => (d2 x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have := cos_nonpos_of_pi_div_two_le_of_le hx.1.le (by linarith [hx.2])
    nlinarith
  -- the tangent at `t = 2.33`
  obtain ⟨v1, v2, v3⟩ := values
  have tl : π / 2 < 2.33 := by have := pi_lt_d2; linarith
  have tr : (2.33 : ℝ) < π := by have := pi_gt_d2; linarith
  have tm : (2.33 : ℝ) ∈ Icc (π / 2) π := ⟨tl.le, tr.le⟩
  have ft : 0.0013 < f 2.33 := by
    change _ < 2.33 - c * (1 - cos 2.33)
    have : c * (1 - cos 2.33) ≤ 1.3792 * 1.6884 := by
      refine mul_le_mul c2.le (by linarith) ?_ (by norm_num)
      linarith [cos_le_one 2.33]
    norm_num at this ⊢; linarith
  have s1 : -0.0005 < 1 - c * sin 2.33 := by
    have : c * sin 2.33 ≤ 1.3792 * 0.7254 := mul_le_mul c2.le v3.le (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  have s2 : 1 - c * sin 2.33 < 0 := by
    have : 1.3791 * 0.7253 ≤ c * sin 2.33 := mul_le_mul c1.le v2.le (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  have tangent : f 2.33 + (1 - c * sin 2.33) * (θ - 2.33) ≤ f θ := by
    rcases lt_trichotomy θ 2.33 with h' | h' | h'
    · have := conv.slope_le_of_hasDerivAt ⟨h, h1⟩ tm h' (d 2.33)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
    · rw [h']; simp
    · have := conv.le_slope_of_hasDerivAt tm ⟨h, h1⟩ h' (d 2.33)
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
  have near : θ - 2.33 < 1 := by have := pi_lt_d2; linarith
  have : -0.0005 ≤ (1 - c * sin 2.33) * (θ - 2.33) := by
    rcases le_total 0 (θ - 2.33) with h' | h'
    · nlinarith
    · exact le_trans (by norm_num) (mul_nonneg_of_nonpos_of_nonpos s2.le h')
  norm_num at this ft
  linarith

/-! ### Cuts and vectors -/

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)

/-- The pair has one end in `A` and one end outside `A`. -/
def Separated (A : Set V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => ¬ (x ∈ A ↔ y ∈ A), fun x y => by simp only [iff_comm]⟩

omit [Fintype V] in
@[simp] lemma separated_mk (A : Set V) (x y : V) :
    Separated A s(x, y) ↔ ¬ (x ∈ A ↔ y ∈ A) := Iff.rfl

/-- The weight of the cut into `A` and its complement. -/
def cutWeight (A : Set V) : ℝ := ∑ e ∈ G.edgeFinset, if Separated A e then w e else 0

/-- `(1 - ⟨v_x, v_y⟩)/2`. -/
def term {ι : Type*} [Fintype ι] (v : V → EuclideanSpace ℝ ι) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => (1 - ⟪v x, v y⟫) / 2, fun x y => by simp only [real_inner_comm]⟩

/-- The sum `W(v)` over the edges. -/
def W {ι : Type*} [Fintype ι] (v : V → EuclideanSpace ℝ ι) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * term v e

/-- The largest weight of a cut. -/
def IsMc (m : ℝ) : Prop := IsGreatest (range (cutWeight G w)) m

/-- The largest value of `W` for unit vectors in `ℝⁿ`, where `n` is the number of vertices. -/
def IsSigma (s : ℝ) : Prop :=
  IsGreatest {a | ∃ v : V → EuclideanSpace ℝ (Fin (Fintype.card V)), (∀ x, ‖v x‖ = 1) ∧ W G w v = a} s

variable {G w}

lemma exists_mc : ∃ m, IsMc G w m := by
  obtain ⟨A, hA⟩ := Finite.exists_max (cutWeight G w)
  exact ⟨_, ⟨A, rfl⟩, by rintro _ ⟨B, rfl⟩; exact hA B⟩

lemma exists_unit (V : Type*) [Fintype V] [Nonempty V] :
    ∃ e : EuclideanSpace ℝ (Fin (Fintype.card V)), ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, Fintype.card_pos⟩ 1, by simp⟩

/-- Step 1: `W` has a largest value, by compactness. -/
lemma exists_sigma [Nonempty V] : ∃ s, IsSigma G w s := by
  let E := EuclideanSpace ℝ (Fin (Fintype.card V))
  let K : Set (V → E) := univ.pi fun _ => Metric.sphere 0 1
  have comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere 0 1
  have ne : K.Nonempty := by
    obtain ⟨e, he⟩ := exists_unit V
    exact ⟨fun _ => e, fun x _ => mem_sphere_zero_iff_norm.mpr he⟩
  have cont : Continuous (W G w : (V → E) → ℝ) := by
    unfold W
    refine continuous_finsetSum _ fun e _ => continuous_const.mul ?_
    induction e using Sym2.inductionOn with
    | _ x y =>
      change Continuous fun v : V → E => (1 - ⟪v x, v y⟫) / 2
      fun_prop
  obtain ⟨v, hv, best⟩ := comp.exists_isMaxOn ne cont.continuousOn
  have mem (v : V → E) : v ∈ K ↔ ∀ x, ‖v x‖ = 1 := by simp [K]
  refine ⟨_, ⟨v, (mem v).mp hv, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact best ((mem u).mpr hu)

/-- Step 1: a cut gives vectors `e` and `-e` with the same value. -/
lemma cut_vectors {ι : Type*} [Fintype ι] {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) (A : Set V) :
    W G w (fun x => if x ∈ A then e else -e) = cutWeight G w A := by
  refine Finset.sum_congr rfl fun p _ => ?_
  induction p using Sym2.inductionOn with
  | _ x y =>
    simp only [term, Sym2.lift_mk, separated_mk]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, he]

lemma mc_le_sigma [Nonempty V] {m s : ℝ} (hm : IsMc G w m) (hs : IsSigma G w s) : m ≤ s := by
  obtain ⟨A, rfl⟩ := hm.1
  obtain ⟨e, he⟩ := exists_unit V
  exact hs.2 ⟨_, fun x => by split_ifs <;> simp [he], cut_vectors he A⟩

variable {ι : Type*} [Fintype ι]

/-- The random cut into the vertices with `⟨g, v_x⟩ > 0` and the others. -/
def side (v : V → EuclideanSpace ℝ ι) (g : ι → ℝ) : Set V := {x | 0 < dot g (v x)}

omit [Fintype V] in
lemma measurable_side (v : V → EuclideanSpace ℝ ι) (e : Sym2 V) :
    MeasurableSet {g | Separated (side v g) e} := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have a (z : V) : MeasurableSet {g : ι → ℝ | 0 < dot g (v z)} :=
      measurableSet_lt measurable_const (measurable_dot (v z))
    exact ((a x).iff (a y)).compl

lemma integrable_cut (v : V → EuclideanSpace ℝ ι) :
    Integrable (fun g => cutWeight G w (side v g)) (law ι) := by
  unfold cutWeight
  refine integrable_finsetSum _ fun e _ => ?_
  have : (fun g => if Separated (side v g) e then w e else 0) =
      {g | Separated (side v g) e}.indicator fun _ => w e := by ext; simp [indicator]
  rw [this]
  exact (integrable_const _).indicator (measurable_side v e)

/-- The expected weight is the sum of the weights times the probabilities. -/
lemma mean_cut (v : V → EuclideanSpace ℝ ι) :
    ∫ g, cutWeight G w (side v g) ∂law ι =
      ∑ e ∈ G.edgeFinset, w e * (law ι).real {g | Separated (side v g) e} := by
  have r (e : Sym2 V) : (fun g => if Separated (side v g) e then w e else 0) =
      {g | Separated (side v g) e}.indicator fun _ => w e := by ext; simp [indicator]
  unfold cutWeight
  rw [integral_finsetSum _ fun e _ => by
    rw [r]; exact (integrable_const _).indicator (measurable_side v e)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [r, integral_indicator_const _ (measurable_side v e), smul_eq_mul, mul_comm]

omit [Fintype V] in
/-- An edge is separated with probability `θ/π`. -/
lemma chance {v : V → EuclideanSpace ℝ ι} (hv : ∀ x, ‖v x‖ = 1) (x y : V) :
    (law ι).real {g | Separated (side v g) s(x, y)} =
      InnerProductGeometry.angle (v x) (v y) / π := separated (hv x) (hv y)

/-- Step 4, part (b). -/
lemma expected (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {v : V → EuclideanSpace ℝ ι}
    (hv : ∀ x, ‖v x‖ = 1) : 0.878 * W G w v ≤ ∫ g, cutWeight G w (side v g) ∂law ι := by
  rw [mean_cut, W, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have w0 := hw e (SimpleGraph.mem_edgeFinset.mp he)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ w0
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [chance hv]
    have := step3 (InnerProductGeometry.angle_nonneg (v x) (v y))
      (InnerProductGeometry.angle_le_pi (v x) (v y))
    rw [InnerProductGeometry.cos_angle, hv, hv] at this
    simpa [term] using this

/-- comb.approx.goemans-williamson.proof, parts (a), (b) and (c). In (b) the vectors may lie in any
`ℝ^ι` and the coordinates of `g` are independent and standard normal. -/
theorem goemansWilliamson [Nonempty V] (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    ∃ mc σ, IsMc G w mc ∧ IsSigma G w σ ∧ mc ≤ σ ∧
      (∀ v : V → EuclideanSpace ℝ (Fin (Fintype.card V)), (∀ x, ‖v x‖ = 1) →
        Integrable (fun g : Fin (Fintype.card V) → ℝ => cutWeight G w {x | 0 < ∑ i, g i * v x i})
          (Measure.pi fun _ => gaussianReal 0 1) ∧
        0.878 * W G w v ≤ ∫ g : Fin (Fintype.card V) → ℝ,
          cutWeight G w {x | 0 < ∑ i, g i * v x i} ∂Measure.pi fun _ => gaussianReal 0 1) ∧
      0.878 * σ ≤ mc := by
  obtain ⟨mc, hm⟩ := exists_mc (G := G) (w := w)
  obtain ⟨σ, hs⟩ := exists_sigma (G := G) (w := w)
  refine ⟨mc, σ, hm, hs, mc_le_sigma hm hs, fun v hv => ⟨integrable_cut v, expected hw hv⟩, ?_⟩
  -- the mean is not larger than the largest weight
  obtain ⟨v, hv, rfl⟩ := hs.1
  refine (expected hw hv).trans ?_
  calc ∫ g, cutWeight G w (side v g) ∂law _ ≤ ∫ _g, mc ∂law (Fin (Fintype.card V)) :=
        integral_mono (integrable_cut v) (integrable_const _) fun g => hm.2 ⟨_, rfl⟩
    _ = mc := by simp

end Arche.Lessons.Approximate.GoemansWilliamson
