import Arche.Lessons.PlaneFlows.Lasalle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Arche.Lessons.PlaneFlows.DampedPendulum
open Set Filter Topology Metric
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The system `θ' = y`, `y' = -sin θ - c y`. -/
def field (c : ℝ) (p : Plane) : Plane := !₂[p 1, -Real.sin (p 0) - c * p 1]

/-- The energy. -/
def energy (p : Plane) : ℝ := 1 / 2 * p 1 ^ 2 - Real.cos (p 0)

variable {c : ℝ}

lemma smooth : ContDiffOn ℝ 1 (field c) univ :=
  contDiffOn_pair (contDiff_coord 1).contDiffOn
    (((Real.contDiff_sin.comp (contDiff_coord 0)).neg).sub
      (contDiff_const.mul (contDiff_coord 1))).contDiffOn

lemma smoothV : ContDiffOn ℝ 1 energy univ :=
  ((contDiff_const.mul ((contDiff_coord 1).pow 2)).sub
    (Real.contDiff_cos.comp (contDiff_coord 0))).contDiffOn

/-- The energy decreases at the rate `c y²`. -/
lemma energy_lie (p : Plane) : lie (field c) energy p = -c * p 1 ^ 2 := by
  have d := (((hasFDerivAt_coord 1 p).pow 2).const_mul (1 / 2 : ℝ)).sub (hasFDerivAt_coord 0 p).cos
  rw [lie_eq, show energy = fun p : Plane => 1 / 2 * p 1 ^ 2 - Real.cos (p 0) from rfl]
  erw [d.fderiv]
  simp [field]; ring

/-- The set of Step 1. -/
def K (h : ℝ) : Set Plane := {p | |p 0| ≤ Real.pi ∧ energy p ≤ h}

lemma norm_sq (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma compact (h : ℝ) : IsCompact (K h) := by
  have ce : Continuous energy := contDiffOn_univ.1 smoothV |>.continuous
  have c0 : Continuous fun p : Plane => p 0 := (contDiff_coord (n := 1) 0).continuous
  refine isCompact_of_isClosed_isBounded
    ((isClosed_le c0.abs continuous_const).inter (isClosed_le ce continuous_const))
    ((isBounded_closedBall (x := (0:Plane)) (r := √(Real.pi ^ 2 + 2 * (h + 1)))).subset ?_)
  rintro p ⟨h0, h1⟩
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  have a := pow_le_pow_left₀ (abs_nonneg _) h0 2
  rw [sq_abs] at a
  rw [energy] at h1
  rw [norm_sq]
  linarith [Real.cos_le_one (p 0)]

/-- For `h < 1` the angles in `K` are smaller than `π`. -/
lemma inside {h : ℝ} (h1 : h < 1) {p : Plane} (hp : energy p ≤ h) : |p 0| ≠ Real.pi := by
  intro e
  have : Real.cos (p 0) = -1 := by rw [← Real.cos_abs, e, Real.cos_pi]
  rw [energy, this] at hp
  nlinarith [sq_nonneg (p 1)]

/-- Step 1. `K` is positively invariant. -/
lemma step1 (hc : 0 < c) {h : ℝ} (h1 : h < 1) : PosInvariant (field c) univ (K h) := by
  refine ⟨subset_univ _, fun w hw => exists_forward isOpen_univ smooth (compact h) (subset_univ _) hw
    fun T hT x hx x0 => ?_⟩
  have en (t) (ht : t ∈ Icc 0 T) : energy (x t) ≤ h := by
    have := hx.antitone' isOpen_univ smoothV (convex_Icc 0 T)
      (fun t _ => by rw [energy_lie]; nlinarith [sq_nonneg (x t 1)]) ⟨le_rfl, hT⟩ ht ht.1
    exact this.trans (by simp only [x0]; exact hw.2)
  intro t ht
  refine ⟨?_, en t ht⟩
  by_contra! far
  have ca : ContinuousOn (fun s => |x s 0|) (Icc 0 t) :=
    ((contDiff_coord (n := 1) 0).continuous.comp_continuousOn
      (hx.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))).abs
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht.1 ca ⟨x0 ▸ hw.1, far.le⟩
  exact inside h1 (en s ⟨hs.1, hs.2.trans ht.2⟩) e

/-- Step 2. The only solution in `K` that keeps `y = 0` is the state of rest. -/
lemma step2 (hc : 0 < c) {h : ℝ} (h0 : -1 ≤ h) (h1 : h < 1) :
    ⋃₀ {N | Invariant (field c) univ N ∧
      N ⊆ {x | x ∈ K h ∧ inner ℝ (gradient energy x) (field c x) = 0}} = {0} := by
  have f0 : field c 0 = 0 := by ext i; fin_cases i <;> simp [field]
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨{0}, ⟨⟨subset_univ _, ?_⟩, ?_⟩, rfl⟩)
  · rintro y ⟨N, ⟨inv, hN⟩, hy⟩
    obtain ⟨z, hz, z0, hzN⟩ := inv.2 y hy
    have y0 (t) : z t 1 = 0 := by
      have := (hN (hzN t)).2
      change lie (field c) energy (z t) = 0 at this
      rw [energy_lie] at this
      simpa [hc.ne'] using this
    have d := (hasDerivWithinAt_coord (hz 0 trivial).2 1).hasDerivAt univ_mem
    rw [funext y0] at d
    have y1 : y 1 = 0 := by simpa [z0] using y0 0
    have s : Real.sin (y 0) = 0 := by
      have := d.unique (hasDerivAt_const _ _)
      simpa [field, z0, y1] using this
    have k := (hN hy).1
    have lt := abs_lt.1 (lt_of_le_of_ne k.1 (inside h1 k.2))
    have e0 := (Real.sin_eq_zero_iff_of_lt_of_lt lt.1 lt.2).1 s
    ext i
    fin_cases i
    · exact e0
    · exact y1
  · rintro _ rfl
    exact ⟨fun _ => 0, fun t _ => ⟨trivial, by rw [f0]; exact hasDerivWithinAt_const _ _ _⟩, rfl,
      fun _ => rfl⟩
  · rintro _ rfl
    exact ⟨⟨by simp [Real.pi_pos.le], by simpa [energy] using h0⟩, by rw [f0, inner_zero_right]⟩

/-- `θ` moves by `θ'' = -sin θ - c θ'` for `t ≥ 0`, and `y` is its derivative. -/
def Motion (c : ℝ) (θ y : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t →
  HasDerivWithinAt θ (y t) (Ici 0) t ∧
    HasDerivWithinAt y (-Real.sin (θ t) - c * y t) (Ici 0) t

/-- x.ana.plane-flows.damped-pendulum.solution. For every start with `|θ(0)| < π` and `E(0) < 1`
there is exactly one motion for all `t ≥ 0`, and it tends to rest. -/
theorem pendulum (hc : 0 < c) {θ₀ y₀ : ℝ} (hθ : |θ₀| < Real.pi)
    (hE : 1 / 2 * y₀ ^ 2 - Real.cos θ₀ < 1) :
    (∃ θ y, Motion c θ y ∧ θ 0 = θ₀ ∧ y 0 = y₀ ∧
      ∀ η u, Motion c η u → η 0 = θ₀ → u 0 = y₀ → EqOn η θ (Ici 0) ∧ EqOn u y (Ici 0)) ∧
    ∀ θ y, Motion c θ y → θ 0 = θ₀ → y 0 = y₀ →
      Tendsto θ atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / 2 * y₀ ^ 2 - Real.cos θ₀ := ⟨_, rfl⟩
  have h1 : h < 1 := hh ▸ hE
  have h0 : -1 ≤ h := by rw [hh]; nlinarith [Real.cos_le_one θ₀, sq_nonneg y₀]
  have start : (!₂[θ₀, y₀] : Plane) ∈ K h := ⟨by simpa using hθ.le, by simp [energy, hh]⟩
  have sys {θ y} (m : Motion c θ y) :
      IsSol (field c) univ (fun t => (!₂[θ t, y t] : Plane)) (Ici 0) := fun t ht =>
    ⟨trivial, (hasDerivWithinAt_pair (m t ht).1 (m t ht).2).congr_deriv (by simp [field])⟩
  have L := Lasalle.lasalle isOpen_univ smooth smoothV (compact h) (step1 hc h1)
    (fun p _ => by
      change lie (field c) energy p ≤ 0
      rw [energy_lie]; nlinarith [sq_nonneg (p 1)]) rfl
  constructor
  · obtain ⟨z, hz, z0, -⟩ := (step1 hc h1).2 _ start
    refine ⟨fun t => z t 0, fun t => z t 1, fun t ht => ⟨?_, ?_⟩, by simp [z0], by simp [z0],
      fun η u m e0 e1 => ?_⟩
    · simpa [field] using hasDerivWithinAt_coord (hz t ht).2 0
    · simpa [field] using hasDerivWithinAt_coord (hz t ht).2 1
    · have := (sys m).eqOn isOpen_univ smooth hz isPreconnected_Ici self_mem_Ici
        (by simp only [e0, e1, z0])
      exact ⟨fun t ht => by simp [← this ht], fun t ht => by simp [← this ht]⟩
  · intro θ y m e0 e1
    have t := L.2.2 0 (step2 hc h0 h1) _ (sys m) (by simp only [e0, e1]; exact start)
    have co (i : Fin 2) := ((contDiff_coord (n := 1) i).continuous.tendsto (0:Plane)).comp t
    exact ⟨by simpa [Function.comp_def] using co 0, by simpa [Function.comp_def] using co 1⟩
end
end Arche.Lessons.PlaneFlows.DampedPendulum
