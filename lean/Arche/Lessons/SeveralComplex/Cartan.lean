import Mathlib
import Arche.Lessons.ComplexAnalysis.Schwarz
import Arche.Lessons.SeveralComplex.Identity

namespace Arche.Lessons.SeveralComplex.Cartan
noncomputable section
open Metric Set Filter Topology Function
open Arche.Lessons.SeveralComplex.Cauchy
open Arche.Lessons.SeveralComplex.Identity

variable {n : ℕ} {φ : Point n → Point n}

/-! ### Step 2 -/

/-- e^{iθ}Ω = Ω for all real θ. -/
def circular (Ω : Set (Point n)) :=
  ∀ θ : ℝ, (fun z => Complex.exp (θ * Complex.I) • z) '' Ω = Ω

/-- φ is bijective from U to V and holomorphic, with the holomorphic inverse χ. -/
structure Biholo (U V : Set (Point n)) (φ χ : Point n → Point n) : Prop where
  hol : holomap U φ
  maps : MapsTo φ U V
  hol' : holomap V χ
  maps' : MapsTo χ V U
  left : LeftInvOn χ φ U
  right : RightInvOn χ φ V

lemma Biholo.symm {U V : Set (Point n)} {φ χ} (h : Biholo U V φ χ) : Biholo V U χ φ :=
  ⟨h.hol', h.maps', h.hol, h.maps, h.right, h.left⟩

variable {Ω₁ Ω₂ : Set (Point n)} {χ : Point n → Point n}

/-- φ commutes with the rotations, by (a). -/
theorem rotations (o₁ : IsOpen Ω₁) (c₁ : IsConnected Ω₁) (b₁ : Bornology.IsBounded Ω₁)
    (z₁ : 0 ∈ Ω₁) (r₁ : circular Ω₁) (o₂ : IsOpen Ω₂) (r₂ : circular Ω₂)
    (h : Biholo Ω₁ Ω₂ φ χ) (h0 : φ 0 = 0) (θ : ℝ) :
    ∀ z ∈ Ω₁, φ (Complex.exp (θ * Complex.I) • z) = Complex.exp (θ * Complex.I) • φ z := by
  let e := Complex.exp (θ * Complex.I)
  have ee : Complex.exp ((-θ : ℝ) * Complex.I) = e⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have ne : e ≠ 0 := Complex.exp_ne_zero _
  have m₁ : MapsTo (fun z => e • z) Ω₁ Ω₁ := fun z hz => (r₁ θ).subset (mem_image_of_mem _ hz)
  have m₂ : MapsTo (fun z => e⁻¹ • z) Ω₂ Ω₂ := fun z hz => by
    have := (r₂ (-θ)).subset (mem_image_of_mem _ hz)
    rwa [ee] at this
  have aφ := (analytic_map o₁).mp h.hol
  have aχ := (analytic_map o₂).mp h.hol'
  have χ0 : χ 0 = 0 := by simpa [h0] using h.left z₁
  have z₂ : (0 : Point n) ∈ Ω₂ := h0 ▸ h.maps z₁
  let ψ := fun z => χ (e⁻¹ • φ (e • z))
  have s (c : ℂ) (U : Set (Point n)) : AnalyticOnNhd ℂ (fun z : Point n => c • z) U :=
    fun z _ => (c • ContinuousLinearMap.id ℂ (Point n)).analyticAt z
  have aψ : AnalyticOnNhd ℂ ψ Ω₁ := aχ.comp ((s e⁻¹ univ).comp (aφ.comp (s e _) m₁)
    (mapsTo_univ _ _)) (m₂.comp (h.maps.comp m₁))
  have dψ : fderiv ℂ ψ 0 = ContinuousLinearMap.id ℂ (Point n) := by
    have d1 : HasFDerivAt φ (fderiv ℂ φ 0) (e • (0 : Point n)) := by
      rw [smul_zero]; exact (aφ 0 z₁).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt χ (fderiv ℂ χ 0) (e⁻¹ • φ (e • (0 : Point n))) := by
      rw [smul_zero, h0, smul_zero]; exact (aχ 0 z₂).differentiableAt.hasFDerivAt
    have d3 : HasFDerivAt χ (fderiv ℂ χ 0) (φ 0) := by
      rw [h0]; exact (aχ 0 z₂).differentiableAt.hasFDerivAt
    have c1 := d3.comp 0 (aφ 0 z₁).differentiableAt.hasFDerivAt
    have c2 : HasFDerivAt (χ ∘ φ) (ContinuousLinearMap.id ℂ (Point n)) 0 :=
      (hasFDerivAt_id 0).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (o₁.mem_nhds z₁) h.left)
    have c3 := d2.comp 0 ((d1.comp 0 ((hasFDerivAt_id (0 : Point n)).const_smul e)).const_smul e⁻¹)
    have c4 : HasFDerivAt ψ _ 0 := c3
    rw [c4.fderiv]
    refine ContinuousLinearMap.ext fun y => ?_
    have k : fderiv ℂ χ 0 (fderiv ℂ φ 0 y) = y := congrArg (fun T => T y) (c1.unique c2)
    simp [ne, k]
  intro z hz
  have id := identity o₁ c₁ b₁ z₁ ((analytic_map o₁).mpr aψ)
    (h.maps'.comp (m₂.comp (h.maps.comp m₁))) (by simp [ψ, h0, χ0]) dψ hz
  have := congrArg φ id
  simp only [ψ, id_eq] at this
  rw [h.right (m₂ (h.maps (m₁ hz)))] at this
  rw [← this, smul_smul, mul_inv_cancel₀ ne, one_smul]

/-- ana.several-complex.cartan.proof, step 2. -/
theorem linear (o₁ : IsOpen Ω₁) (c₁ : IsConnected Ω₁) (b₁ : Bornology.IsBounded Ω₁)
    (z₁ : 0 ∈ Ω₁) (r₁ : circular Ω₁) (o₂ : IsOpen Ω₂) (r₂ : circular Ω₂)
    (h : Biholo Ω₁ Ω₂ φ χ) (h0 : φ 0 = 0) : ∃ L : Point n →L[ℂ] Point n, EqOn φ L Ω₁ := by
  have aφ := (analytic_map o₁).mp h.hol
  obtain ⟨p, hp⟩ := aφ 0 z₁
  -- e^{ikθ}φₖ = e^{iθ}φₖ
  have parts (θ : ℝ) (k : ℕ) (y : Point n) :
      Complex.exp (θ * Complex.I) ^ k • p k (fun _ => y) =
        Complex.exp (θ * Complex.I) • p k fun _ => y := by
    let e := Complex.exp (θ * Complex.I)
    let E : Point n →L[ℂ] Point n := e • ContinuousLinearMap.id ℂ (Point n)
    have h1 : HasFPowerSeriesAt (φ ∘ E) (p.compContinuousLinearMap E) 0 :=
      HasFPowerSeriesAt.compContinuousLinearMap (by simpa using hp)
    have h2 := hp.const_smul (c := e)
    have h3 : HasFPowerSeriesAt (e • φ) (p.compContinuousLinearMap E) 0 := h1.congr
      (Filter.eventuallyEq_of_mem (o₁.mem_nhds z₁) fun z hz =>
        rotations o₁ c₁ b₁ z₁ r₁ o₂ r₂ h h0 θ z hz)
    have h4 := parts_unique h3 h2 k y
    have h5 : p.compContinuousLinearMap E k (fun _ => y) = e ^ k • p k fun _ => y := by
      have := (p k).map_smul_univ (fun _ => e) fun _ => y
      simpa [E, FormalMultilinearSeries.compContinuousLinearMap, comp_def] using this
    exact h5.symm.trans h4
  have zero (k : ℕ) (hk : k ≠ 1) (y) : p k (fun _ => y) = 0 := by
    rcases k with _ | _ | k
    · simpa [h0] using hp.coeff_zero fun _ => y
    · exact absurd rfl hk
    · have h1 := parts (Real.pi / (k + 1)) (k + 2) y
      have kn : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      have h2 : Complex.exp ((Real.pi / (k + 1) : ℝ) * Complex.I) ^ (k + 1) = -1 := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
        congr 1; push_cast; field_simp
      rw [pow_succ, h2, neg_one_mul, neg_smul] at h1
      have h3 : (2 : ℂ) • Complex.exp ((Real.pi / (k + 1) : ℝ) * Complex.I) •
          p (k + 2) (fun _ => y) = 0 := by
        rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
      exact (smul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left two_ne_zero)).resolve_left
        (Complex.exp_ne_zero _)
  let L := fderiv ℂ φ 0
  have hL := hp.sub (L.hasFPowerSeriesAt 0)
  refine ⟨L, fun z hz => ?_⟩
  refine sub_eq_zero.mp (vanish o₁ c₁ z₁ (D := φ - L) (aφ.sub fun z _ => L.analyticAt z) hL
    (fun j y => ?_) hz)
  rcases j with _ | _ | j
  · have : p 0 (fun _ => y) - L 0 = 0 := by rw [zero 0 (by norm_num), map_zero, sub_zero]
    exact this
  · have : p 1 (fun _ => y) - L y = 0 := by
      have := congrArg (fun T => T y) hp.hasFDerivAt.fderiv
      rw [sub_eq_zero, ← constant_eq y]
      simpa using this.symm
    exact this
  · have : p (j + 2) (fun _ => y) - 0 = 0 := by rw [zero _ (by omega), sub_zero]
    exact this

/-! ### Step 3 -/

section segment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A sphere contains no segment: not even two points and their midpoint. -/
lemma noChord {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : ‖x + y‖ = 2) : x = y := by
  have eq : ‖x - y‖ ^ 2 = 0 := by
    have h := parallelogram_law_with_norm ℂ x y
    rw [hx, hy, hm] at h
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eq))

/-- The point (1,t,0,...) on the border of the polydisc. -/
def edge (i j : Fin n) (t : ℂ) : Point n := fun k => if k = i then 1 else if k = j then t else 0

lemma edgeNorm (i j : Fin n) {t : ℂ} (ht : ‖t‖ ≤ 1) : ‖edge i j t‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    unfold edge
    split_ifs <;> simp [ht]
  · simpa [edge] using norm_le_pi_norm (edge i j t) i

lemma boundary (L : Point n ≃L[ℂ] E) (h : L '' ball 0 1 = ball 0 1) {x : Point n}
    (hx : ‖x‖ = 1) : ‖L x‖ = 1 := by
  have H := L.toHomeomorph.image_frontier (ball 0 1)
  change L '' frontier (ball 0 1) = frontier (L '' ball 0 1) at H
  rw [h, frontier_ball _ one_ne_zero, frontier_ball _ one_ne_zero] at H
  have mem : L x ∈ sphere (0 : E) 1 :=
    H ▸ (show L x ∈ L '' sphere 0 1 from ⟨x, by simpa [mem_sphere] using hx, rfl⟩)
  simpa [mem_sphere] using mem

/-- No linear map takes the polydisc to the ball. -/
theorem linearObstruction (hn : 2 ≤ n) (L : Point n ≃L[ℂ] E) : L '' ball 0 1 ≠ ball 0 1 := by
  intro h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : j ≠ i := by simp [i, j]
  let x := edge i j 0
  let y := edge i j (1/2)
  let m := edge i j (1/4)
  have hx : ‖L x‖ = 1 := boundary L h (edgeNorm i j (by simp))
  have hy : ‖L y‖ = 1 := boundary L h (edgeNorm i j (by norm_num [norm_div]))
  have hm : ‖L m‖ = 1 := boundary L h (edgeNorm i j (by norm_num [norm_div]))
  have mid : x + y = (2 : ℂ) • m := by
    funext k
    simp only [x, y, m, edge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hs : ‖L x + L y‖ = 2 := by
    rw [← map_add, mid, map_smul, norm_smul, hm]
    norm_num
  have eq := congrFun (L.injective (noChord hx hy hs)) j
  norm_num [x, y, edge, ne] at eq
end segment

def polydisc (n : ℕ) : Set (Point n) := {z | ∀ j, ‖z j‖ < 1}
def roundBall (n : ℕ) : Set (Point n) := {z | ∑ j, ‖z j‖ ^ 2 < 1}

lemma polydisc_eq : polydisc n = ball 0 1 := by
  ext z; simp [polydisc, pi_norm_lt_iff]

lemma round_eq : roundBall n = EuclideanSpace.equiv (Fin n) ℂ '' ball 0 1 := by
  have key (y : EuclideanSpace ℂ (Fin n)) :
      ∑ j, ‖EuclideanSpace.equiv (Fin n) ℂ y j‖ ^ 2 < 1 ↔ y ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, one_pow]
    rfl
  ext z
  constructor
  · intro hz
    refine ⟨(EuclideanSpace.equiv (Fin n) ℂ).symm z, (key _).mp ?_,
      (EuclideanSpace.equiv (Fin n) ℂ).apply_symm_apply z⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

lemma exp_norm (θ : ℝ) : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma circular_of {U : Set (Point n)}
    (h : ∀ c : ℂ, ‖c‖ = 1 → ∀ z ∈ U, c • z ∈ U) : circular U := by
  intro θ
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact h _ (exp_norm θ) y hy
  · intro hz
    refine ⟨(Complex.exp (θ * Complex.I))⁻¹ • z, h _ (by rw [norm_inv, exp_norm, inv_one]) z hz, ?_⟩
    simp [smul_smul]

lemma polydisc_good : IsOpen (polydisc n) ∧ IsConnected (polydisc n) ∧
    Bornology.IsBounded (polydisc n) ∧ 0 ∈ polydisc n ∧ circular (polydisc n) := by
  refine ⟨polydisc_eq ▸ isOpen_ball, polydisc_eq ▸ isConnected_ball one_pos,
    polydisc_eq ▸ isBounded_ball, fun j => by simp, circular_of fun c hc z hz j => ?_⟩
  simpa [hc] using hz j

lemma round_good : IsOpen (roundBall n) ∧ IsConnected (roundBall n) ∧
    Bornology.IsBounded (roundBall n) ∧ 0 ∈ roundBall n ∧ circular (roundBall n) := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_, ?_, by simp [roundBall],
    circular_of fun c hc z hz => ?_⟩
  · rw [round_eq]
    exact (isConnected_ball one_pos).image _
      (EuclideanSpace.equiv (Fin n) ℂ).continuous.continuousOn
  · rw [round_eq]
    exact ((EuclideanSpace.equiv (Fin n) ℂ :
      EuclideanSpace ℂ (Fin n) →L[ℂ] Point n)).lipschitzWith.isBounded_image isBounded_ball
  · simpa [roundBall, hc] using hz

/-- The disc automorphisms, used in each coordinate, take 0 to c. -/
lemma move {c : Point n} (hc : c ∈ polydisc n) :
    ∃ σ τ, Biholo (polydisc n) (polydisc n) σ τ ∧ σ 0 = c := by
  have D (z : ℂ) : z ∈ ComplexAnalysis.Schwarz.D ↔ ‖z‖ < 1 := mem_ball_zero_iff
  have sym (j) : ComplexAnalysis.Schwarz.Sym (ComplexAnalysis.Schwarz.phi (-c j)) :=
    ComplexAnalysis.Schwarz.classification.mpr
      ⟨-c j, (D _).mpr (by rw [norm_neg]; exact hc j), 1, norm_one, fun z _ => (one_mul _).symm⟩
  choose df mf h dh mh l r using sym
  have hol {g : Fin n → ℂ → ℂ} (dg : ∀ j, DifferentiableOn ℂ (g j) ComplexAnalysis.Schwarz.D) :
      holomap (polydisc n) fun z j => g j (z j) := by
    refine (analytic_map polydisc_good.1).mpr (AnalyticOnNhd.pi fun j z hz => ?_)
    exact AnalyticAt.comp (g := g j) (f := fun z : Point n => z j)
      ((dg j).analyticAt (isOpen_ball.mem_nhds ((D _).mpr (hz j))))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt z)
  refine ⟨fun z j => ComplexAnalysis.Schwarz.phi (-c j) (z j), fun z j => h j (z j),
    ⟨hol df, fun z hz j => (D _).mp (mf j ((D _).mpr (hz j))), hol dh,
      fun z hz j => (D _).mp (mh j ((D _).mpr (hz j))),
      fun z hz => funext fun j => l j ((D _).mpr (hz j)),
      fun z hz => funext fun j => r j ((D _).mpr (hz j))⟩, ?_⟩
  funext j
  simp [ComplexAnalysis.Schwarz.phi]

/-- ana.several-complex.cartan.proof, step 3 (Poincaré). -/
theorem poincare (hn : 2 ≤ n) (φ χ : Point n → Point n) :
    ¬ Biholo (polydisc n) (roundBall n) φ χ := by
  intro h
  obtain ⟨oD, cD, bD, zD, rD⟩ := polydisc_good (n := n)
  obtain ⟨oB, cB, bB, zB, rB⟩ := round_good (n := n)
  obtain ⟨σ, τ, hσ, σ0⟩ := move (h.maps' zB)
  have g : Biholo (polydisc n) (roundBall n) (φ ∘ σ) (τ ∘ χ) :=
    ⟨(analytic_map oD).mpr (((analytic_map oD).mp h.hol).comp ((analytic_map oD).mp hσ.hol) hσ.maps),
      h.maps.comp hσ.maps,
      (analytic_map oB).mpr
        (((analytic_map oD).mp hσ.hol').comp ((analytic_map oB).mp h.hol') h.maps'),
      hσ.maps'.comp h.maps',
      fun z hz => by simp only [comp_apply, h.left (hσ.maps hz), hσ.left hz],
      fun z hz => by simp only [comp_apply, hσ.right (h.maps' hz), h.right hz]⟩
  have g0 : (φ ∘ σ) 0 = 0 := by rw [comp_apply, σ0, h.right zB]
  obtain ⟨L, hL⟩ := linear oD cD bD zD rD oB rB g g0
  -- L is bijective on ℂⁿ
  have inj : Injective (L : Point n →ₗ[ℂ] Point n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx : L x = 0 := hx
    obtain ⟨t, t0, ht⟩ : ∃ t : ℂ, t ≠ 0 ∧ t • x ∈ polydisc n := by
      have c : Tendsto (fun t : ℂ => t • x) (𝓝[≠] 0) (𝓝 0) := by
        have : Continuous fun t : ℂ => t • x := by fun_prop
        simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      obtain ⟨t, h1, h2⟩ := ((c.eventually (oD.mem_nhds zD)).and self_mem_nhdsWithin).exists
      exact ⟨t, h2, h1⟩
    have e : (φ ∘ σ) (t • x) = (φ ∘ σ) 0 := by rw [hL ht, hL zD, map_smul, hx, smul_zero, map_zero]
    exact (smul_eq_zero.mp (g.left.injOn ht zD e)).resolve_left t0
  let T : Point n ≃L[ℂ] Point n :=
    (LinearEquiv.ofInjectiveEndo (L : Point n →ₗ[ℂ] Point n) inj).toContinuousLinearEquiv
  have T_eq (z) : T z = L z := rfl
  have im : T '' polydisc n = roundBall n := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [T_eq, ← hL hy]; exact g.maps hy
    · intro hz
      exact ⟨_, g.maps' hz, by rw [T_eq, ← hL (g.maps' hz)]; exact g.right hz⟩
  refine linearObstruction hn (T.trans (EuclideanSpace.equiv (Fin n) ℂ).symm) ?_
  change (fun z => (EuclideanSpace.equiv (Fin n) ℂ).symm (T z)) '' ball 0 1 = ball 0 1
  rw [← image_image (EuclideanSpace.equiv (Fin n) ℂ).symm T, ← polydisc_eq, im, round_eq,
    image_image]
  simp only [ContinuousLinearEquiv.symm_apply_apply, image_id']

/-- ana.several-complex.cartan.proof: (a) a map of a bounded domain to itself that is the identity
to first order at a fixed point is the identity; (b) biholomorphic maps between circular bounded
domains that fix 0 are linear; (c) the ball and the polydisc are not equivalent. -/
theorem cartan {n : ℕ} :
    (∀ (Ω : Set (Point n)) (a : Point n) (φ : Point n → Point n), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → a ∈ Ω → holomap Ω φ → MapsTo φ Ω Ω → φ a = a →
      fderiv ℂ φ a = ContinuousLinearMap.id ℂ (Point n) → ∀ z ∈ Ω, φ z = z) ∧
    (∀ (Ω₁ Ω₂ : Set (Point n)) (φ χ : Point n → Point n),
      IsOpen Ω₁ → IsConnected Ω₁ → Bornology.IsBounded Ω₁ → 0 ∈ Ω₁ → circular Ω₁ →
      IsOpen Ω₂ → IsConnected Ω₂ → Bornology.IsBounded Ω₂ → 0 ∈ Ω₂ → circular Ω₂ →
      Biholo Ω₁ Ω₂ φ χ → φ 0 = 0 → ∃ L : Point n →ₗ[ℂ] Point n, ∀ z ∈ Ω₁, φ z = L z) ∧
    (2 ≤ n → ∀ φ χ : Point n → Point n, ¬ Biholo {z | ∑ j, ‖z j‖ ^ 2 < 1} {z | ∀ j, ‖z j‖ < 1} φ χ ∧
      ¬ Biholo {z | ∀ j, ‖z j‖ < 1} {z | ∑ j, ‖z j‖ ^ 2 < 1} φ χ) := by
  refine ⟨fun Ω a φ ho hc hb ha hφ mφ fix d => identity ho hc hb ha hφ mφ fix d, ?_,
    fun hn φ χ => ⟨fun h => poincare hn χ φ h.symm, poincare hn φ χ⟩⟩
  intro Ω₁ Ω₂ φ χ o₁ c₁ b₁ z₁ r₁ o₂ _ _ _ r₂ h h0
  obtain ⟨L, hL⟩ := linear o₁ c₁ b₁ z₁ r₁ o₂ r₂ h h0
  exact ⟨L, hL⟩

end
end Arche.Lessons.SeveralComplex.Cartan
