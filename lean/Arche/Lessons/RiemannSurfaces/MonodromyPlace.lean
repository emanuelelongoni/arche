import Arche.Lessons.RiemannSurfaces.MonodromyLoops
import Arche.Lessons.RiemannSurfaces.PuncturesSheets
import Arche.Lessons.RiemannSurfaces.RiemannHurwitzMove
import Arche.Lessons.RiemannSurfaces.Sphere

/-! The sphere without the points `s 0, …, s k` is homeomorphic to the plane without the points
`0, -1, …, -(k - 1)`, by a map that is simple near the points. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyPlace
noncomputable section
open Set Topology Filter Metric Arche.Lessons.RiemannSurfaces.Shared
  Arche.Lessons.RiemannSurfaces.PuncturesDisc Arche.Lessons.RiemannSurfaces.PuncturesSheets
  FundamentalGroup Path.Homotopic.Quotient MonodromyPlane RiemannHurwitzMove
open scoped Manifold ContDiff unitInterval
set_option linter.unusedSectionVars false

/-- The sphere. -/
abbrev Sph := OnePoint ℂ

section Chart
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Near a point every chart can be scaled to a chart onto the unit disc. -/
lemma scaled {e : OpenPartialHomeomorph Y ℂ} (he : e ∈ Charts Y) {q : Y} (hq : q ∈ e.source)
    {V : Set Y} (hV : V ∈ 𝓝 q) : ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r ≤ r₀ → ∃ c ∈ Charts Y,
      q ∈ c.source ∧ c q = 0 ∧ c.target = ball 0 1 ∧ c.source ⊆ V ∧
      ∀ u ∈ ball (0 : ℂ) 1, c.symm u = e.symm (e q + r * u) := by
  obtain ⟨r₀, hr₀, h⟩ := sub_chart (φ := fun z => z - e q) he hq (analyticAt_id.sub analyticAt_const)
    (by simp) hV
  refine ⟨r₀, hr₀, fun r hr hle => ?_⟩
  obtain ⟨v, hv, mv, sv, ev, tv⟩ := h r hr hle
  have v0 : v q = 0 := by rw [ev q mv, sub_self]
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero r0)
  have ms : ⇑m.symm = fun z => (r : ℂ) * z := by
    have : ⇑m.symm = fun z => ((r : ℂ)⁻¹)⁻¹ * z := rfl
    rw [this, inv_inv]
  refine ⟨v.trans m.toOpenPartialHomeomorph, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Charts, IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hv ⊢
    constructor
    · have : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω m := (contDiff_const.mul contDiff_id).contMDiff
      exact (this.comp_contMDiffOn hv.1).mono (by simp)
    · have : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω m.symm := by
        rw [ms]; exact (contDiff_const.mul contDiff_id).contMDiff
      exact hv.2.comp this.contMDiffOn (by intro z hz; simpa using hz)
  · simpa using mv
  · simp [v0, m]
  · ext z
    rw [sub_self] at tv
    simp [tv, m, abs_of_pos hr, mul_lt_iff_lt_one_right hr]
  · intro x hx
    exact (sv (by simpa using hx)).2
  · intro u hu
    have t : (r : ℂ) * u ∈ v.target := by
      rw [tv, sub_self]
      simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hu ⊢
      nlinarith
    have x := v.map_target t
    have k := ev _ x
    rw [v.right_inv t] at k
    change v.symm (m.symm u) = _
    rw [ms, k, add_sub_cancel, e.left_inv (sv x).1]

/-- A chart followed by a holomorphic homeomorphism. -/
lemma pulled {m : Y ≃ₜ Y} (h : Holo m) (h' : Holo m.symm) {e : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ Charts Y) : m.toOpenPartialHomeomorph.trans e ∈ Charts Y := by
  rw [Charts, IsManifold.mem_maximalAtlas_iff_contMDiffOn] at he ⊢
  constructor
  · exact he.1.comp h.contMDiffOn (by intro z hz; simpa using hz)
  · exact (h'.comp_contMDiffOn he.2).mono (by simp)

end Chart

/-- A homeomorphism of the sphere, holomorphic in both directions, that moves a point to `∞`. -/
lemma to_infty (s : Sph) : ∃ m : Sph ≃ₜ Sph, Holo m ∧ Holo m.symm ∧ m s = OnePoint.infty := by
  classical
  obtain ⟨p, q, h1, h2, h3⟩ : ∃ p q : Sph, p ≠ q ∧ q ≠ s ∧ p ≠ s := by
    have : Infinite Sph := Infinite.of_injective _ OnePoint.coe_injective
    obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset ({s} : Finset Sph)
    obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset ({s, p} : Finset Sph)
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hp hq
    exact ⟨p, q, Ne.symm hq.2, hq.1, hp⟩
  obtain ⟨a, b, c, d, hdet, -, -, h⟩ := Sphere.three_exists h1 h2 h3
  have iso := Sphere.mob_iso hdet
  have inv := Iso.inverse iso
  refine ⟨⟨Equiv.ofBijective _ iso.2, iso.1.continuous, inv.1.continuous⟩, iso.1, inv.1, h⟩

section Paths
variable {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]

/-- A conjugate of a loop is carried to a conjugate of the image. -/
lemma carry (F : C(P, B)) {u x : P} (δ : Path x x) (A : Path.Homotopic.Quotient u x) {y : B}
    (τ : Path y y) (h : ∀ t, τ t = F (δ t)) : ∃ α : Path.Homotopic.Quotient (F u) y,
      (α.trans (mk τ)).trans α.symm = ((A.trans (mk δ)).trans A.symm).map F := by
  obtain rfl : y = F x := by simpa using h 0
  obtain rfl : τ = δ.map F.continuous := by ext t; exact h t
  refine ⟨A.map F, ?_⟩
  obtain ⟨A⟩ := A
  exact congrArg Path.Homotopic.Quotient.mk (by simp)

/-- A homeomorphism gives an isomorphism of the fundamental groups. -/
lemma map_bijective (Θ : P ≃ₜ B) (u : P) :
    Function.Bijective (FundamentalGroup.map ⟨Θ, Θ.continuous⟩ u) := by
  constructor
  · rintro ⟨⟨p⟩⟩ ⟨⟨q⟩⟩ h
    have h1 : (p.map Θ.continuous).Homotopic (q.map Θ.continuous) := Path.Homotopic.Quotient.exact (congrArg toPath h)
    have h2 := (h1.map ⟨Θ.symm, Θ.symm.continuous⟩).pathCast (x₂ := u) (x₃ := u) (by simp) (by simp)
    refine congrArg fromPath (Path.Homotopic.Quotient.eq.mpr ?_)
    convert h2 using 1 <;> ext t <;> simp
  · rintro ⟨⟨q⟩⟩
    refine ⟨fromPath <| .mk ((q.map Θ.symm.continuous).cast (by simp) (by simp)), ?_⟩
    refine congrArg (fun q => fromPath (Path.Homotopic.Quotient.mk q)) ?_
    ext t
    simp
end Paths

variable {k : ℕ}

/-- The homeomorphism between the two spaces, and charts at the missing points. The number `ρ` is
the radius of the circles. -/
theorem place (s : Fin (k + 1) → Sph) (hs : Function.Injective s) : ∃ Θ : Pl k ≃ₜ ↥(range s)ᶜ,
    (∀ i : Fin k, ∃ c, ∃ hc : IsDisc (range s) (s i.castSucc) c, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∃ b : DS, ∀ (z : Pl k) (t : ℝ),
        z.1 = -(i : ℂ) + ρ * Complex.I * Complex.exp (2 * Real.pi * Complex.I * t) →
        pt hc ⟨_, rfl⟩ (turn b t) = Θ z) ∧
    ∃ c, ∃ hc : IsDisc (range s) (s (Fin.last k)) c, ∃ ρ : ℝ, 0 < ρ ∧ (k : ℝ) < ρ ∧
      ∃ b : DS, ∀ (z : Pl k) (t : ℝ),
        z.1 = ρ * Complex.I * Complex.exp (-(2 * Real.pi * Complex.I * t)) →
        pt hc ⟨_, rfl⟩ (turn b t) = Θ z := by
  obtain ⟨m, hm, hm', m1⟩ := to_infty (s (Fin.last k))
  have fin (i : Fin k) : ∃ a : ℂ, (a : Sph) = m (s i.castSucc) := by
    refine OnePoint.ne_infty_iff_exists.mp fun h => ?_
    exact (Fin.castSucc_lt_last i).ne (hs (m.injective (h.trans m1.symm)))
  choose a ha using fin
  have ia : Function.Injective a := fun i j h => by
    have := (ha i).symm.trans ((congrArg _ h).trans (ha j))
    exact Fin.castSucc_injective _ (hs (m.injective this))
  obtain ⟨ψ, near, far⟩ := move (a := fun i : Fin k => -(i : ℂ)) (b := a)
    (fun i j h => by simpa [Fin.ext_iff] using h) ia
  have ψa (i : Fin k) : ψ (-(i : ℂ)) = a i := by rw [(near i).self_of_nhds]; ring
  let G : Pl k → Sph := fun z => m.symm (ψ z.1 : ℂ)
  have eG : IsEmbedding G := m.symm.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp (ψ.isEmbedding.comp IsEmbedding.subtypeVal))
  have rG : range G = (range s)ᶜ := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩ ⟨j, hj⟩
      have hj : m (s j) = (ψ z.1 : ℂ) := by rw [hj]; simp [G]
      induction j using Fin.lastCases with
      | last => rw [m1] at hj; exact OnePoint.infty_ne_coe _ hj
      | cast i =>
        rw [← ha, ← ψa] at hj
        exact z.2 i (ψ.injective (OnePoint.coe_injective hj)).symm
    · intro hy
      have : m y ≠ OnePoint.infty := fun h => hy ⟨_, m.injective (m1.trans h.symm)⟩
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp this
      refine ⟨⟨ψ.symm w, fun i h => hy ⟨i.castSucc, m.injective ?_⟩⟩, ?_⟩
      · rw [← hw, ← ha, ← ψa, ← h, ψ.apply_symm_apply]
      · simp [G, hw]
  let Θ : Pl k ≃ₜ ↥(range s)ᶜ := eG.toHomeomorph.trans (Homeomorph.setCongr rG)
  have hΘ (z) : (Θ z).1 = G z := rfl
  have only (j : Fin (k + 1)) : (range s \ {s j})ᶜ ∈ 𝓝 (s j) :=
    ((finite_range s).sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  refine ⟨Θ, fun i => ?_, ?_⟩
  · obtain ⟨r₀, h0, h⟩ := scaled (pulled hm hm' finChart_mem) (q := s i.castSucc)
      (by simp [← ha]) (only i.castSucc)
    obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.mp (near i)
    let r := min r₀ (min ε 1)
    have r1 : 0 < r := by positivity
    obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := h r r1 (min_le_left _ _)
    let b : DS := ⟨Complex.I / 2, by simp, by simp; norm_num⟩
    refine ⟨c, ⟨h1, h2, h3, h4, fun y hy hys => by_contra fun ne => h5 hy ⟨hys, ne⟩⟩, r / 2, by positivity, ?_, b,
      fun z t hz => ?_⟩
    · have : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    apply Subtype.ext
    rw [hΘ]
    change c.symm (turn b t).1 = m.symm _
    rw [h6 _ (by simpa using (turn b t).2.2)]
    change m.symm (finChart.symm _) = _
    have q0 : (m.toOpenPartialHomeomorph.trans finChart) (s i.castSucc) = a i := by simp [← ha]
    rw [q0, finChart_symm]
    congr 2
    have : dist z.1 (-(i : ℂ)) < ε := by
      rw [hz, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_turn]
      have : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
      simp [abs_of_pos r1]
      linarith
    rw [hε this, hz]
    simp only [turn, b]
    push_cast; ring
  · obtain ⟨r₀, h0, h⟩ := scaled (pulled hm hm' infChart_mem) (q := s (Fin.last k))
      (by simp [m1]) (only (Fin.last k))
    obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact far (0 : ℂ)
    let r := min r₀ (min (1 / (|R| + 1)) (1 / (k + 1)))
    have r1 : 0 < r := by positivity
    obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := h r r1 (min_le_left _ _)
    let b : DS := ⟨-Complex.I / 2, by simp, by simp; norm_num⟩
    have big : |R| + 1 ≤ 1 / r := by
      rw [le_div_iff₀ r1, ← le_div_iff₀' (by positivity)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have big' : (k : ℝ) + 1 ≤ 1 / r := by
      rw [le_div_iff₀ r1, ← le_div_iff₀' (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have two : 2 / r = 1 / r + 1 / r := by ring
    have pos : 0 < 1 / r := by positivity
    refine ⟨c, ⟨h1, h2, h3, h4, fun y hy hys => by_contra fun ne => h5 hy ⟨hys, ne⟩⟩, 2 / r, by positivity, by linarith, b,
      fun z t hz => ?_⟩
    apply Subtype.ext
    rw [hΘ]
    change c.symm (turn b t).1 = m.symm _
    rw [h6 _ (by simpa using (turn b t).2.2)]
    change m.symm (infChart.symm _) = _
    have q0 : (m.toOpenPartialHomeomorph.trans infChart) (s (Fin.last k)) = 0 := by simp [m1]
    have rc : (r : ℂ) ≠ 0 := by exact_mod_cast r1.ne'
    have nz : (r : ℂ) * (turn b t).1 ≠ 0 := mul_ne_zero rc (turn b t).2.1
    rw [q0, zero_add, infChart_symm, flip_coe nz]
    congr 2
    have : ψ z.1 = z.1 := by
      refine hR ?_
      have n1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * t))‖ = 1 := by
        rw [Complex.exp_neg, norm_inv, norm_turn, inv_one]
      have : ‖z.1‖ = 2 / r := by
        rw [hz, norm_mul, n1]; simp [abs_of_pos r1]
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, this]
      have := le_abs_self R
      linarith
    rw [this, hz, Complex.exp_neg]
    have := Complex.exp_ne_zero (2 * Real.pi * Complex.I * t)
    simp only [turn, b]
    have I0 := Complex.I_ne_zero
    push_cast
    field_simp
    simp

end
end Arche.Lessons.RiemannSurfaces.MonodromyPlace
