import Arche.Lessons.Manifolds.CurveParity
import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import TauCeti.Geometry.Manifold.RegularValue.Covering
import TauCeti.Geometry.Manifold.Sard.Basic

/-! Step 2 of `geo.manifolds.degree-two.proof`: the solutions over a segment. -/

open Set Filter Topology TauCeti Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Arche.Lessons.Manifolds.SegmentParity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {F : M → G} {y₀ : G}

/-- The part of `M` outside the fibre over `y₀`. -/
def off (hF : Continuous F) (y₀ : G) : TopologicalSpace.Opens M :=
  ⟨{x | F x ≠ y₀}, isOpen_ne_fun hF continuous_const⟩

/-- The direction `(F x - y₀) / |F x - y₀|` in which `x` lies over `y₀`. -/
noncomputable def dir (hF : Continuous F) (y₀ : G) (x : off hF y₀) : sphere (0:G) 1 :=
  ⟨‖F x - y₀‖⁻¹ • (F x - y₀), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.2))]⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [FiniteDimensional ℝ G] in
theorem dir_smooth {m : ℕ} [Fact (Module.finrank ℝ G = m + 1)] (hF : ContMDiff I 𝓘(ℝ, G) ∞ F) :
    ContMDiff I (𝓡 m) ∞ (dir hF.continuous y₀) := by
  have a : ContMDiff I 𝓘(ℝ, G) ∞ fun x : off hF.continuous y₀ => F x - y₀ :=
    (hF.comp contMDiff_subtypeVal).sub contMDiff_const
  refine ContMDiff.codRestrict_sphere (f := fun x : off hF.continuous y₀ =>
    ‖F x - y₀‖⁻¹ • (F x - y₀)) ?_ _
  intro x
  have n : F x - y₀ ≠ 0 := sub_ne_zero.mpr x.2
  exact (((contDiffAt_norm ℝ n).inv (norm_ne_zero_iff.mpr n)).smul contDiffAt_id
    |>.contMDiffAt).comp x (a x)

omit [T2Space M] [FiniteDimensional ℝ G] in
/-- Sard's theorem gives, in each open set of directions that is not empty, a direction `e` that is
a regular value of `u` and of `-u`. -/
theorem direction {m : ℕ} [Fact (Module.finrank ℝ G = m + 1)] (hF : ContMDiff I 𝓘(ℝ, G) ∞ F)
    {O : Set (sphere (0:G) 1)} (hO : IsOpen O) (ne : O.Nonempty) :
    ∃ e ∈ O, IsRegularValue I (𝓡 m) (dir hF.continuous y₀) e ∧
      IsRegularValue I (𝓡 m) (fun x => -dir hF.continuous y₀ x) e := by
  have s1 := dir_smooth (y₀ := y₀) (m := m) hF
  have s2 : ContMDiff I (𝓡 m) ∞ fun x => -dir hF.continuous y₀ x := contMDiff_neg_sphere.comp s1
  have k : ((Module.finrank ℝ E - Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 : ℕ) : ℕ∞ω)
      ≤ ∞ := by simp
  have d := ((s1.isNullSet_image_criticalPoints k).union
    (s2.isNullSet_image_criticalPoints k)).dense_compl
  obtain ⟨e, he, hc⟩ := d.inter_open_nonempty O hO ne
  rw [mem_compl_iff, mem_union, not_or] at hc
  exact ⟨e, he, isRegularValue_iff_notMem_image.mpr hc.1, isRegularValue_iff_notMem_image.mpr hc.2⟩

/-- The component of `F - y₀` orthogonal to `e`. The set `L` of the solutions over the line is its
fibre over `0`. -/
noncomputable def side (F : M → G) (y₀ : G) (e : G) (x : M) : (ℝ ∙ e)ᗮ :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (F x - y₀)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [FiniteDimensional ℝ G] in
theorem side_smooth (hF : ContMDiff I 𝓘(ℝ, G) ∞ F) (e : G) :
    ContMDiff I 𝓘(ℝ, (ℝ ∙ e)ᗮ) ∞ (side F y₀ e) :=
  (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.contDiff.contMDiff.comp (hF.sub contMDiff_const)

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ G] in
theorem side_eq_zero {e : G} (he : ‖e‖ = 1) {x : M} (h : side F y₀ e x = 0) :
    F x = y₀ + ⟪e, F x - y₀⟫ • e := by
  have := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at this
  obtain ⟨t, ht⟩ := this
  rw [← ht, inner_smul_right, real_inner_self_eq_norm_sq, he]
  rw [← sub_eq_iff_eq_add', ← ht]
  norm_num

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ G] in
theorem side_on_line {e : G} {t : ℝ} {x : M} (h : F x = y₀ + t • e) : side F y₀ e x = 0 := by
  rw [side, Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal, h,
    add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [FiniteDimensional ℝ G] in
theorem side_deriv (hF : ContMDiff I 𝓘(ℝ, G) ∞ F) (e : G) (x : M) (v : TangentSpace I x) :
    mvfderiv I (side F y₀ e) x v = (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (mvfderiv I F x v) := by
  have h : side F y₀ e = (fun y => (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (y - y₀)) ∘ F := rfl
  have d : HasFDerivAt (fun y => (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (y - y₀))
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (F x) :=
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.hasFDerivAt.comp (F x) ((hasFDerivAt_id (F x)).sub_const y₀)
  rw [h, mvfderiv_comp_apply x d.differentiableAt.mdifferentiableAt
    (hF.contMDiffAt.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv, d.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [FiniteDimensional ℝ G] in
/-- The set `L` is a submanifold of dimension one: `0` is a regular value of `side`. Over `y₀` the
map `F` is a local diffeomorphism, and elsewhere `L` is the fibre of `u` over `e` or `-e`. -/
theorem side_regular {m : ℕ} [Fact (Module.finrank ℝ G = m + 1)] (hF : ContMDiff I 𝓘(ℝ, G) ∞ F)
    (r₀ : IsRegularValue I 𝓘(ℝ, G) F y₀) {e : sphere (0:G) 1}
    (r₁ : IsRegularValue I (𝓡 m) (dir hF.continuous y₀) e)
    (r₂ : IsRegularValue I (𝓡 m) (fun x => -dir hF.continuous y₀ x) e) :
    IsRegularValue I 𝓘(ℝ, (ℝ ∙ (e:G))ᗮ) (side F y₀ e) 0 := by
  intro x hx
  have ne : ‖(e:G)‖ = 1 := norm_eq_of_mem_sphere e
  by_cases h : F x = y₀
  · rw [isRegularPoint_iff_surjective_mvfderiv]
    intro k
    obtain ⟨v, hv⟩ := isRegularPoint_iff_surjective_mvfderiv.mp (r₀ x h) k
    refine ⟨v, ?_⟩
    rw [side_deriv hF, hv, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · let x' : off hF.continuous y₀ := ⟨x, h⟩
    set t := ⟪(e:G), F x - y₀⟫ with ht
    have eq : F x - y₀ = t • (e:G) := sub_eq_iff_eq_add'.mpr (side_eq_zero ne hx)
    have t0 : t ≠ 0 := fun z => h (sub_eq_zero.mp (by rw [eq, z, zero_smul]))
    -- near `x` the direction is `u` or `-u`, with the value `e`
    have : ∃ (s : ℝ) (w : off hF.continuous y₀ → sphere (0:G) 1), s ≠ 0 ∧
        ContMDiff I (𝓡 m) ∞ w ∧ w x' = e ∧ IsRegularPoint I (𝓡 m) w x' ∧
        ∀ z : off hF.continuous y₀, F z - y₀ = (s * ‖F z - y₀‖) • (w z : G) := by
      have form (z : off hF.continuous y₀) :
          F z - y₀ = ‖F z - y₀‖ • (dir hF.continuous y₀ z : G) := by
        rw [dir, smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.2))]
      have val : (dir hF.continuous y₀ x' : G) = (|t|⁻¹ * t) • (e:G) := by
        change ‖F x - y₀‖⁻¹ • (F x - y₀) = _
        rw [eq, norm_smul, ne, mul_one, Real.norm_eq_abs, smul_smul]
      rcases lt_or_gt_of_ne t0 with l | l
      · have ev : -dir hF.continuous y₀ x' = e := Subtype.ext (by
          rw [coe_neg_sphere, val, abs_of_neg l, ← neg_smul, inv_neg, neg_mul, neg_neg,
            inv_mul_cancel₀ t0, one_smul])
        exact ⟨-1, fun z => -dir hF.continuous y₀ z, by norm_num, contMDiff_neg_sphere.comp (dir_smooth hF), ev, r₂ x' ev,
          fun z => by rw [coe_neg_sphere, smul_neg, neg_one_mul, neg_smul, neg_neg]; exact form z⟩
      · have ev : dir hF.continuous y₀ x' = e := Subtype.ext (by
          rw [val, abs_of_pos l, inv_mul_cancel₀ t0, one_smul])
        exact ⟨1, _, one_ne_zero, dir_smooth hF, ev, r₁ x' ev,
          fun z => by rw [one_mul]; exact form z⟩
    obtain ⟨s, w, s0, sw, wx, rw_, form⟩ := this
    have dF : MDifferentiableAt I 𝓘(ℝ, G) F x := hF.contMDiffAt.mdifferentiableAt (by simp)
    refine IsRegularPoint.of_comp (g := (Subtype.val : off hF.continuous y₀ → M)) (p := x')
      (K := I) ?_ ((side_smooth hF _).contMDiffAt.mdifferentiableAt (by simp))
      (contMDiff_subtypeVal.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    rw [isRegularPoint_iff_surjective_mvfderiv]
    intro k
    -- the derivative of `w`, seen in `G`, is onto the orthogonal space of `e`
    let c : off hF.continuous y₀ → G := fun z => (w z : G)
    have sc : ContMDiff I 𝓘(ℝ, G) ∞ c := contMDiff_coe_sphere.comp sw
    have hk : ∃ v, mvfderiv I c x' v = k := by
      have : (k:G) ∈ (mvfderiv (𝓡 m) ((↑) : sphere (0:G) 1 → G) (w x')).range := by
        rw [range_mvfderiv_subtypeVal, wx]; exact k.2
      obtain ⟨b, hb⟩ := this
      obtain ⟨v, hv⟩ := rw_ b
      refine ⟨v, ?_⟩
      rw [show c = ((↑) : sphere (0:G) 1 → G) ∘ w from rfl, mvfderiv_comp_apply x'
        ((contMDiff_coe_sphere (n := m) (m := ∞)).contMDiffAt.mdifferentiableAt (by simp))
        (sw.contMDiffAt.mdifferentiableAt (by simp)), hv]
      exact hb
    obtain ⟨v, hv⟩ := hk
    let P := (ℝ ∙ (e:G))ᗮ.orthogonalProjectionOnto
    let ρ : off hF.continuous y₀ → ℝ := fun z => s * ‖F z - y₀‖
    have n : F x - y₀ ≠ 0 := sub_ne_zero.mpr h
    have dρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x' := by
      have a : ContMDiffAt I 𝓘(ℝ, G) ∞ (fun z : off hF.continuous y₀ => F z - y₀) x' :=
        ((hF.comp contMDiff_subtypeVal).sub contMDiff_const) x'
      exact (((contDiffAt_const.mul (contDiffAt_norm ℝ n)).contMDiffAt).comp x' a
        |>.mdifferentiableAt (by simp))
    have ρ0 : ρ x' ≠ 0 := mul_ne_zero s0 (norm_ne_zero_iff.mpr n)
    have eqn : side F y₀ e ∘ Subtype.val = ρ • (P ∘ c) := funext fun z => by
      change P (F z - y₀) = ρ z • P (c z)
      rw [form z, map_smul]
    have dc : MDifferentiableAt I 𝓘(ℝ, G) c x' := sc.contMDiffAt.mdifferentiableAt (by simp)
    have dP : MDifferentiableAt I 𝓘(ℝ, (ℝ ∙ (e:G))ᗮ) (P ∘ c) x' :=
      P.differentiable.differentiableAt.mdifferentiableAt.comp x' dc
    have z : (P ∘ c) x' = 0 := by
      change P (w x' : G) = 0
      rw [wx, Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self _
    refine ⟨(ρ x')⁻¹ • v, ?_⟩
    rw [eqn, mvfderiv_smul dρ dP, z, map_smul]
    have : mvfderiv I (P ∘ c) x' v = k := by
      rw [mvfderiv_comp_apply x' P.differentiable.differentiableAt.mdifferentiableAt dc,
        mvfderiv_eq_fderiv, P.fderiv]
      exact (congrArg P hv).trans (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self k)
    refine Eq.trans (b := (ρ x')⁻¹ • (ρ x' • mvfderiv I (P ∘ c) x' v +
      mvfderiv I ρ x' v • (0 : (ℝ ∙ (e:G))ᗮ))) rfl ?_
    rw [this, smul_zero, add_zero, inv_smul_smul₀ ρ0]

/-- Two values in one ball. The map `F` has its values in the ball `ball z ρ` and is proper as a
map to it. The number of solutions near `y₁` is constant. -/
theorem ball_parity {n : ℕ} (hG : Module.finrank ℝ G = n) (hE : Module.finrank ℝ E = n)
    (hF : ContMDiff I 𝓘(ℝ, G) ∞ F) {z : G} {ρ : ℝ}
    (proper : ∀ K ⊆ ball z ρ, IsCompact K → IsCompact (F ⁻¹' K)) {y₁ : G}
    (h₀ : y₀ ∈ ball z ρ) (h₁ : y₁ ∈ ball z ρ) (r₀ : IsRegularValue I 𝓘(ℝ, G) F y₀)
    (near : ∀ᶠ y in 𝓝 y₁, IsRegularValue I 𝓘(ℝ, G) F y ∧
      (F ⁻¹' {y}).ncard = (F ⁻¹' {y₁}).ncard) :
    Even (F ⁻¹' {y₀}).ncard ↔ Even (F ⁻¹' {y₁}).ncard := by
  rcases eq_or_ne y₀ y₁ with rfl | ne
  · rfl
  have d0 : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr ne.symm
  have : Nontrivial G := ⟨y₀, y₁, ne⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (hG ▸ Module.finrank_pos.ne')
  have fact : Fact (Module.finrank ℝ G = m + 1) := ⟨hG⟩
  -- the direction `e` close to the direction of `y₁ - y₀`
  set t₁ := ‖y₁ - y₀‖
  have t0 : t₁ ≠ 0 := norm_ne_zero_iff.mpr d0
  let e₁ : sphere (0:G) 1 := ⟨t₁⁻¹ • (y₁ - y₀), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ t0]⟩
  have cont : Continuous fun e : sphere (0:G) 1 => y₀ + t₁ • (e:G) := by fun_prop
  have val : y₀ + t₁ • (e₁:G) = y₁ := by
    change y₀ + t₁ • t₁⁻¹ • (y₁ - y₀) = y₁
    rw [smul_inv_smul₀ t0, add_sub_cancel]
  obtain ⟨O, hO, oO, yO⟩ := _root_.eventually_nhds_iff.mp (near.and (isOpen_ball.mem_nhds h₁))
  obtain ⟨e, he, r₁, r₂⟩ := direction (y₀ := y₀) (m := m) hF (oO.preimage cont) ⟨e₁, by
    rw [mem_preimage, val]; exact yO⟩
  obtain ⟨⟨r₃, count⟩, h₂⟩ := hO _ he
  have ne1 : ‖(e:G)‖ = 1 := norm_eq_of_mem_sphere e
  have ee : ⟪(e:G), (e:G)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ne1, one_pow]
  -- the curve `L`
  let q := side F y₀ (e:G)
  have sq : ContMDiff I 𝓘(ℝ, (ℝ ∙ (e:G))ᗮ) ∞ q := side_smooth hF _
  have reg : IsRegularValue I 𝓘(ℝ, (ℝ ∙ (e:G))ᗮ) q 0 := side_regular hF r₀ r₁ r₂
  have dim : Module.finrank ℝ E - Module.finrank ℝ (ℝ ∙ (e:G))ᗮ = 1 := by
    rw [hE, Submodule.finrank_orthogonal_span_singleton (n := m) (ne_zero_of_mem_unit_sphere e)]
    omega
  let L := {x : M // q x = 0}
  have : SecondCountableTopology L := 
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : ChartedSpace (Fin 1 → ℝ) L :=
    regularLevelChartedSpace (fun x _ => (sq x).of_le (by simp)) reg dim
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ L :=
    isManifold_regularLevel (by simp) (fun x _ => sq x) reg dim
  have sval : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) I ∞ (Subtype.val : L → M) :=
    (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ => sq x) reg dim).contMDiff
  let τ : L → ℝ := fun x => ⟪(e:G), F x - y₀⟫
  have sτ : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ) ∞ τ :=
    (ContDiff.contMDiff (f := fun y : G => ⟪(e:G), y - y₀⟫)
      ((innerSL ℝ (e:G)).contDiff.comp (contDiff_id.sub contDiff_const))).comp (hF.comp sval)
  have on (x : L) : F x = y₀ + τ x • (e:G) := side_eq_zero ne1 x.2
  have at_ {x : M} {t : ℝ} (h : F x = y₀ + t • (e:G)) : ⟪(e:G), F x - y₀⟫ = t := by
    rw [h, add_sub_cancel_left, inner_smul_right, ee, mul_one]
  have fib (t : ℝ) : (Subtype.val '' (τ ⁻¹' {t}) : Set M) = F ⁻¹' {y₀ + t • (e:G)} := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (on x).trans (by rw [show τ x = t from hx])
    · intro hx
      exact ⟨⟨x, side_on_line hx⟩, at_ hx, rfl⟩
  have rτ {t : ℝ} (h : IsRegularValue I 𝓘(ℝ, G) F (y₀ + t • (e:G))) :
      IsRegularValue 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ) τ t := by
    intro x hx
    have hx' : F x = y₀ + t • (e:G) := (on x).trans (by rw [hx])
    obtain ⟨v, hv⟩ := isRegularPoint_iff_surjective_mvfderiv.mp (h x hx') (e:G)
    have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    have kv : v ∈ (mfderiv I 𝓘(ℝ, (ℝ ∙ (e:G))ᗮ) q x).ker := by
      rw [← ker_mvfderiv]
      change mvfderiv I q x v = 0
      rw [side_deriv hF, hv, Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self _
    rw [← range_mfderiv_coe_regularLevel (fun x _ => (sq x).of_le (by simp)) reg dim x] at kv
    obtain ⟨w, hw⟩ := kv
    rw [isRegularPoint_iff_mvfderiv_ne_zero]
    intro z
    have dl : HasFDerivAt (fun y : G => ⟪(e:G), y - y₀⟫) (innerSL ℝ (e:G)) (F x) :=
      (innerSL ℝ (e:G)).hasFDerivAt.comp (F x) ((hasFDerivAt_id (F x)).sub_const y₀)
    have c : mvfderiv 𝓘(ℝ, Fin 1 → ℝ) τ x w = 1 := by
      have h1 : τ = ((fun y : G => ⟪(e:G), y - y₀⟫) ∘ F) ∘ Subtype.val := rfl
      have dF : MDifferentiableAt I 𝓘(ℝ, G) F x := hF.contMDiffAt.mdifferentiableAt (by simp)
      rw [h1, mvfderiv_comp_apply x (dl.differentiableAt.mdifferentiableAt.comp _ dF)
        (sval.contMDiffAt.mdifferentiableAt (by simp))]
      have hw' : mfderiv 𝓘(ℝ, Fin 1 → ℝ) I (Subtype.val : L → M) x w = v := hw
      rw [hw', mvfderiv_comp_apply _ dl.differentiableAt.mdifferentiableAt dF, mvfderiv_eq_fderiv,
        dl.fderiv]
      exact (congrArg (innerSL ℝ (e:G)) hv).trans ee
    rw [z] at c
    exact zero_ne_one c
  -- the interval of the parameters
  let T : Set ℝ := (AffineMap.lineMap y₀ (y₀ + (e:G)) : ℝ →ᵃ[ℝ] G) ⁻¹' ball z ρ
  have hT (t : ℝ) : t ∈ T ↔ y₀ + t • (e:G) ∈ ball z ρ := by
    simp [T, AffineMap.lineMap_apply, add_comm]
  have oT : T.OrdConnected := ((convex_ball z ρ).affine_preimage _).ordConnected
  have pτ : ∀ K ⊆ T, IsCompact K → IsCompact (τ ⁻¹' K) := by
    intro K hK cK
    have c : IsCompact (F ⁻¹' ((fun t : ℝ => y₀ + t • (e:G)) '' K)) :=
      proper _ (image_subset_iff.mpr fun t ht => (hT t).mp (hK ht)) (cK.image (by fun_prop))
    have cl : Topology.IsClosedEmbedding (Subtype.val : L → M) :=
      (isClosed_eq sq.continuous continuous_const).isClosedEmbedding_subtypeVal
    convert cl.isCompact_preimage c using 1
    ext x
    constructor
    · exact fun hx => ⟨τ x, hx, (on x).symm⟩
    · rintro ⟨t, ht, h⟩
      rw [mem_preimage, show τ x = t from at_ h.symm]
      exact ht
  have key := (CurveParity.parity (L := L) (by simp) oT sτ pτ (c := 0) (d := t₁)
    ((hT 0).mpr (by simpa using h₀)) ((hT t₁).mpr h₂) (rτ (by simpa using r₀)) (rτ r₃)).2.2
  rw [← ncard_image_of_injective _ Subtype.val_injective,
    ← ncard_image_of_injective _ Subtype.val_injective, fib, fib, zero_smul, add_zero, count] at key
  exact key

end Arche.Lessons.Manifolds.SegmentParity
