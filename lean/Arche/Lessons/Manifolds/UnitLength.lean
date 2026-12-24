import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Lengths of tangent vectors on a manifold of dimension one, with or without boundary, and the
charts in which the length is the absolute value. -/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Arche.Lessons.Manifolds.UnitLength

/-! ### The primitive of a positive function on an interval -/

theorem uniqueDiff {B : Set ℝ} (oc : B.OrdConnected) (nt : B.Nontrivial) : UniqueDiffOn ℝ B := by
  obtain ⟨x, hx, y, hy, h⟩ := nt.exists_lt
  refine uniqueDiffOn_convex oc.convex ⟨(x + y) / 2, ?_⟩
  exact interior_mono (oc.out hx hy) (by
    rw [interior_Icc]; constructor <;> linarith)

/-- The primitive `S` of a positive smooth function on an interval, which may contain its ends,
and its inverse `T`. -/
theorem primitive {B : Set ℝ} (oc : B.OrdConnected) (nt : B.Nontrivial) {lam : ℝ → ℝ}
    (hl : ContDiffOn ℝ ∞ lam B) (pos : ∀ t ∈ B, 0 < lam t) {a : ℝ} (ha : a ∈ B) :
    ∃ S T : ℝ → ℝ, S a = 0 ∧ ContDiffOn ℝ ∞ S B ∧ StrictMonoOn S B ∧ (S '' B).OrdConnected ∧
      (S '' B).Nontrivial ∧ LeftInvOn T S B ∧ ContDiffOn ℝ ∞ T (S '' B) ∧
      ∀ s ∈ S '' B, HasDerivWithinAt T (lam (T s))⁻¹ (S '' B) s := by
  have ud := uniqueDiff oc nt
  have ii {x y : ℝ} (hx : x ∈ B) (hy : y ∈ B) :
      IntervalIntegrable lam MeasureTheory.volume x y :=
    (hl.continuousOn.mono (oc.uIcc_subset hx hy)).intervalIntegrable
  let S : ℝ → ℝ := fun u => ∫ x in a..u, lam x
  have dS : ∀ t ∈ B, HasDerivWithinAt S (lam t) B t := by
    intro t ht
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε he
    have c := Metric.continuousWithinAt_iff.mp (hl.continuousOn t ht) ε he
    obtain ⟨δ, hd, hc⟩ := c
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hd)]
      with u hu hb
    have e : S u - S t - (u - t) • lam t = ∫ x in t..u, (lam x - lam t) := by
      rw [intervalIntegral.integral_sub (ii ht hu) intervalIntegrable_const,
        intervalIntegral.integral_const]
      have := intervalIntegral.integral_add_adjacent_intervals (ii ha ht) (ii ht hu)
      change (∫ x in a..u, lam x) - (∫ x in a..t, lam x) - _ = _
      rw [← this, add_sub_cancel_left]
    rw [e, Real.norm_eq_abs (u - t)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx' := uIoc_subset_uIcc hx
    have := hc (oc.uIcc_subset ht hu hx') (by
      rw [Real.dist_eq]
      rw [Metric.mem_ball, Real.dist_eq] at hb
      exact (abs_sub_left_of_mem_uIcc hx').trans_lt hb)
    exact (by simpa [Real.dist_eq] using this.le)
  have cS : ContinuousOn S B := fun t ht => (dS t ht).continuousWithinAt
  have sS : ContDiffOn ℝ ∞ S B := by
    rw [contDiffOn_infty_iff_derivWithin ud]
    exact ⟨fun t ht => (dS t ht).differentiableWithinAt,
      hl.congr fun t ht => (dS t ht).derivWithin (ud t ht)⟩
  have mS : StrictMonoOn S B := by
    intro x hx y hy h
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (ii hx hy)
      (fun u hu => pos u (oc.out hx hy (Ioo_subset_Icc_self hu))) h
    have e := intervalIntegral.integral_add_adjacent_intervals (ii ha hx) (ii hx hy)
    change (∫ x in a..x, lam x) < ∫ x in a..y, lam x
    linarith
  have ocK : (S '' B).OrdConnected := (oc.isPreconnected.image S cS).ordConnected
  have ntK : (S '' B).Nontrivial := nt.image_of_injOn mS.injOn
  have udK := uniqueDiff ocK ntK
  let T := Function.invFunOn S B
  have li : LeftInvOn T S B := mS.injOn.leftInvOn_invFunOn
  have cT : ContinuousOn T (S '' B) := by
    have := oc
    have := ocK
    let e := mS.orderIso S B
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp e.symm.continuous).congr fun s => ?_
    obtain ⟨u, rfl⟩ := e.surjective s
    simp only [Function.comp, OrderIso.symm_apply_apply]
    exact (li u.2).symm
  have mT : MapsTo T (S '' B) B := by rintro _ ⟨u, hu, rfl⟩; rwa [li hu]
  have ri : ∀ s ∈ S '' B, S (T s) = s := by rintro _ ⟨u, hu, rfl⟩; rw [li hu]
  have dT : ∀ s ∈ S '' B, HasDerivWithinAt T (lam (T s))⁻¹ (S '' B) s := by
    intro s hs
    have p := pos _ (mT hs)
    have h := HasFDerivWithinAt.of_local_left_inverse (g := T) (a := s) (s := S '' B)
      (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ p.ne'))
      (tendsto_nhdsWithin_iff.mpr ⟨cT s hs, eventually_mem_nhdsWithin.mono fun x hx => mT hx⟩)
      (by
        convert! (dS _ (mT hs)).hasFDerivWithinAt using 1) hs
      (eventually_mem_nhdsWithin.mono fun x hx => ri x hx)
    simpa using h.hasDerivWithinAt
  have sT : ∀ n : ℕ, ContDiffOn ℝ n T (S '' B) := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr cT
    | succ n ih =>
      push_cast
      rw [contDiffOn_succ_iff_derivWithin udK]
      refine ⟨fun s hs => (dT s hs).differentiableWithinAt, by simp, ?_⟩
      exact (((hl.of_le (by exact_mod_cast le_top)).comp ih mT).inv
        fun s hs => (pos _ (mT hs)).ne').congr
        fun s hs => (dT s hs).derivWithin (udK s hs)
  exact ⟨S, T, intervalIntegral.integral_same, sS, mS, ocK, ntK, li,
    contDiffOn_infty.mpr sT, dT⟩

/-! ### Lengths of tangent vectors -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The vector `1` at the time `t`. -/
noncomputable def one (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t := (NormedSpace.fromTangentSpace t).symm 1

theorem eq_smul_one {t : ℝ} (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    v = (NormedSpace.fromTangentSpace t v) • one t := by
  apply (NormedSpace.fromTangentSpace t).injective
  simp [one]

/-- The derivative at the time `t` of a curve that is given on `B`. -/
noncomputable def velIn (I : ModelWithCorners ℝ E H) (c : ℝ → M) (B : Set ℝ) (t : ℝ) :
    TangentSpace I (c t) := mfderivWithin 𝓘(ℝ, ℝ) I c B t (one t)

variable (I M) in
/-- The data of a length: an identification of the model space with `ℝ` and a smooth partition of
unity subordinate to the domains of the charts. -/
structure Len where
  ℓ : E ≃L[ℝ] ℝ
  ρ : SmoothPartitionOfUnity M I M univ
  sub : ρ.IsSubordinate fun c => (chartAt H c).source

namespace Len

theorem exist [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 1) : Nonempty (Len M I) := by
  obtain ⟨ρ, h⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  exact ⟨⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hE]), ρ, h⟩⟩

variable (L : Len M I)

/-- The chart around `c`, with values in `ℝ`. -/
noncomputable def coord (c : M) : M → ℝ := L.ℓ ∘ extChartAt I c

/-- The square of the length, `∑ ρ_c(x) (Dφ_c(x) v)²`. -/
noncomputable def sq (x : M) (v : TangentSpace I x) : ℝ :=
  ∑ᶠ c, L.ρ c x * (mvfderiv I (L.coord c) x v) ^ 2

noncomputable def len (x : M) (v : TangentSpace I x) : ℝ := √(L.sq x v)

theorem coord_smooth [IsManifold I ∞ M] {c x : M} (hx : x ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (L.coord c) x :=
  L.ℓ.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)

theorem coord_deriv [IsManifold I ∞ M] {c x : M} (hx : x ∈ (chartAt H c).source)
    (v : TangentSpace I x) : mvfderiv I (L.coord c) x v =
      L.ℓ (NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, E) (extChartAt I c) x v)) := by
  rw [coord, mvfderiv_comp_apply x L.ℓ.differentiable.differentiableAt.mdifferentiableAt
    ((contMDiffAt_extChartAt' (n := ∞) hx).mdifferentiableAt (by simp)), mvfderiv_eq_fderiv]
  exact congrArg (fun A : E →L[ℝ] ℝ => A _) L.ℓ.fderiv

theorem len_smul (x : M) (a : ℝ) (v : TangentSpace I x) :
    L.len x (a • v) = |a| * L.len x v := by
  have : L.sq x (a • v) = a ^ 2 * L.sq x v := by
    rw [sq, sq, mul_finsum]
    exact finsum_congr fun c => by rw [map_smul, smul_eq_mul]; ring
  rw [len, this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, len]

theorem sq_pos [IsManifold I ∞ M] (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < L.sq x v := by
  have n (c : M) : 0 ≤ L.ρ c x * (mvfderiv I (L.coord c) x v) ^ 2 :=
    mul_nonneg (L.ρ.nonneg c x) (sq_nonneg _)
  refine finsum_pos n ?_ ((L.ρ.locallyFinite.point_finite x).subset fun c hc => by
        simp only [Function.mem_support] at hc ⊢
        exact left_ne_zero_of_mul hc)
  obtain ⟨c, hc⟩ := L.ρ.exists_pos_of_mem (mem_univ x)
  have hx : x ∈ (chartAt H c).source := L.sub c (subset_tsupport _ hc.ne')
  refine ⟨c, mul_pos hc (sq_pos_of_ne_zero fun h => hv ?_)⟩
  have hx' : x ∈ (extChartAt I c).source := by rwa [extChartAt_source]
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have inv := isInvertible_mfderiv_extChartAt (I := I) hx'
  rw [L.coord_deriv hx] at h
  exact inv.injective ((L.ℓ.injective (h.trans (map_zero _).symm)).trans (map_zero _).symm)

theorem len_pos [IsManifold I ∞ M] (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    0 < L.len x v := Real.sqrt_pos.mpr (L.sq_pos x hv)

theorem coord_along [IsManifold I ∞ M] {B : Set ℝ} (ud : UniqueDiffOn ℝ B) {c : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c B) {s : ℝ} (hs : s ∈ B) {k : M}
    (hx : c s ∈ (chartAt H k).source) :
    mvfderiv I (L.coord k) (c s) (velIn I c B s) = derivWithin (L.coord k ∘ c) B s := by
  have := mvfderiv_comp_mfderivWithin s ((L.coord_smooth hx).mdifferentiableAt (by simp))
    ((hc s hs).mdifferentiableWithinAt (by simp)) (ud s hs).uniqueMDiffWithinAt
  have := DFunLike.congr_fun this (one s)
  rw [mvfderivWithin_eq_fderivWithin] at this
  exact this.symm.trans (by simp only [one, ContinuousLinearMap.comp_apply]; rfl)

/-- The length of the derivative of a curve is smooth where the derivative is not zero. -/
theorem speed_smooth [IsManifold I ∞ M] {B : Set ℝ} (ud : UniqueDiffOn ℝ B) {c : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c B) (hv : ∀ t ∈ B, velIn I c B t ≠ 0) :
    ContDiffOn ℝ ∞ (fun t => L.len (c t) (velIn I c B t)) B := by
  refine ContDiffOn.sqrt ?_ fun t ht => (L.sq_pos _ (hv t ht)).ne'
  intro t ht
  obtain ⟨W, hW, fin⟩ := L.ρ.locallyFinite (c t)
  have near := (hc.continuousOn t ht).preimage_mem_nhdsWithin hW
  have eq : ∀ s ∈ B ∩ c ⁻¹' W, L.sq (c s) (velIn I c B s) =
      ∑ k ∈ fin.toFinset, L.ρ k (c s) * (derivWithin (L.coord k ∘ c) B s) ^ 2 := by
    rintro s ⟨hs, hsW⟩
    rw [sq, finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : L.ρ k (c s) = 0
      · simp [hk]
      have hx : c s ∈ (chartAt H k).source := L.sub k (subset_tsupport _ hk)
      rw [L.coord_along ud hc hs hx]
    · intro k hk
      simp only [Function.mem_support] at hk
      simpa using ⟨c s, left_ne_zero_of_mul hk, hsW⟩
  refine ContDiffWithinAt.congr_of_eventuallyEq (f := fun s => ∑ k ∈ fin.toFinset,
    L.ρ k (c s) * (derivWithin (L.coord k ∘ c) B s) ^ 2) ?_
    (Filter.mem_of_superset (inter_mem self_mem_nhdsWithin near) eq)
    (eq t ⟨ht, mem_preimage.mpr (mem_of_mem_nhds hW)⟩)
  refine ContDiffWithinAt.sum fun k _ => ?_
  by_cases hk : c t ∈ tsupport (L.ρ k)
  · have hx := L.sub k hk
    have near := (hc.continuousOn t ht).preimage_mem_nhdsWithin
      ((chartAt H k).open_source.mem_nhds hx)
    have a : ContDiffWithinAt ℝ ∞ (fun s => L.ρ k (c s)) B t :=
      ((L.ρ k).contMDiff.contMDiffAt.comp_contMDiffWithinAt t (hc t ht)).contDiffWithinAt
    have b : ContDiffWithinAt ℝ ∞ (L.coord k ∘ c) B t :=
      ((L.coord_smooth hx).comp_contMDiffWithinAt t (hc t ht)).contDiffWithinAt
    exact a.mul ((b.derivWithin ud (m := ∞) (by simp) ht).pow 2)
  · have z : ∀ᶠ s in 𝓝[B] t, L.ρ k (c s) = 0 := by
      have := (hc.continuousOn t ht).preimage_mem_nhdsWithin
        ((isClosed_tsupport (L.ρ k)).isOpen_compl.mem_nhds hk)
      filter_upwards [this] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    refine (contDiffWithinAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [z] with s hs
      simp [hs]
    · simp [z.self_of_nhdsWithin ht]

end Len

/-! ### Unit charts -/

theorem velIn_ne_zero {B : Set ℝ} {s : ℝ} (ud : UniqueDiffWithinAt ℝ B s) {c : ℝ → M} {f : M → ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c B s) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c s))
    (hs : s ∈ B) (h : EqOn (f ∘ c) id B) : velIn I c B s ≠ 0 := by
  intro z
  have := DFunLike.congr_fun (mvfderiv_comp_mfderivWithin s hf hc ud.uniqueMDiffWithinAt) (one s)
  rw [mvfderivWithin_eq_fderivWithin, fderivWithin_congr h (h hs), fderivWithin_id ud] at this
  change _ = mvfderiv I f (c s) (velIn I c B s) at this
  rw [z, map_zero] at this
  simp [one] at this

/-- With the length of the path as the new parameter a curve has speed one. -/
theorem arcParameter [IsManifold I ∞ M] (L : Len M I) {B : Set ℝ} (oc : B.OrdConnected)
    (nt : B.Nontrivial) {c : ℝ → M} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c B)
    (hv : ∀ t ∈ B, velIn I c B t ≠ 0) {a : ℝ} (ha : a ∈ B) :
    ∃ S T : ℝ → ℝ, S a = 0 ∧ ContDiffOn ℝ ∞ S B ∧ StrictMonoOn S B ∧ (S '' B).OrdConnected ∧
      (S '' B).Nontrivial ∧ LeftInvOn T S B ∧ ContDiffOn ℝ ∞ T (S '' B) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c ∘ T) (S '' B) ∧
      ∀ s ∈ S '' B, L.len (c (T s)) (velIn I (c ∘ T) (S '' B) s) = 1 := by
  have ud := uniqueDiff oc nt
  obtain ⟨S, T, h0, sS, mS, ocK, ntK, li, sT, dT⟩ := primitive oc nt (L.speed_smooth ud hc hv)
    (fun t ht => L.len_pos _ (hv t ht)) ha
  have mT : MapsTo T (S '' B) B := by rintro _ ⟨u, hu, rfl⟩; rwa [li hu]
  refine ⟨S, T, h0, sS, mS, ocK, ntK, li, sT, hc.comp sT.contMDiffOn mT, fun s hs => ?_⟩
  have udK := uniqueDiff ocK ntK s hs
  have e : velIn I (c ∘ T) (S '' B) s =
      (L.len (c (T s)) (velIn I c B (T s)))⁻¹ • velIn I c B (T s) := by
    have := mfderivWithin_comp s ((hc _ (mT hs)).mdifferentiableWithinAt (by simp))
      (dT s hs).differentiableWithinAt.mdifferentiableWithinAt mT udK.uniqueMDiffWithinAt
    rw [velIn, this, ContinuousLinearMap.comp_apply, eq_smul_one (mfderivWithin _ _ T _ s _),
      map_smul]
    congr 1
    rw [mfderivWithin_eq_fderivWithin]
    simpa [one] using! (dT s hs).derivWithin udK
  rw [e]
  refine (L.len_smul _ _ _).trans ?_
  have p := L.len_pos _ (hv _ (mT hs))
  rw [abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']

/-- A chart `σ` with the domain `U`, onto an interval `K`, in which the length of a tangent vector
is the absolute value of its coordinate. The inverse map is `τ`. -/
structure UnitChart (L : Len M I) where
  U : Set M
  K : Set ℝ
  σ : M → ℝ
  τ : ℝ → M
  openU : IsOpen U
  ocK : K.OrdConnected
  ntK : K.Nontrivial
  smooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ σ U
  smooth_inv : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ τ K
  maps : MapsTo σ U K
  maps_inv : MapsTo τ K U
  left : LeftInvOn τ σ U
  right : LeftInvOn σ τ K
  length : ∀ x ∈ U, ∀ v : TangentSpace I x, L.len x v = |mvfderiv I σ x v|

theorem coord_vel {B : Set ℝ} {s : ℝ} (ud : UniqueDiffWithinAt ℝ B s) {c : ℝ → M} {f : M → ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c B s) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c s)) :
    mvfderiv I f (c s) (velIn I c B s) = derivWithin (f ∘ c) B s := by
  have := DFunLike.congr_fun (mvfderiv_comp_mfderivWithin s hf hc ud.uniqueMDiffWithinAt) (one s)
  rw [mvfderivWithin_eq_fderivWithin] at this
  exact this.symm.trans (by simp only [one, ContinuousLinearMap.comp_apply]; rfl)

/-- The tangent space has dimension one. -/
theorem Len.multiple (L : Len M I) {x : M} {w : TangentSpace I x} (hw : w ≠ 0)
    (v : TangentSpace I x) : ∃ a : ℝ, v = a • w := by
  have n : L.ℓ w ≠ 0 := fun h => hw (L.ℓ.injective (h.trans (map_zero L.ℓ).symm))
  refine ⟨L.ℓ v / L.ℓ w, L.ℓ.injective ?_⟩
  refine Eq.trans ?_ (map_smul L.ℓ (L.ℓ v / L.ℓ w) w).symm
  exact (div_mul_cancel₀ _ n).symm

theorem len_eq [IsManifold I ∞ M] (L : Len M I) {B : Set ℝ} {s : ℝ}
    (ud : UniqueDiffWithinAt ℝ B s) {c : ℝ → M} {f : M → ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c B s) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c s))
    (hs : s ∈ B) (h : EqOn (f ∘ c) id B) (h1 : L.len (c s) (velIn I c B s) = 1)
    (v : TangentSpace I (c s)) : L.len (c s) v = |mvfderiv I f (c s) v| := by
  obtain ⟨a, rfl⟩ := L.multiple (velIn_ne_zero ud hc hf hs h) v
  rw [L.len_smul, h1, map_smul, coord_vel ud hc hf, derivWithin_congr h (h hs)]
  rw [derivWithin_id _ _ ud, smul_eq_mul, mul_one, mul_one]

/-- A chart `φ` onto an interval `B` becomes a unit chart when the length is integrated. -/
theorem integrate [IsManifold I ∞ M] (L : Len M I) {B : Set ℝ} (oc : B.OrdConnected)
    (nt : B.Nontrivial) {U : Set M} (hU : IsOpen U) {φ : M → ℝ} {ψ : ℝ → M}
    (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U) (hψ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ ψ B)
    (m : MapsTo φ U B) (m' : MapsTo ψ B U) (l : LeftInvOn ψ φ U) (r : LeftInvOn φ ψ B)
    {q : M} (hq : q ∈ U) :
    ∃ (C : UnitChart L) (S : ℝ → ℝ), C.U = U ∧ C.σ = S ∘ φ ∧ C.K = S '' B ∧ C.σ q = 0 ∧
      StrictMonoOn S B ∧ ContDiffOn ℝ ∞ S B := by
  have ud := uniqueDiff oc nt
  have hv : ∀ t ∈ B, velIn I ψ B t ≠ 0 := fun t ht =>
    velIn_ne_zero (ud t ht) ((hψ t ht).mdifferentiableWithinAt (by simp))
      (((hφ _ (m' ht)).contMDiffAt (hU.mem_nhds (m' ht))).mdifferentiableAt (by simp)) ht r
  obtain ⟨S, T, h0, sS, mS, ocK, ntK, li, sT, sψ, one⟩ := arcParameter L oc nt hψ hv (m hq)
  have mT : MapsTo T (S '' B) B := by rintro _ ⟨u, hu, rfl⟩; rwa [li hu]
  have ri : LeftInvOn S T (S '' B) := by rintro _ ⟨u, hu, rfl⟩; rw [li hu]
  have sσ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (S ∘ φ) U := sS.contMDiffOn.comp hφ m
  have left : LeftInvOn (ψ ∘ T) (S ∘ φ) U := fun x hx => by
    simp only [Function.comp, li (m hx), l hx]
  refine ⟨⟨U, S '' B, S ∘ φ, ψ ∘ T, hU, ocK, ntK, sσ, sψ, fun x hx => mem_image_of_mem S (m hx),
    fun s hs => m' (mT hs), left, fun s hs => ?_, fun x hx v => ?_⟩,
    S, rfl, rfl, rfl, h0, mS, sS⟩
  · simp only [Function.comp, r (mT hs), ri hs]
  · have hs : S (φ x) ∈ S '' B := mem_image_of_mem S (m hx)
    have hx' : (ψ ∘ T) (S (φ x)) = x := left hx
    revert v
    rw [← hx']
    intro v
    exact len_eq L (uniqueDiff ocK ntK _ hs) ((sψ _ hs).mdifferentiableWithinAt (by simp))
      (((sσ _ (m' (mT hs))).contMDiffAt (hU.mem_nhds (m' (mT hs)))).mdifferentiableAt (by simp))
      hs (fun s hs => by simp only [Function.comp, r (mT hs), ri hs, id]) (one _ hs) v

/-- Around each point of a manifold without boundary there is a unit chart onto an open
interval. -/
theorem exists_unitChart [BoundarylessManifold I M] [IsManifold I ∞ M] (L : Len M I) (q : M) :
    ∃ C : UnitChart L, q ∈ C.U ∧ IsOpen C.K ∧ C.σ q = 0 := by
  have hq : extChartAt I q q ∈ interior (extChartAt I q).target :=
    (ModelWithCorners.isInteriorPoint_iff).mp BoundarylessManifold.isInteriorPoint
  have hn : L.ℓ.symm ⁻¹' interior (extChartAt I q).target ∈ 𝓝 (L.coord q q) :=
    L.ℓ.symm.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by
      simpa [Len.coord] using hq))
  obtain ⟨ε, he, hB⟩ := Metric.mem_nhds_iff.mp hn
  set B := Metric.ball (L.coord q q) ε with hBdef
  have hB' : ∀ t ∈ B, L.ℓ.symm t ∈ (extChartAt I q).target := fun t ht => interior_subset (hB ht)
  have oc : B.OrdConnected := by rw [hBdef, Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have nt : B.Nontrivial := by
    rw [hBdef, Real.ball_eq_Ioo]; 
    exact ⟨L.coord q q, ⟨by linarith, by linarith⟩, L.coord q q + ε / 2,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have cont : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (L.coord q) (chartAt H q).source :=
    fun x hx => (L.coord_smooth hx).contMDiffWithinAt
  obtain ⟨C, S, hU, -, hK, h0, mS, -⟩ := integrate L oc nt
    (U := (chartAt H q).source ∩ L.coord q ⁻¹' B)
    (cont.continuousOn.isOpen_inter_preimage (chartAt H q).open_source Metric.isOpen_ball)
    (φ := L.coord q) (ψ := (extChartAt I q).symm ∘ L.ℓ.symm) (cont.mono inter_subset_left)
    ((contMDiffOn_extChartAt_symm q).comp L.ℓ.symm.contDiff.contMDiff.contMDiffOn hB')
    (fun x hx => hx.2)
    (fun t ht => ⟨by simpa using (extChartAt I q).map_target (hB' t ht), by
      have e : L.coord q ((extChartAt I q).symm (L.ℓ.symm t)) = t := by
        simp only [Len.coord, Function.comp, (extChartAt I q).right_inv (hB' t ht),
          L.ℓ.apply_symm_apply]
      exact mem_preimage.mpr (e.symm ▸ ht)⟩)
    (fun x hx => by
      have : x ∈ (extChartAt I q).source := by rw [extChartAt_source]; exact hx.1
      simp only [Len.coord, Function.comp, L.ℓ.symm_apply_apply, (extChartAt I q).left_inv this])
    (fun t ht => by
      simp only [Len.coord, Function.comp, (extChartAt I q).right_inv (hB' t ht),
        L.ℓ.apply_symm_apply])
    (q := q) ⟨mem_chart_source H q, mem_preimage.mpr (Metric.mem_ball_self he)⟩
  refine ⟨C, hU ▸ ⟨mem_chart_source H q, mem_preimage.mpr (Metric.mem_ball_self he)⟩, ?_, h0⟩
  rw [hK, isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  have oK := hK ▸ C.ocK
  obtain ⟨l, u, hlu, hs⟩ := (mem_nhds_iff_exists_Ioo_subset).mp (Metric.isOpen_ball.mem_nhds ht)
  have hl : (l + t) / 2 ∈ B := hs ⟨by linarith [hlu.1], by linarith [hlu.1, hlu.2]⟩
  have hu : (t + u) / 2 ∈ B := hs ⟨by linarith [hlu.1, hlu.2], by linarith [hlu.2]⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds (mS hl ht (by linarith [hlu.1]))
    (mS ht hu (by linarith [hlu.2]))) (Ioo_subset_Icc_self.trans
    (oK.out (mem_image_of_mem S hl) (mem_image_of_mem S hu)))

end Arche.Lessons.Manifolds.UnitLength
