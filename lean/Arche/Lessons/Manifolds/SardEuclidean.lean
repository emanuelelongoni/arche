import Arche.Lessons.Manifolds.FlatPoints
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-! Sard's theorem for smooth maps between open sets of Euclidean spaces, steps 2 to 4 of
`geo.manifolds.sard.proof`: the dimension of the source is reduced until all derivatives vanish. -/

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology
open Arche.Lessons.Manifolds.FlatPoints
namespace Arche.Lessons.Manifolds.SardEuclidean

/-! ### Coordinates -/

variable {m n k : ℕ}

/-- The vector with the coordinate `0` at the place `j` and the coordinates `z` at the others. -/
def ins (j : Fin (m + 1)) : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => j.insertNth 0 z
      map_add' := fun a b => by
        ext i; refine Fin.succAboveCases j ?_ (fun l => ?_) i <;> simp
      map_smul' := fun c a => by
        ext i; refine Fin.succAboveCases j ?_ (fun l => ?_) i <;> simp }

@[simp] lemma ins_same (j : Fin (m + 1)) (z : Fin m → ℝ) : ins j z j = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) j 0 z

@[simp] lemma ins_succ (j : Fin (m + 1)) (z : Fin m → ℝ) (l : Fin m) :
    ins j z (j.succAbove l) = z l := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j 0 z l

/-- The coordinates at the places different from `i`. -/
def rem (i : Fin (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (i.succAbove l)

@[simp] lemma rem_apply (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (l : Fin n) :
    rem i y l = y (i.succAbove l) := rfl

/-- The point `(t, z)`, with the coordinate `t` at the place `j`. -/
def pt (j : Fin (m + 1)) (t : ℝ) (z : Fin m → ℝ) : Fin (m + 1) → ℝ := ins j z + Pi.single j t

lemma pt_same (j : Fin (m + 1)) (t : ℝ) (z : Fin m → ℝ) : pt j t z j = t := by simp [pt]

lemma pt_succ (j : Fin (m + 1)) (t : ℝ) (z : Fin m → ℝ) (l : Fin m) :
    pt j t z (j.succAbove l) = z l := by simp [pt]

lemma pt_rem (j : Fin (m + 1)) (x : Fin (m + 1) → ℝ) (t : ℝ) :
    pt j t (rem j x) = update x j t := by
  ext i; refine Fin.succAboveCases j ?_ (fun l => ?_) i
  · simp [pt_same]
  · simp [pt_succ]

lemma pt_deriv (j : Fin (m + 1)) (t : ℝ) (z : Fin m → ℝ) : HasFDerivAt (pt j t) (ins j) z :=
  (ins j).hasFDerivAt.add_const _

lemma pt_smooth (j : Fin (m + 1)) (t : ℝ) : ContDiff ℝ ∞ (pt j t) :=
  (ins j).contDiff.add contDiff_const

/-- If `∂w/∂x_j` is not zero at `p`, then `h x = (w x, x₂, …, x_m)`, with `w x` at the place `j`,
is a diffeomorphism from a neighbourhood of `p` to an open set. -/
lemma new_coordinate {U : Set (Fin m → ℝ)} {w : (Fin m → ℝ) → ℝ} (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ w U) {p : Fin m → ℝ} (hp : p ∈ U) {j : Fin m}
    (h : fderiv ℝ w p (Pi.single j 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin m → ℝ) (Fin m → ℝ), p ∈ e.source ∧ e.source ⊆ U ∧
      (∀ x, e x = update x j (w x)) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun x => update x j (w x)
  let L : ((Fin m → ℝ) →L[ℝ] ℝ) → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun φ =>
    ContinuousLinearMap.pi fun i => if i = j then φ else ContinuousLinearMap.proj i
  have hwx : ∀ x ∈ U, ContDiffAt ℝ ∞ w x := fun x hx => hw.contDiffAt (hU.mem_nhds hx)
  have hgs : ∀ x ∈ U, ContDiffAt ℝ ∞ g x := by
    intro x hx
    refine contDiffAt_pi.2 fun i => ?_
    by_cases hi : i = j
    · subst hi; simpa [g] using hwx x hx
    · simp only [g, update_of_ne hi]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff.contDiffAt
  have hgd : ∀ x ∈ U, HasFDerivAt g (L (fderiv ℝ w x)) x := by
    intro x hx
    refine hasFDerivAt_pi.2 fun i => ?_
    by_cases hi : i = j
    · subst hi; simpa [g] using ((hwx x hx).differentiableAt (by simp)).hasFDerivAt
    · simpa [g, hi] using hasFDerivAt_apply (𝕜 := ℝ) i x
  -- the derivative is invertible where `∂w/∂x_j` is not zero
  have hinv : ∀ φ : (Fin m → ℝ) →L[ℝ] ℝ, φ (Pi.single j 1) ≠ 0 →
      ∃ B : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ), (B : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) = L φ := by
    intro φ hφ
    have hi : Injective (L φ).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : ∀ i, i ≠ j → v i = 0 := fun i hi => by simpa [L, hi] using congrFun hv i
      have h2 : φ v = 0 := by simpa [L] using congrFun hv j
      have h3 : v = v j • Pi.single j (1 : ℝ) := by
        ext i; by_cases hi : i = j
        · subst hi; simp
        · simp [h1 i hi, hi]
      rw [h3, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hφ] at h2
      rw [h3, h2, zero_smul]
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, by ext v; rfl⟩
  let V : Set (Fin m → ℝ) := U ∩ {x | fderiv ℝ w x (Pi.single j 1) ≠ 0}
  have hV : IsOpen V :=
    ((hw.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).isOpen_inter_preimage
      hU isOpen_ne
  obtain ⟨B, hB⟩ := hinv _ h
  let e₀ := (hgs p hp).toOpenPartialHomeomorph g (f' := B) (hB ▸ hgd p hp) (by simp)
  let e := e₀.restrOpen V hV
  have he : ∀ x, e x = g x := fun x => rfl
  have hsV : e.source ⊆ V := inter_subset_right
  refine ⟨e, ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hp, h⟩,
    fun x hx => (hsV hx).1, he, fun u hu => ?_⟩
  have hx := hsV (e.map_target hu)
  obtain ⟨B', hB'⟩ := hinv _ hx.2
  exact (e.contDiffAt_symm hu (f₀' := B') (hB' ▸ hgd _ hx.1) (hgs _ hx.1)).contDiffWithinAt

/-! ### The induction -/

/-- The critical points of `f` in `U`. -/
def crit (U : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin n → ℝ)) : Set (Fin m → ℝ) :=
  {x ∈ U | ¬ Surjective (fderiv ℝ f x)}

/-- The statement `P(m)`: the critical values of smooth maps from open sets of `ℝ^m` have measure
zero. -/
def P (m : ℕ) : Prop := ∀ (n : ℕ) (U : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → (Fin n → ℝ)),
  IsOpen U → ContDiffOn ℝ ∞ f U → volume (f '' crit U f) = 0

/-- The surjective linear maps form an open set. -/
lemma isOpen_surjective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsOpen {A : E →L[ℝ] F | Surjective A} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  rw [isOpen_iff_mem_nhds]
  intro A hA
  obtain ⟨R, hR⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hA)
  let R' : F →L[ℝ] E := LinearMap.toContinuousLinearMap R
  have h1 : A.comp R' = 1 := by ext v; exact DFunLike.congr_fun hR v
  have hc : Continuous fun B : E →L[ℝ] F => B.comp R' := by fun_prop
  have h2 : ∀ᶠ B in 𝓝 A, IsUnit (B.comp R') :=
    hc.continuousAt.eventually (Units.isOpen.mem_nhds (show IsUnit (A.comp R') by rw [h1]; exact isUnit_one))
  filter_upwards [h2] with B hB v
  obtain ⟨C, hC⟩ := hB.exists_right_inv
  exact ⟨R' (C v), DFunLike.congr_fun hC v⟩

/-- A compact set has measure zero if its slices have measure zero (`ana.measure.fubini`). -/
lemma null_of_slices (i : Fin (n + 1)) {K : Set (Fin (n + 1) → ℝ)} (hK : IsCompact K)
    (h : ∀ t, volume {z : Fin n → ℝ | pt i t z ∈ K} = 0) : volume K = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  rw [← he.measure_preimage hK.measurableSet.nullMeasurableSet]
  change (volume.prod volume) (e ⁻¹' K) = 0
  rw [Measure.measure_prod_null (e.measurable hK.measurableSet)]
  refine Eventually.of_forall fun t => ?_
  refine Eq.trans (congrArg _ ?_) (h t)
  ext z
  have : e (t, z) = pt i t z := by
    change i.insertNth (α := fun _ => ℝ) t z = _
    ext l; refine Fin.succAboveCases i ?_ (fun l => ?_) l
    · simp [pt_same]
    · simp [pt_succ]
  change e (t, z) ∈ K ↔ _
  rw [this]; rfl

/-- Step 2. The first derivative is not zero. -/
theorem first_step (hP : P m) {U : Set (Fin (m + 1) → ℝ)} {f : (Fin (m + 1) → ℝ) → (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' (crit U f ∩ {x | ¬ Flat 1 f x})) = 0 := by
  have hfx : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  apply null_image_of_local
  rintro p ⟨⟨hp, -⟩, hflat⟩
  -- some partial derivative of a coordinate of `f` is not zero
  obtain ⟨i, j, hij⟩ : ∃ i j, fderiv ℝ f p (Pi.single j 1) i ≠ 0 := by
    by_contra! hcon
    refine hflat fun l h1 h2 a => ?_
    obtain rfl : l = 1 := le_antisymm h2 h1
    rw [iteratedFDeriv_one_apply]
    ext i; exact hcon i (a 0)
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hfi : ContDiffOn ℝ ∞ (fun x => f x i) U := contDiffOn_pi.1 hf i
  have hij' : fderiv ℝ (fun x => f x i) p (Pi.single j 1) ≠ 0 := by
    rw [((hasFDerivAt_pi'.1 (hfx p hp)) i).fderiv]; exact hij
  obtain ⟨e, hpe, heU, he, hes⟩ := new_coordinate hU hfi hp hij'
  -- a closed ball around `p`
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.open_source.mem_nhds hpe)
  let B := Metric.closedBall p r
  refine ⟨B, Metric.closedBall_mem_nhds p hr, measure_mono_null (t := f '' (crit U f ∩ B))
    (image_mono fun x hx => ⟨hx.1.1, hx.2⟩) ?_⟩
  have hBU : B ⊆ U := hrW.trans heU
  have hK : IsCompact (f '' (crit U f ∩ B)) := by
    have h1 : crit U f ∩ B = B ∩ (fderiv ℝ f) ⁻¹' {A | Surjective A}ᶜ := by
      ext x; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hBU h.1, h.2⟩, h.1⟩⟩
    rw [h1]
    have h2 := ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hBU).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall isOpen_surjective.isClosed_compl
    refine ((isCompact_closedBall p r).of_isClosed_subset h2 inter_subset_left).image_of_continuousOn ?_
    exact hf.continuousOn.mono (inter_subset_left.trans hBU)
  refine null_of_slices i hK fun t => ?_
  -- the maps `g_t`
  let O : Set (Fin m → ℝ) := pt j t ⁻¹' e.target
  let gt : (Fin m → ℝ) → (Fin n → ℝ) := fun z => rem i (f (e.symm (pt j t z)))
  have hO : IsOpen O := e.open_target.preimage (pt_smooth j t).continuous
  have hgt : ContDiffOn ℝ ∞ gt O := (rem i).contDiff.comp_contDiffOn
    (hf.comp (hes.comp (pt_smooth j t).contDiffOn fun _ h => h)
      fun z hz => heU (e.map_target hz))
  refine measure_mono_null ?_ (hP n O gt hO hgt)
  rintro z' ⟨x, ⟨⟨hxU, hxc⟩, hxB⟩, hxz⟩
  have hxe : x ∈ e.source := hrW hxB
  have hxt : f x i = t := by rw [hxz, pt_same]
  have hpt : pt j t (rem j x) = e x := by rw [pt_rem, he, hxt]
  have hback : e.symm (pt j t (rem j x)) = x := by rw [hpt, e.left_inv hxe]
  have hzO : rem j x ∈ O := by change pt j t (rem j x) ∈ e.target; rw [hpt]; exact e.map_source hxe
  refine ⟨rem j x, ⟨hzO, fun hs => hxc ?_⟩, ?_⟩
  · -- `(t, z)` is critical for `g` if and only if `z` is critical for `g_t`
    let u := pt j t (rem j x)
    have hut : u ∈ e.target := hzO
    let G : (Fin (m + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u => f (e.symm u)
    let S := fderiv ℝ e.symm u
    have hS : HasFDerivAt e.symm S u :=
      ((hes.contDiffAt (e.open_target.mem_nhds hut)).differentiableAt (by simp)).hasFDerivAt
    have hG : HasFDerivAt G ((fderiv ℝ f x).comp S) u := by
      refine HasFDerivAt.comp u ?_ hS
      change HasFDerivAt f _ (e.symm (pt j t (rem j x)))
      rw [hback]; exact hfx x hxU
    -- the first row is `(1, 0, …, 0)`
    have hrow : ∀ v, fderiv ℝ f x (S v) i = v j := by
      intro v
      have h1 : HasFDerivAt (fun u => G u i) ((ContinuousLinearMap.proj i).comp
        ((fderiv ℝ f x).comp S)) u := (hasFDerivAt_pi'.1 hG) i
      have h2 : (fun u => G u i) =ᶠ[𝓝 u] fun u => u j := by
        filter_upwards [e.open_target.mem_nhds hut] with y hy
        have h3 := congrFun (e.right_inv hy) j
        rw [he, update_self] at h3
        exact h3
      have h4 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_apply (𝕜 := ℝ) j u)
      exact DFunLike.congr_fun h4 v
    -- the other rows contain the block `Dg_t(z)`
    have hblock : fderiv ℝ gt (rem j x) = (rem i).comp (((fderiv ℝ f x).comp S).comp (ins j)) :=
      ((rem i).hasFDerivAt.comp _ (HasFDerivAt.comp (g := G) (rem j x) hG
        (pt_deriv j t (rem j x)))).fderiv
    intro b
    let v₀ : Fin (m + 1) → ℝ := Pi.single j (b i)
    obtain ⟨z, hz⟩ := hs (rem i (b - fderiv ℝ f x (S v₀)))
    refine ⟨S (ins j z + v₀), ?_⟩
    ext l
    refine Fin.succAboveCases i ?_ (fun l => ?_) l
    · rw [hrow]; simp [v₀]
    · rw [hblock] at hz
      have h5 : fderiv ℝ f x (S (ins j z)) (i.succAbove l) =
        b (i.succAbove l) - fderiv ℝ f x (S v₀) (i.succAbove l) := congrFun hz l
      rw [map_add, map_add, Pi.add_apply, h5]; ring
  · change rem i (f (e.symm (pt j t (rem j x)))) = z'
    rw [hback, hxz]; ext l; simp [pt_succ]

/-- Step 3. A higher derivative is not zero. -/
theorem higher_step (hP : P m) {U : Set (Fin (m + 1) → ℝ)} {f : (Fin (m + 1) → ℝ) → (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hk : 1 ≤ k) :
    volume (f '' {x ∈ U | Flat k f x ∧ ¬ Flat (k + 1) f x}) = 0 := by
  have hfx : ∀ x ∈ U, ContDiffAt ℝ ∞ f x := fun x hx => hf.contDiffAt (hU.mem_nhds hx)
  apply null_image_of_local
  rintro p ⟨hp, hflat, hnot⟩
  -- a partial derivative `w` of order `k` with a partial derivative that is not zero
  obtain ⟨a, c, hac⟩ : ∃ (a : Fin (k + 1) → Fin (m + 1)) (c : Fin n),
      iteratedFDeriv ℝ (k + 1) f p (fun q => Pi.single (a q) (1 : ℝ)) c ≠ 0 := by
    by_contra! hcon
    refine hnot fun l h1 h2 a => ?_
    rcases h2.lt_or_eq with h | rfl
    · exact hflat l h1 (Nat.lt_succ_iff.1 h) a
    · ext c; exact hcon a c
  let s : Fin k → Fin (m + 1) → ℝ := fun q => Pi.single (a q.succ) (1 : ℝ)
  let w : (Fin (m + 1) → ℝ) → ℝ := fun x => iteratedFDeriv ℝ k f x s c
  have hD : ∀ x ∈ U, ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k f) x := fun x hx =>
    (hfx x hx).iteratedFDeriv_right (by exact_mod_cast le_top)
  let ev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) c).comp
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin (m + 1) → ℝ) (Fin n → ℝ) s)
  have hw : ContDiffOn ℝ ∞ w U := fun x hx =>
    (ev.contDiff.contDiffAt.comp x (hD x hx)).contDiffWithinAt
  have hwp : fderiv ℝ w p (Pi.single (a 0) 1) ≠ 0 := by
    have h1 : HasFDerivAt w (ev.comp (fderiv ℝ (iteratedFDeriv ℝ k f) p)) p :=
      ev.hasFDerivAt.comp p ((hD p hp).differentiableAt (by simp)).hasFDerivAt
    rw [h1.fderiv]
    rw [iteratedFDeriv_succ_apply_left] at hac
    exact hac
  obtain ⟨e, hpe, heU, he, hes⟩ := new_coordinate hU hw hp hwp
  refine ⟨e.source, e.open_source.mem_nhds hpe, ?_⟩
  -- the restriction to the plane where the new coordinate is zero
  let j := a 0
  let O : Set (Fin m → ℝ) := pt j 0 ⁻¹' e.target
  let gb : (Fin m → ℝ) → (Fin n → ℝ) := fun z => f (e.symm (pt j 0 z))
  have hO : IsOpen O := e.open_target.preimage (pt_smooth j 0).continuous
  have hgb : ContDiffOn ℝ ∞ gb O :=
    hf.comp (hes.comp (pt_smooth j 0).contDiffOn fun _ h => h) fun z hz => heU (e.map_target hz)
  refine measure_mono_null ?_ (hP n O gb hO hgb)
  rintro _ ⟨x, ⟨⟨hxU, hxf, -⟩, hxe⟩, rfl⟩
  have hwx : w x = 0 := congrFun (hxf k hk le_rfl fun q => a q.succ) c
  have hpt : pt j 0 (rem j x) = e x := by rw [pt_rem, he, hwx]
  have hback : e.symm (pt j 0 (rem j x)) = x := by rw [hpt, e.left_inv hxe]
  have hzO : rem j x ∈ O := by change pt j 0 (rem j x) ∈ e.target; rw [hpt]; exact e.map_source hxe
  refine ⟨rem j x, ⟨hzO, fun hs => ?_⟩, congrArg f hback⟩
  -- the derivative is zero there
  have h0 : fderiv ℝ f x = 0 := by
    have h1 := eq_zero_of_partials (hxf 1 le_rfl hk)
    ext v : 1
    have h2 := congrArg (fun A => A fun _ => v) h1
    simpa [iteratedFDeriv_one_apply] using h2
  have h1 : HasFDerivAt gb ((fderiv ℝ f x).comp ((fderiv ℝ e.symm (pt j 0 (rem j x))).comp
      (ins j))) (rem j x) := by
    have h2 := ((hes.contDiffAt (e.open_target.mem_nhds hzO)).differentiableAt
      (by simp)).hasFDerivAt.comp _ (pt_deriv j 0 (rem j x))
    refine HasFDerivAt.comp (rem j x) ?_ h2
    rw [hback]; exact ((hfx x hxU).differentiableAt (by simp)).hasFDerivAt
  rw [h1.fderiv, h0] at hs
  obtain ⟨v, hv⟩ := hs (Pi.single c 1)
  have := congrFun hv c
  simp at this

/-- `P(0)` is true. -/
theorem base : P 0 := by
  intro n U f _ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : crit U f = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hx.2 fun b => ⟨0, Subsingleton.elim _ _⟩
    rw [this]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ((Set.subsingleton_of_subsingleton (s := crit U f)).image f).measure_zero _

/-- Step 4. `P(m)` implies `P(m + 1)`. -/
theorem step (hP : P m) : P (m + 1) := by
  intro n U f hU hf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : crit U f = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hx.2 fun b => ⟨0, Subsingleton.elim _ _⟩
    rw [this]; simp
  -- an order with `(k + 1) n > m + 1`
  let k := m + 1
  have hk : m + 1 < (k + 1) * n := by simp only [k]; nlinarith
  have hdec : crit U f ⊆ (crit U f ∩ {x | ¬ Flat 1 f x}) ∪
      (⋃ l ∈ Finset.Ico 1 k, {x ∈ U | Flat l f x ∧ ¬ Flat (l + 1) f x}) ∪
      {x ∈ U | Flat k f x} := by
    intro x hx
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h4 : ∀ l, 1 ≤ l → l ≤ k → Flat l f x := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; by_contra h; exact h1 ⟨hx, h⟩
      | succ l hl ih =>
        intro hlk
        by_contra h
        exact h2 l (Finset.mem_Ico.2 ⟨hl, hlk⟩) ⟨hx.1, ih (by omega), h⟩
    exact h3 ⟨hx.1, h4 k (by simp [k]) le_rfl⟩
  refine measure_mono_null (image_mono hdec) ?_
  rw [image_union, image_union, image_iUnion₂]
  refine measure_union_null (measure_union_null (first_step hP hU hf) ?_) (flat_points hk hU hf)
  exact (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun l hl =>
    higher_step hP hU hf (Finset.mem_Ico.1 hl).1

/-- Sard's theorem in Euclidean space. -/
theorem euclidean (m : ℕ) : P m := Nat.rec base (fun _ => step) m

end Arche.Lessons.Manifolds.SardEuclidean
