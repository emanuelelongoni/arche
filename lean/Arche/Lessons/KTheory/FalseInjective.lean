import Arche.Lessons.KTheory.Sphere

/-! `top.bundles.false-k-injective.witness`: the closed disc `X` and its boundary circle `A`.
The space `X/A` is a sphere, and `q^* : K̃(X/A) → K̃(X)` is not injective. -/

noncomputable section
open Set Topology unitInterval
namespace Arche.Lessons.KTheory.FalseInjective
open VectorBundles.Shared VectorBundles.Shared.VBundle VectorBundles.Clutching Shared
  Arche.Lessons.KTheory.Ring Maps Sphere

/-- The closed disc `X`. -/
abbrev Disc := {z : ℂ // ‖z‖ ≤ 1}

instance : CompactSpace Disc := isCompact_iff_compactSpace.1 (by
  have : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall 0 1 := by ext z; simp
  exact this ▸ isCompact_closedBall (0 : ℂ) 1)

/-- The boundary circle `A`. -/
def A : Set Disc := {z | ‖z.1‖ = 1}

lemma isClosed_A : IsClosed A := isClosed_eq continuous_subtypeVal.norm continuous_const

/-! ### The disc -/

/-- The homotopy `(z, t) ↦ (1 - t) z` from the identity to a constant map. -/
lemma contraction : (ContinuousMap.id Disc).Homotopic (ContinuousMap.const Disc ⟨0, by simp⟩) := by
  refine ⟨⟨⟨fun p => ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2.1, ?_⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.2.1])).trans p.2.2
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- `K(X) = ℤ[1]`, so the reduced group of `X` is `0`. -/
lemma reduced_disc (x₀ : Disc) (ξ : KRing Disc) (h : ξ ∈ reduced x₀) : ξ = 0 := by
  obtain ⟨n, rfl⟩ := (bijective_of_contraction contraction).2 ξ
  change rankAt x₀ (n • cls (triv Disc 1)) = 0 at h
  rw [cls_one, map_zsmul, map_one, smul_eq_mul, mul_one] at h
  change n • cls (triv Disc 1) = 0
  rw [h, zero_smul]

/-! ### The map `f : X → S²` -/

/-- The first component `sin(π|z|)/|z| · z`, which is `0` for `z = 0`. -/
def first (z : ℂ) : ℂ := ((Real.sin (Real.pi * ‖z‖) / ‖z‖ : ℝ) : ℂ) * z

lemma first_zero : first 0 = 0 := by simp [first]

lemma norm_first {z : ℂ} (h : ‖z‖ ≤ 1) : ‖first z‖ = Real.sin (Real.pi * ‖z‖) := by
  have hs : 0 ≤ Real.sin (Real.pi * ‖z‖) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (mul_le_of_le_one_right Real.pi_pos.le h)
  rw [first, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs (norm_nonneg _))]
  by_cases h0 : ‖z‖ = 0
  · simp [h0]
  · exact div_mul_cancel₀ _ h0

/-- At `0` the first component is continuous, because its absolute value is `sin(π|z|)`. -/
lemma continuous_first : Continuous fun z : Disc => first z.1 := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc : Continuous fun z : Disc => Real.sin (Real.pi * ‖z.1‖) := by fun_prop
  by_cases h0 : z.1 = 0
  · change Filter.Tendsto _ _ (𝓝 (first z.1))
    rw [h0, first_zero]
    refine squeeze_zero_norm (fun w => (norm_first w.2).le) ?_
    have := hc.tendsto z
    rwa [h0, norm_zero, mul_zero, Real.sin_zero] at this
  · exact (Complex.continuous_ofReal.continuousAt.comp
      (hc.continuousAt.div continuous_subtypeVal.norm.continuousAt (norm_ne_zero_iff.2 h0))).mul
      continuous_subtypeVal.continuousAt

/-- The point `(w, s)` of `ℂ × ℝ = ℝ³`. -/
def pt (w : ℂ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[w.re, w.im, s]

lemma pt_mem {w : ℂ} {s : ℝ} (h : ‖w‖ ^ 2 + s ^ 2 = 1) : pt w s ∈ Sph 2 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp [pt]; nlinarith

/-- The map `f(z) = (sin(π|z|)/|z| · z, cos(π|z|))`. -/
def f : C(Disc, Sph 2) where
  toFun z := ⟨pt (first z.1) (Real.cos (Real.pi * ‖z.1‖)), pt_mem (by
    rw [norm_first z.2]; exact Real.sin_sq_add_cos_sq _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_first
    · exact Complex.continuous_im.comp continuous_first
    · change Continuous fun z : Disc => Real.cos (Real.pi * ‖z.1‖)
      fun_prop

lemma f_eq_iff {z z' : Disc} : f z = f z' ↔
    first z.1 = first z'.1 ∧ Real.cos (Real.pi * ‖z.1‖) = Real.cos (Real.pi * ‖z'.1‖) := by
  constructor
  · intro h
    have h := congrArg Subtype.val h
    exact ⟨Complex.ext (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1),
      congrFun (congrArg WithLp.ofLp h) 2⟩
  · rintro ⟨h1, h2⟩
    exact Subtype.ext (by change pt _ _ = pt _ _; rw [h1, h2])

/-- `f` maps `A` to the point `(0, -1)`. -/
lemma f_of_mem {z : Disc} (h : z ∈ A) : (f z).1 = pt 0 (-1) := by
  have h : ‖z.1‖ = 1 := h
  change pt (first z.1) (Real.cos (Real.pi * ‖z.1‖)) = _
  simp [first, h]

/-- `f` identifies two points only if they are equal or both in `A`: the last coordinate determines
`|z|`, and for `0 < |z| < 1` the factor `sin(π|z|)/|z|` is not `0`. -/
lemma f_eq {z z' : Disc} : f z = f z' ↔ z = z' ∨ (z ∈ A ∧ z' ∈ A) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := f_eq_iff.1 h
    have hm : ∀ z : Disc, Real.pi * ‖z.1‖ ∈ Icc 0 Real.pi := fun z =>
      ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le z.2⟩
    have hr : ‖z.1‖ = ‖z'.1‖ :=
      mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos (hm z) (hm z') h2)
    by_cases hA : ‖z.1‖ = 1
    · exact .inr ⟨hA, hr.symm.trans hA⟩
    left
    by_cases h0 : ‖z.1‖ = 0
    · exact Subtype.ext ((norm_eq_zero.1 h0).trans (norm_eq_zero.1 (hr.symm.trans h0)).symm)
    have hpos : 0 < ‖z.1‖ := (norm_nonneg _).lt_of_ne' h0
    have hs : 0 < Real.sin (Real.pi * ‖z.1‖) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_right Real.pi_pos (z.2.lt_of_ne hA))
    rw [first, first, ← hr] at h1
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (div_pos hs hpos).ne') h1)
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · exact Subtype.ext ((f_of_mem h).trans (f_of_mem h').symm)

/-- `f` is surjective: for `(w, s) ∈ S²` take `r` with `cos(πr) = s`; then `sin(πr) = |w|`, and
`(w, s) = f(r u)` with `w = |w| u`, `|u| = 1`. -/
lemma f_surjective : Function.Surjective f := by
  intro x
  obtain ⟨w, s, hx⟩ : ∃ w s, x.1 = pt w s := ⟨zed x, x.1 2, by
    ext i; fin_cases i <;> rfl⟩
  have hn : ‖w‖ ^ 2 + s ^ 2 = 1 := by
    have h := coords x
    rw [hx] at h
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pt] at h; nlinarith
  have hs1 : -1 ≤ s := by nlinarith [sq_nonneg ‖w‖]
  have hs2 : s ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
  let r := Real.arccos s / Real.pi
  have hr : Real.pi * r = Real.arccos s := mul_div_cancel₀ _ Real.pi_pos.ne'
  have hr0 : 0 ≤ r := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
  have hr1 : r ≤ 1 := (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
  have hsin : Real.sin (Real.pi * r) = ‖w‖ := by
    rw [hr, Real.sin_arccos, show 1 - s ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨u, hu, hwu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖w‖ : ℂ) * u = w := by
    by_cases h : w = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · have h' : (‖w‖ : ℂ) ≠ 0 := by simpa using h
      exact ⟨w / ‖w‖, by simp [h], mul_div_cancel₀ _ h'⟩
  have hz : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
  refine ⟨⟨r * u, hz.trans_le hr1⟩, Subtype.ext ?_⟩
  rw [hx]
  change pt (first (r * u)) (Real.cos (Real.pi * ‖(r : ℂ) * u‖)) = _
  have h1 : first (r * u) = w := by
    rw [first, hz, hsin]
    by_cases h0 : r = 0
    · have : ‖w‖ = 0 := by rw [← hsin, h0]; simp
      simp [h0, norm_eq_zero.1 this]
    · have h0' : (r : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [← mul_assoc, Complex.ofReal_div, div_mul_cancel₀ _ h0', hwu]
  rw [h1, hz, hr, Real.cos_arccos hs1 hs2]

/-! ### The homeomorphism `X/A → S²` -/

instance : CompactSpace (Coll A) := inferInstanceAs (CompactSpace (Quotient (collapse A)))

/-- The map `X/A → S²`. -/
def fbar : Coll A → Sph 2 := Quotient.lift f fun _ _ h => f_eq.2 h

lemma fbar_mk (z : Disc) : fbar (collMap A z) = f z := rfl

lemma fbar_bijective : Function.Bijective fbar := by
  constructor
  · intro a b h
    obtain ⟨z, rfl⟩ := collMap_surjective A a
    obtain ⟨z', rfl⟩ := collMap_surjective A b
    exact collMap_eq_iff.2 (f_eq.1 h)
  · intro x
    obtain ⟨z, rfl⟩ := f_surjective x
    exact ⟨collMap A z, rfl⟩

lemma continuous_fbar : Continuous fbar :=
  (isQuotientMap_collMap A).continuous_iff.2 f.continuous

/-- `X/A` is compact and `S²` is a Hausdorff space, so the map is a homeomorphism. -/
def homeo : Coll A ≃ₜ Sph 2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fbar fbar_bijective) continuous_fbar

instance : T2Space (Coll A) := homeo.symm.t2Space

/-! ### The reduced groups -/

/-- The homeomorphism and its inverse as continuous maps. -/
def homeoC : C(Coll A, Sph 2) := ⟨homeo, homeo.continuous⟩
def homeoI : C(Sph 2, Coll A) := ⟨homeo.symm, homeo.symm.continuous⟩

/-- `K(S²) ≅ K(X/A)`. -/
def ringEquiv : KRing (Sph 2) ≃+* KRing (Coll A) :=
  pullEquiv homeoC homeoI
    (by rw [show homeoC.comp homeoI = ContinuousMap.id (Sph 2) from
          ContinuousMap.ext homeo.apply_symm_apply])
    (by rw [show homeoI.comp homeoC = ContinuousMap.id (Coll A) from
          ContinuousMap.ext homeo.symm_apply_apply])

lemma mem_reduced_equiv (a : Coll A) (ξ : KRing (Sph 2)) :
    ringEquiv ξ ∈ reduced a ↔ ξ ∈ reduced (homeo a) := by
  rw [mem_reduced, mem_reduced]
  change _ ↔ rankAt (homeoC a) ξ = 0
  rw [← rankAt_comp_pullHom homeoC a]; rfl

/-- The reduced group of `X/A` is isomorphic to `ℤ`. -/
theorem reduced_quotient (a : Coll A) : Nonempty (ℤ ≃+ reduced a) := by
  obtain ⟨e, he⟩ := exists_reducedEquiv (homeo a)
  let g : ℤ →+ reduced a :=
    { toFun := fun n => ⟨ringEquiv (e n), (mem_reduced_equiv a _).2 (e n).2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun m n => Subtype.ext (by simp) }
  refine ⟨AddEquiv.ofBijective g ⟨fun m n h => ?_, fun ξ => ?_⟩⟩
  · exact e.injective (Subtype.ext (ringEquiv.injective (congrArg Subtype.val h)))
  · obtain ⟨n, hn⟩ := e.surjective ⟨ringEquiv.symm ξ.1, (mem_reduced_equiv a _).1 (by
      rw [RingEquiv.apply_symm_apply]; exact ξ.2)⟩
    refine ⟨n, Subtype.ext ?_⟩
    change ringEquiv (e n : KRing (Sph 2)) = ξ.1
    rw [hn, RingEquiv.apply_symm_apply]

/-- The claim `top.bundles.false-k-injective`: `q^* : K̃(X/A) → K̃(X)` is injective. The reduced
groups are formed with a point `x₀ ∈ A` and its image. -/
def Claim : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : Set X), IsClosed A →
    ∀ x₀ ∈ A, InjOn (pullHom (collMap A)) (reduced (collMap A x₀) : Set (KRing (Coll A)))

/-- `top.bundles.false-k-injective.witness`: for the closed disc `X` and its boundary circle `A` the
space `X/A` is homeomorphic to `S²` by the map `f` of the text, `K(X) = ℤ[1]` and `K̃(X) = 0`, the
group `K̃(X/A)` is isomorphic to `ℤ`, and `q^*` is not injective. So the claim is false. -/
theorem witness : IsClosed A ∧ A.Nonempty ∧
    (∃ h : Coll A ≃ₜ Sph 2, ∀ z : Disc, (h (collMap A z)).1 =
      pt (((Real.sin (Real.pi * ‖z.1‖) / ‖z.1‖ : ℝ) : ℂ) * z.1) (Real.cos (Real.pi * ‖z.1‖))) ∧
    (Function.Bijective fun n : ℤ => n • cls (triv Disc 1)) ∧
    (∀ x₀ ∈ A, reduced x₀ = ⊥ ∧ Nonempty (ℤ ≃+ reduced (collMap A x₀)) ∧
      ¬ InjOn (pullHom (collMap A)) (reduced (collMap A x₀) : Set (KRing (Coll A)))) ∧
    ¬ Claim := by
  have key : ∀ x₀ ∈ A, ¬ InjOn (pullHom (collMap A))
      (reduced (collMap A x₀) : Set (KRing (Coll A))) := fun x₀ _ h => by
    obtain ⟨e⟩ := reduced_quotient (collMap A x₀)
    have h1 : ((e 1 : reduced (collMap A x₀)) : KRing (Coll A)) = 0 := by
      refine h (e 1).2 (zero_mem _) ?_
      rw [reduced_disc x₀ _ (pullHom_mem_reduced (collMap A) (e 1).2), map_zero]
    have h2 : e 1 = 0 := Subtype.ext h1
    exact one_ne_zero (e.injective (h2.trans (map_zero e).symm))
  have h1 : (⟨1, by simp⟩ : Disc) ∈ A := by simp [A]
  refine ⟨isClosed_A, ⟨_, h1⟩, ⟨homeo, fun z => rfl⟩, bijective_of_contraction contraction,
    fun x₀ h => ⟨(Submodule.eq_bot_iff _).2 (reduced_disc x₀), reduced_quotient _, key x₀ h⟩,
    fun h => key _ h1 (h Disc A isClosed_A _ h1)⟩

end Arche.Lessons.KTheory.FalseInjective
