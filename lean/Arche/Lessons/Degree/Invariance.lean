import Arche.Lessons.Degree.Essential

/-! top.degree.invariance.proof. -/

noncomputable section
open Set Metric Topology
namespace Arche.Lessons.Degree.Invariance
open Essential

section Domain
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- top.degree.invariance.proof, step 1. The values at two points that move from `x` and `0` to
opposite points deform `f x - f 0` into an odd field. -/
theorem injective_essential {r : ℝ} (hr : 0 < r) {f : E → E}
    (cf : ContinuousOn f (closedBall 0 r)) (inj : InjOn f (closedBall 0 r)) :
    IsEssential 0 r (fun x => f x - f 0) := by
  -- the time runs backwards: `s = 1 - t`
  let a := fun z : ℝ × E => (1 + (1 - z.1))⁻¹ • z.2
  let b := fun z : ℝ × E => (-(1 - z.1) * (1 + (1 - z.1))⁻¹) • z.2
  let H := fun z => f (a z) - f (b z)
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1 + (1 - t) := by linarith [ht.2]
  have ma : MapsTo a (Icc 0 1 ×ˢ sphere 0 r) (closedBall 0 r) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hx : ‖x‖ = r := by simpa using hx
    have p := pos t ht
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg p.le, hx,
      inv_mul_le_iff₀ p]
    nlinarith [ht.2]
  have mb : MapsTo b (Icc 0 1 ×ˢ sphere 0 r) (closedBall 0 r) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hx : ‖x‖ = r := by simpa using hx
    have p := pos t ht
    rw [mem_closedBall_zero_iff, norm_smul, norm_mul, norm_neg, norm_inv, Real.norm_of_nonneg p.le,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2), hx, mul_assoc, mul_left_comm, inv_mul_le_iff₀ p]
    nlinarith [ht.2]
  have c1 : Continuous fun z : ℝ × E => 1 + (1 - z.1) :=
    continuous_const.add (continuous_const.sub continuous_fst)
  have c2 : Continuous fun z : ℝ × E => -(1 - z.1) := (continuous_const.sub continuous_fst).neg
  have ci : ContinuousOn (fun z : ℝ × E => (1 + (1 - z.1))⁻¹) (Icc 0 1 ×ˢ sphere 0 r) :=
    c1.continuousOn.inv₀ fun z hz => (pos z.1 hz.1).ne'
  have ca : ContinuousOn a (Icc 0 1 ×ˢ sphere 0 r) := ci.smul continuousOn_snd
  have cb : ContinuousOn b (Icc 0 1 ×ˢ sphere 0 r) :=
    (c2.continuousOn.mul ci).smul continuousOn_snd
  have cH : ContinuousOn H (Icc 0 1 ×ˢ sphere 0 r) := (cf.comp ca ma).sub (cf.comp cb mb)
  have nz : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ sphere (0:E) r, H (t,x) ≠ 0 := by
    intro t ht x hx e
    have eq := inj (ma ⟨ht,hx⟩) (mb ⟨ht,hx⟩) (sub_eq_zero.mp e)
    have p := pos t ht
    have : x = 0 := by
      have h : ((1 + (1 - t))⁻¹ - (-(1 - t) * (1 + (1 - t))⁻¹)) • x = 0 := by
        rw [sub_smul]; exact sub_eq_zero.mpr eq
      rw [show (1 + (1 - t))⁻¹ - (-(1 - t) * (1 + (1 - t))⁻¹) = 1 by field_simp; ring,
        one_smul] at h
      exact h
    rw [this] at hx
    simp at hx
    exact hr.ne hx
  have start : IsEssential 0 r (fun x => H (0,x)) := by
    apply odd hr
    intro x _
    simp only [H, a, b, smul_neg, ← neg_smul]
    rw [neg_sub]
    norm_num
  have := homotopy hr H cH nz start
  simpa [H, a, b] using this

/-- A ball around the value of the centre consists of values. -/
theorem ball_image {r : ℝ} (hr : 0 < r) {f : E → E} {u : E}
    (cf : ContinuousOn f (closedBall u r)) (inj : InjOn f (closedBall u r)) :
    ∃ δ > 0, ball (f u) δ ⊆ f '' closedBall u r := by
  let g := fun x => f (u + x)
  have m : MapsTo (fun x => u + x) (closedBall 0 r) (closedBall u r) := fun x hx => by
    simpa [dist_eq_norm] using hx
  have cg : ContinuousOn g (closedBall 0 r) := cf.comp (by fun_prop) m
  have ig : InjOn g (closedBall 0 r) := fun x hx y hy e => add_left_cancel (inj (m hx) (m hy) e)
  have gu : g 0 = f u := by simp [g]
  obtain ⟨δ,hδ,low⟩ : ∃ δ > 0, ∀ x ∈ sphere (0:E) r, δ ≤ ‖g x - g 0‖ :=
    (isCompact_sphere (0:E) r).exists_forall_le'
      ((cg.mono sphere_subset_closedBall).sub continuousOn_const).norm fun x hx => by
        change 0 < ‖g x - g 0‖
        rw [norm_pos_iff, sub_ne_zero]
        intro e
        have := ig (sphere_subset_closedBall hx) (mem_closedBall_self hr.le) e
        rw [this] at hx
        simp at hx
        exact hr.ne hx
  refine ⟨δ,hδ,fun q hq => ?_⟩
  rw [mem_ball_iff_norm, ← gu] at hq
  have es := homotopy hr (fun z : ℝ × E => g z.2 - g 0 - z.1 • (q - g 0))
    ((((cg.mono sphere_subset_closedBall).comp continuousOn_snd fun _ hz => (mem_prod.mp hz).2).sub
      continuousOn_const).sub (by fun_prop)) (by
      intro t ht x hx e
      have : ‖g x - g 0‖ = t * ‖q - g 0‖ := by
        rw [sub_eq_zero.mp e, norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [low x hx, norm_nonneg (q - g 0), ht.2]) (by
      simpa using injective_essential hr cg ig)
  obtain ⟨x,hx,e⟩ := es (fun x => g x - q) (cg.sub continuousOn_const) (fun x _ => by simp)
  exact ⟨u+x,m hx,sub_eq_zero.mp e⟩

/-- top.degree.invariance.proof, step 2. Open sets go to open sets. -/
theorem open_image {U : Set E} (oU : IsOpen U) {f : E → E} (cf : ContinuousOn f U)
    (inj : InjOn f U) : IsOpen (f '' U) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oU.mem_nhds hu)
  obtain ⟨δ,hδ,h⟩ := ball_image hr (cf.mono sub) (inj.mono sub)
  exact ⟨δ,hδ,h.trans (image_mono sub)⟩

/-- top.degree.invariance.proof (a). The image is open and the map is a homeomorphism to it. -/
theorem domain {U : Set E} (oU : IsOpen U) {f : E → E} (cf : ContinuousOn f U)
    (inj : InjOn f U) : IsOpen (f '' U) ∧ ∃ e : U ≃ₜ f '' U, ∀ x : U, (e x : E) = f x := by
  refine ⟨open_image oU cf inj, ?_⟩
  let g : U → f '' U := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have cg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp cf).subtype_mk _
  have bg : Function.Bijective g :=
    ⟨fun x y e => Subtype.ext (inj x.2 y.2 (congrArg Subtype.val e)),
      fun ⟨_,x,hx,e⟩ => ⟨⟨x,hx⟩,Subtype.ext e⟩⟩
  -- the same holds for every open subset of `U`, so the inverse is continuous
  have og : IsOpenMap g := by
    intro W oW
    obtain ⟨V,oV,rfl⟩ := isOpen_induced_iff.mp oW
    have h := open_image (oU.inter oV) (cf.mono inter_subset_left) (inj.mono inter_subset_left)
    refine isOpen_induced_iff.mpr ⟨_,h,?_⟩
    ext ⟨y,hy⟩
    constructor
    · rintro ⟨x,⟨hx,hv⟩,e⟩
      exact ⟨⟨x,hx⟩,hv,Subtype.ext e⟩
    · rintro ⟨⟨x,hx⟩,hv,e⟩
      exact ⟨x,⟨hx,hv⟩,congrArg Subtype.val e⟩
  exact ⟨(Equiv.ofBijective g bg).toHomeomorphOfContinuousOpen cg og, fun _ => rfl⟩
end Domain

/-- The points of `ℝᵐ` as the points of `ℝⁿ` whose last coordinates are `0`. -/
def pad {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if h : i.val < m then x ⟨i,h⟩ else 0

lemma pad_continuous {m n : ℕ} : Continuous (pad (m := m) (n := n)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  by_cases h : i.val < m
  · simp only [h, ↓reduceDIte]; fun_prop
  · simp only [h, ↓reduceDIte]; fun_prop

/-- top.degree.invariance.proof, step 3. A nonempty open set of the larger space is not
homeomorphic to a subset of the smaller one. -/
theorem no_smaller {m n : ℕ} (hmn : m < n) {V : Set (EuclideanSpace ℝ (Fin n))} (oV : IsOpen V)
    (ne : V.Nonempty) {U : Set (EuclideanSpace ℝ (Fin m))} (e : V ≃ₜ U) : False := by
  classical
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => if h : x ∈ V then pad (e ⟨x,h⟩).val else 0
  have ef (x : V) : f x = pad (e x).val := by simp [f]
  have cf : ContinuousOn f V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (pad_continuous.comp (continuous_subtypeVal.comp e.continuous)).congr
      fun x => (ef x).symm
  have inj : InjOn f V := by
    intro x hx y hy h
    rw [ef ⟨x,hx⟩, ef ⟨y,hy⟩] at h
    have : (e ⟨x,hx⟩).val = (e ⟨y,hy⟩).val := by
      ext i
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨i,i.2.trans hmn⟩) h
      simpa [pad] using this
    exact congrArg Subtype.val (e.injective (Subtype.ext this))
  have op := (domain oV cf inj).1
  -- the coordinate with the number `m` vanishes on the image
  let j : Fin n := ⟨m,hmn⟩
  have zero (y) (hy : y ∈ f '' V) : y j = 0 := by
    obtain ⟨x,hx,rfl⟩ := hy
    rw [ef ⟨x,hx⟩]
    simp [pad, j]
  obtain ⟨x,hx⟩ := ne
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp op _ (mem_image_of_mem f hx)
  have h := zero _ (sub (show f x + EuclideanSpace.single j (ε/2) ∈ ball (f x) ε by
    rw [mem_ball_iff_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε))
  have h0 := zero _ (mem_image_of_mem f hx)
  simp [h0] at h
  exact hε.ne' h

/-- top.degree.invariance.proof. Both parts. -/
theorem invariance :
    (∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), IsOpen U → ContinuousOn f U →
      InjOn f U → IsOpen (f '' U) ∧ ∃ e : U ≃ₜ f '' U, ∀ x : U, (e x).val = f x) ∧
    ∀ (m n : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (V : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U → IsOpen V → U.Nonempty → Nonempty (U ≃ₜ V) → m = n := by
  refine ⟨fun n U f oU cf inj => domain oU cf inj, ?_⟩
  rintro m n U V oU oV neU ⟨e⟩
  have neV : V.Nonempty := by
    obtain ⟨x,hx⟩ := neU
    exact ⟨_,(e ⟨x,hx⟩).2⟩
  rcases lt_trichotomy m n with h|h|h
  · exact (no_smaller h oV neV e.symm).elim
  · exact h
  · exact (no_smaller h oU neU e).elim

end Arche.Lessons.Degree.Invariance
