import Arche.Lessons.SurfaceWords.DiscAttached

/-! top.surfaces.van-kampen.proof, Step 4: the group of a space with an attached disc is `π₁(Y)/N`, and
the whole theorem. The space `Glued w` is the quotient of `Y ⊕ Disc` itself. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.DiscLoop
open Arche.Lessons.SurfaceWords.DiscAttached Arche.Lessons.SurfaceWords.DiscAttached.Attached
namespace Arche.Lessons.SurfaceWords.AttachedGroup
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {y : Y}
  {w : Path y y} {i : Y → X} {Φ : Disc → X}

instance : ContractibleSpace Disc := Metric.contractibleSpace_closedBall zero_le_one

/-- The open disc is embedded, so a path in `V` is a path in the disc. -/
lemma lift_inner (h : Attached w i Φ) (δ : C(I, X)) (hδ : ∀ t, δ t ∈ inner Φ) :
    ∃ ζ : C(I, Disc), ∀ t, ‖(ζ t : ℂ)‖ < 1 ∧ Φ (ζ t) = δ t := by
  choose ζ h1 h2 using hδ
  let e : {z : Disc | ‖(z : ℂ)‖ < 1} → X := fun z => Φ z
  have oe : IsOpenEmbedding e := by
    refine .of_continuous_injective_isOpenMap (h.cΦ.comp continuous_subtypeVal)
      (fun a b k => Subtype.ext (h.inside _ _ a.2 k)) fun S hS => ?_
    have : e '' S = Φ '' (Subtype.val '' S) := by rw [image_image]
    rw [this]
    refine h.open_image ?_ (open_ball.isOpenMap_subtypeVal S hS)
    rintro _ ⟨z, -, rfl⟩; exact z.2
  have c : Continuous fun t => (⟨ζ t, h1 t⟩ : {z : Disc | ‖(z : ℂ)‖ < 1}) := by
    rw [oe.isInducing.continuous_iff]
    convert δ.continuous using 1
    exact funext h2
  exact ⟨⟨ζ, continuous_subtypeVal.comp c⟩, fun t => ⟨h1 t, h2 t⟩⟩

/-- The point `(1 + s)/2` of the disc. -/
def ray (s : I) : Disc := ⟨((1 + s) / 2 : ℝ), by
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [s.2.1, s.2.2]⟩

lemma ray_ne (s : I) : (ray s : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by linarith [s.2.1])

lemma angle_ray (s : I) : angle (ray s) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
  unfold angle
  rw [show Complex.arg (ray s) = 0 from Complex.arg_ofReal_of_nonneg (by linarith [s.2.1])]

lemma ray_one : ray 1 = circ 1 (0 : I) := by apply Subtype.ext; simp [ray, circ_val]

/-- Let `X` arise from the path connected space `Y` by gluing the border of a disc along the loop `w`.
The inclusion of `Y` induces an isomorphism of `π₁(Y)/N` to `π₁(X)`. -/
theorem attached_group [PathConnectedSpace Y] (h : Attached w i Φ) :
    ∃ e : FundamentalGroup X (i y) ≃* FundamentalGroup Y y ⧸ Subgroup.normalClosure {cls w},
      ∀ a, e (push ⟨i, h.ci⟩ rfl a) = QuotientGroup.mk a := by
  let N := Subgroup.normalClosure {cls w}
  obtain ⟨r, D, D0, D1, hr, hD⟩ := h.exists_deformation
  have wrap0 : wrap w ((0 : ℝ) : AddCircle (2 * Real.pi)) = y := by
    have := wrap_apply w 0
    simpa using this
  -- the base point and the path `ρ` to the border
  have ray_mem (s) : Φ (ray s) ∈ outer Φ := h.ne_ctr.mpr (ray_ne s)
  have hx : Φ (ray 0) ∈ outer Φ ∩ inner Φ := ⟨ray_mem 0, h.mem_inner.mpr (by
    change ‖(((1 + ((0 : I) : ℝ)) / 2 : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real]; norm_num)⟩
  have r_ray (s) : r ⟨_, ray_mem s⟩ = y := by
    refine (hr (Sum.inr (ray s)) (ray_mem s)).trans ?_
    change wrap w (angle _) = y
    rw [angle_ray, wrap0]
  have i1 : Φ (ray 1) = i y := by rw [ray_one, h.border]; simp
  let ρ' : Path (⟨_, hx.1⟩ : outer Φ) ⟨i y, h.i_mem y⟩ :=
    ⟨⟨fun s => ⟨Φ (ray s), ray_mem s⟩, by
      refine Continuous.subtype_mk (h.cΦ.comp (Continuous.subtype_mk ?_ _)) _
      fun_prop⟩, rfl, Subtype.ext i1⟩
  let ρ : Path (Φ (ray 0)) (i y) := ρ'.map continuous_subtypeVal
  -- a loop in `U` can be pushed to `Y`
  have deform (p : Path (⟨_, hx.1⟩ : outer Φ) ⟨_, hx.1⟩) :
      FundamentalGroup.map (incl (outer Φ)) _ (cls p) =
        move ρ (push ⟨i, h.ci⟩ rfl (push r (r_ray 0) (cls p))) := by
    rw [push_cls r, push_eq (f := ⟨i, h.ci⟩) rfl (q := ((p.map r.continuous).cast (r_ray 0).symm
      (r_ray 0).symm).map h.ci) (fun t => rfl), move_cls]
    refine cls_deform (D.comp ⟨fun q : I × I => (p q.2, q.1), by fun_prop⟩) _ _ ρ (fun t => D0 _)
      (fun t => D1 _) (fun s => ?_) (fun s => ?_)
    all_goals
      change D (p _, s) = Φ (ray s)
      simp only [Path.source, Path.target]
      refine (hD (Sum.inr (ray 0)) hx.1 s).trans ?_
      change Φ _ = _
      refine congrArg Φ (Subtype.ext ?_)
      change (((1 - s : ℝ) + s * ‖(((1 + ((0 : I) : ℝ)) / 2 : ℝ) : ℂ)‖⁻¹ : ℝ) : ℂ) * (((1 + ((0 : I) : ℝ)) / 2 : ℝ) : ℂ)
        = (((1 + s) / 2 : ℝ) : ℂ)
      rw [Complex.norm_real, ← Complex.ofReal_mul]
      congr 1
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
      push_cast; field_simp; ring
  -- loops in `V` are trivial
  have trivial_inner (p : Path (⟨_, hx.2⟩ : inner Φ) ⟨_, hx.2⟩) :
      FundamentalGroup.map (incl (inner Φ)) _ (cls p) = 1 := by
    obtain ⟨ζ, hζ⟩ := lift_inner h ((incl _).comp p.toContinuousMap) fun t => (p t).2
    rw [map_cls]
    refine cls_null ⟨Φ, h.cΦ⟩ _ ζ ?_ fun t => (hζ t).2
    refine h.inside _ _ (hζ 0).1 ((hζ 0).2.trans (Eq.trans ?_ (hζ 1).2.symm))
    change (p 0 : X) = p 1
    rw [p.source, p.target]
  -- the homomorphism `π₁(X) → π₁(Y)/N`
  have := h.connected_outer
  obtain ⟨k, ⟨kU, kV⟩, -⟩ := van_kampen h.open_outer h.open_inner h.union h.connected_outer
    h.connected_inner h.connected_inter hx ((QuotientGroup.mk' N).comp (push r (r_ray 0))) 1 (by
      intro a
      obtain ⟨p, rfl⟩ := cls_surj a
      -- a loop in the ring has an angle, so it is homotopic to a power of `w` in `Y`
      obtain ⟨ζ, hζ⟩ := lift_inner h ((incl _).comp p.toContinuousMap) fun t => (p t).2.2
      have ζ0 (t) : (ζ t : ℂ) ≠ 0 := h.ne_ctr.mp (by rw [(hζ t).2]; exact (p t).2.1)
      have ends (t) (ht : (p t : X) = Φ (ray 0)) : angle (ζ t) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [h.inside _ _ (hζ t).1 ((hζ t).2.trans ht), angle_ray]
      let c : Path ((0 : ℝ) : AddCircle (2 * Real.pi)) ((0 : ℝ) : AddCircle (2 * Real.pi)) :=
        ⟨⟨fun t => angle (ζ t), continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := angle) (f := fun t => (ζ t : ℂ))
            (continuousOn_angle.continuousAt (isOpen_compl_singleton.mem_nhds (ζ0 t)))
            (by fun_prop)⟩, ends 0 (by rw [p.source]), ends 1 (by rw [p.target])⟩
      obtain ⟨n, hn⟩ := cls_wrap w c wrap0
      rw [map_cls, MonoidHom.comp_apply, MonoidHom.one_apply]
      have : push r (r_ray 0) (cls (p.map (continuous_inclusion inter_subset_left))) = cls w ^ n := by
        rw [← hn, push_cls (wrap w)]
        refine push_eq _ fun t => ?_
        refine Eq.trans ?_ (hr (Sum.inr (ζ t)) (h.ne_ctr.mpr (ζ0 t)))
        exact congrArg r (Subtype.ext (hζ t).2.symm)
      refine (congrArg _ this).trans ?_
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.zpow_mem _ (Subgroup.subset_normalClosure rfl) n))
  -- the homomorphism `π₁(Y)/N → π₁(X)`: the loop `w` can be contracted in the disc
  have hw : N ≤ (push ⟨i, h.ci⟩ rfl : FundamentalGroup Y y →* FundamentalGroup X (i y)).ker := by
    refine Subgroup.normalClosure_le_normal (singleton_subset_iff.mpr ?_)
    refine MonoidHom.mem_ker.mpr ?_
    rw [push_eq rfl (q := w.map h.ci) fun t => rfl]
    refine cls_null ⟨Φ, h.cΦ⟩ _ ⟨fun t => circ 1 t, by fun_prop⟩ ?_ fun t => h.border t
    change circ 1 ((0 : I) : ℝ) = circ 1 ((1 : I) : ℝ)
    have := circ_zero 1 one_pos
    rw [Nat.cast_one] at this
    simpa using this.symm
  let j := QuotientGroup.lift N (push ⟨i, h.ci⟩ rfl) hw
  have k_i (a) : k (move ρ (push ⟨i, h.ci⟩ rfl a)) = QuotientGroup.mk a := by
    obtain ⟨p, rfl⟩ := cls_surj a
    let p' : Path (⟨i y, h.i_mem y⟩ : outer Φ) ⟨i y, h.i_mem y⟩ :=
      ⟨⟨fun t => ⟨i (p t), h.i_mem _⟩, by have := h.ci; fun_prop⟩, by simp, by simp⟩
    have e : move ρ (push ⟨i, h.ci⟩ rfl (cls p)) =
        FundamentalGroup.map (incl (outer Φ)) _ (cls (around ρ' p')) := by
      rw [push_eq rfl (q := p.map h.ci) fun t => rfl, move_cls, map_cls]
      refine cls_congr fun t => ?_
      unfold around
      rw [Path.map_trans, Path.map_trans]
      exact trans_congr (fun _ => rfl) (trans_congr (fun _ => rfl) fun _ => rfl) t
    rw [e, kU]
    change QuotientGroup.mk (push r (r_ray 0) (cls (around ρ' p'))) = _
    have : push r (r_ray 0) (cls (around ρ' p')) =
        cls ((Path.refl y).trans (p.trans (Path.refl y).symm)) := by
      refine push_eq _ fun t => ?_
      change ((around ρ' p').map r.continuous) t = _
      unfold around
      rw [Path.map_trans, Path.map_trans]
      refine trans_congr r_ray (trans_congr (fun s => ?_) fun s => r_ray _) t
      exact hr (Sum.inl (p s)) (h.i_mem _)
    rw [this, cls_trans, cls_trans, Path.refl_symm, cls_refl, one_mul, mul_one]
  -- both are inverse to each other
  have j_k (a) : j (k a) = (move ρ).symm a := by
    refine DFunLike.congr_fun (f := j.comp k) (g := (move ρ).symm.toMonoidHom) ?_ a
    refine (van_kampen h.open_outer h.open_inner h.union h.connected_outer
      h.connected_inner h.connected_inter hx (((move ρ).symm.toMonoidHom).comp
        (FundamentalGroup.map (incl (outer Φ)) _)) (((move ρ).symm.toMonoidHom).comp
        (FundamentalGroup.map (incl (inner Φ)) _)) fun a => by
        obtain ⟨p, rfl⟩ := cls_surj a; rfl).unique ⟨fun a => ?_, fun b => ?_⟩
        ⟨fun a => rfl, fun b => rfl⟩
    · obtain ⟨p, rfl⟩ := cls_surj a
      refine (congrArg j (kU (cls p))).trans (Eq.trans ?_ (congrArg (move ρ).symm (deform p)).symm)
      rw [MulEquiv.symm_apply_apply]; rfl
    · obtain ⟨p, rfl⟩ := cls_surj b
      refine (congrArg j (kV (cls p))).trans
        (Eq.trans ?_ (congrArg (move ρ).symm (trivial_inner p)).symm)
      rw [map_one]; exact map_one j
  let K : FundamentalGroup X (i y) →* FundamentalGroup Y y ⧸ N := k.comp (move ρ).toMonoidHom
  refine ⟨MulEquiv.ofBijective K ⟨fun a b e => ?_, fun a => ?_⟩, k_i⟩
  · have := congrArg j (show k (move ρ a) = k (move ρ b) from e)
    rwa [j_k, j_k, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at this
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨_, k_i a⟩

/-! ### The quotient space -/

/-- The point `circ 1 t` of the border of the disc is glued to the point `w t`. -/
def Rel (w : Path y y) (a b : Y ⊕ Disc) : Prop := ∃ t : I, a = Sum.inr (circ 1 t) ∧ b = Sum.inl (w t)

/-- The space that arises from `Y` by gluing the border of a disc to `Y` along the loop `w`. -/
abbrev Glued (w : Path y y) := Quot (Rel w)

/-- The map `Y → Glued w`. -/
def inY (w : Path y y) : C(Y, Glued w) := ⟨fun a => Quot.mk _ (Sum.inl a), by fun_prop⟩

lemma glued (w : Path y y) : Attached w (inY w) fun z => Quot.mk (Rel w) (Sum.inr z) := by
  classical
  -- a map that is injective on `Y`, and one that is injective on the open disc
  let F : Glued w → Y := Quot.lift (toY w) (by
    rintro _ _ ⟨t, rfl, rfl⟩; exact toY_border t)
  let G : Glued w → Option Disc := Quot.lift
    (Sum.elim (fun _ => none) fun z => if ‖(z : ℂ)‖ < 1 then some z else none) (by
      rintro _ _ ⟨t, rfl, rfl⟩; simp [norm_circ])
  refine ⟨?_, fun t => Quot.sound ⟨t, rfl, rfl⟩, fun a b e => congrArg F e, fun z z' l e => ?_,
    fun z l a e => ?_⟩
  · convert (isQuotientMap_quot_mk : IsQuotientMap (Quot.mk (Rel w))) using 1
    funext a; cases a <;> rfl
  · have := congrArg G e
    change (if ‖(z : ℂ)‖ < 1 then some z else none) = if ‖(z' : ℂ)‖ < 1 then some z' else none at this
    rw [ite_eq_left l] at this
    split_ifs at this
    exact Option.some_injective _ this
  · have := congrArg G e
    change (if ‖(z : ℂ)‖ < 1 then some z else none) = none at this
    rw [ite_eq_left l] at this
    cases this

/-- top.surfaces.van-kampen.proof. The first part is the theorem of Seifert and van Kampen. The second one:
for each path connected space `Y` and each loop `w` in `Y` the inclusion of `Y` into the space with the
attached disc induces an isomorphism of `π₁(Y)/N`. -/
theorem seifert_van_kampen :
    (∀ (X G : Type*) [TopologicalSpace X] [Group G] (x : X) (U V : Set X) (_ : IsOpen U) (_ : IsOpen V)
      (_ : U ∪ V = univ) (_ : IsPathConnected U) (_ : IsPathConnected V) (_ : IsPathConnected (U ∩ V))
      (hx : x ∈ U ∩ V) (f : FundamentalGroup U ⟨x, hx.1⟩ →* G) (g : FundamentalGroup V ⟨x, hx.2⟩ →* G)
      (_ : ∀ a : FundamentalGroup (U ∩ V : Set X) ⟨x, hx⟩,
        f (FundamentalGroup.map (⟨inclusion inter_subset_left, continuous_inclusion _⟩ :
          C((U ∩ V : Set X), U)) ⟨x, hx⟩ a) =
        g (FundamentalGroup.map (⟨inclusion inter_subset_right, continuous_inclusion _⟩ :
          C((U ∩ V : Set X), V)) ⟨x, hx⟩ a)),
      ∃! h : FundamentalGroup X x →* G, (∀ a, h (FundamentalGroup.map (incl U) ⟨x, hx.1⟩ a) = f a) ∧
        ∀ b, h (FundamentalGroup.map (incl V) ⟨x, hx.2⟩ b) = g b) ∧
    ∀ (Y : Type*) [TopologicalSpace Y] [PathConnectedSpace Y] (y : Y) (w : Path y y),
      ∃ e : FundamentalGroup (Glued w) (inY w y) ≃* FundamentalGroup Y y ⧸ Subgroup.normalClosure {cls w},
        ∀ a, e (FundamentalGroup.map (inY w) y a) = QuotientGroup.mk a := by
  refine ⟨fun X G _ _ x U V oU oV c cU cV cUV hx f g a => van_kampen oU oV c cU cV cUV hx f g a,
    fun Y _ _ y w => ?_⟩
  obtain ⟨e, he⟩ := attached_group (glued w)
  refine ⟨e, fun a => (congrArg e ?_).trans (he a)⟩
  obtain ⟨p, rfl⟩ := cls_surj a
  exact (push_eq rfl fun t => rfl).symm

end
end Arche.Lessons.SurfaceWords.AttachedGroup
