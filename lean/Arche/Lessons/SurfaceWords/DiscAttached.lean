import Arche.Lessons.SurfaceWords.DiscLoop

/-! top.surfaces.van-kampen.proof, Step 4: the open cover of a space with an attached disc.

`Attached w i Φ` says that `X` arises from `Y` by gluing the border of a disc along the loop `w`: `X` has
the quotient topology of `Y ⊕ Disc`, the point `circ 1 t` of the border is glued to `w t`, and nothing else
is glued. `U = outer Φ` is `X` without the centre of the disc and `V = inner Φ` is the open disc. The disc
without its centre is pushed to its border (`exists_deformation`). AttachedGroup.lean computes the group. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.DiscLoop
namespace Arche.Lessons.SurfaceWords.DiscAttached
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {y : Y}

/-- `X` arises from `Y` by gluing the border of the disc to `Y` along `w`, with the maps `i` and `Φ`. -/
structure Attached (w : Path y y) (i : Y → X) (Φ : Disc → X) : Prop where
  quot : IsQuotientMap (Sum.elim i Φ)
  border : ∀ t : I, Φ (circ 1 t) = i (w t)
  inj : Function.Injective i
  inside : ∀ z z' : Disc, ‖(z : ℂ)‖ < 1 → Φ z = Φ z' → z = z'
  apart : ∀ z : Disc, ‖(z : ℂ)‖ < 1 → ∀ a, Φ z ≠ i a

namespace Attached
variable {w : Path y y} {i : Y → X} {Φ : Disc → X} (h : Attached w i Φ)

/-- The centre of the disc. -/
def ctr : Disc := ⟨0, by simp⟩

include h
lemma ci : Continuous i := h.quot.continuous.comp continuous_inl
lemma cΦ : Continuous Φ := h.quot.continuous.comp continuous_inr

omit h in
/-- A point of the disc is inside, or it is a point of the border. -/
lemma cases (z : Disc) : ‖(z : ℂ)‖ < 1 ∨ ∃ t : I, circ 1 t = z := by
  rcases (mem_closedBall_zero_iff.mp z.2).lt_or_eq with l | l
  · exact Or.inl l
  · obtain ⟨t, ht, e⟩ := circ_surj one_pos l
    exact Or.inr ⟨⟨t, by simpa using ht⟩, Subtype.ext e⟩

lemma onto (p : X) : (∃ a, i a = p) ∨ ∃ z : Disc, ‖(z : ℂ)‖ < 1 ∧ Φ z = p := by
  obtain ⟨a | z, rfl⟩ := h.quot.surjective p
  · exact Or.inl ⟨a, rfl⟩
  · rcases cases z with l | ⟨t, rfl⟩
    · exact Or.inr ⟨z, l, rfl⟩
    · exact Or.inl ⟨_, (h.border t).symm⟩

lemma isOpen_iff {S : Set X} : IsOpen S ↔ IsOpen (i ⁻¹' S) ∧ IsOpen (Φ ⁻¹' S) := by
  rw [← h.quot.isOpen_preimage, isOpen_sum_iff]; rfl

/-! ### The open sets `U` and `V` -/

omit h in
/-- `X` without the centre of the disc. -/
def outer (Φ : Disc → X) : Set X := {Φ ctr}ᶜ
omit h in
/-- The open disc. -/
def inner (Φ : Disc → X) : Set X := Φ '' {z | ‖(z : ℂ)‖ < 1}

lemma ne_ctr {z : Disc} : Φ z ∈ outer Φ ↔ (z : ℂ) ≠ 0 := by
  refine not_congr ⟨fun e => ?_, fun e => ?_⟩
  · exact congrArg Subtype.val (h.inside ctr z (by simp [ctr]) (Eq.symm e)).symm
  · exact congrArg Φ (Subtype.ext e)

lemma i_mem (a : Y) : i a ∈ outer Φ := fun e => h.apart ctr (by simp [ctr]) a (Eq.symm e)

lemma mem_inner {z : Disc} : Φ z ∈ inner Φ ↔ ‖(z : ℂ)‖ < 1 := by
  refine ⟨?_, fun l => ⟨z, l, rfl⟩⟩
  rintro ⟨z', l, e⟩
  exact h.inside z' z l e ▸ l

lemma open_outer : IsOpen (outer Φ) := by
  rw [h.isOpen_iff]
  constructor
  · convert isOpen_univ; exact eq_univ_of_forall h.i_mem
  · convert (isOpen_compl_singleton (x := (0 : ℂ))).preimage (continuous_subtypeVal (p := (· ∈ Metric.closedBall (0 : ℂ) 1)))
    ext z; exact h.ne_ctr

lemma open_image {S : Set Disc} (hS : ∀ z ∈ S, ‖(z : ℂ)‖ < 1) (o : IsOpen S) : IsOpen (Φ '' S) := by
  rw [h.isOpen_iff]
  constructor
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun a => ?_
    rintro ⟨z, hz, e⟩
    exact h.apart z (hS z hz) a e
  · convert o
    ext z
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨z', hz, e⟩
    exact h.inside z' z (hS _ hz) e ▸ hz

omit h in
lemma open_ball : IsOpen {z : Disc | ‖(z : ℂ)‖ < 1} :=
  isOpen_lt (by fun_prop) continuous_const

lemma open_inner : IsOpen (inner Φ) := h.open_image (fun _ hz => hz) open_ball

lemma union : outer Φ ∪ inner Φ = univ := by
  refine eq_univ_of_forall fun p => ?_
  rcases h.onto p with ⟨a, rfl⟩ | ⟨z, l, rfl⟩
  · exact Or.inl (h.i_mem a)
  · exact Or.inr (h.mem_inner.mpr l)

omit h in
/-- The ring `0 < |z| < r`, closed at `r` or not, is path connected. -/
lemma ring_connected (J : Set ℝ) (cv : Convex ℝ J) (ne : J.Nonempty) (hJ : ∀ r ∈ J, 0 < r ∧ r ≤ 1) :
    IsPathConnected {z : Disc | ‖(z : ℂ)‖ ∈ J} := by
  let f : J × ℝ → Disc := fun p => ⟨p.1.1 * Complex.exp (p.2 * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hJ _ p.1.2).1]
    exact (hJ _ p.1.2).2⟩
  have : PathConnectedSpace J := isPathConnected_iff_pathConnectedSpace.mp (cv.isPathConnected ne)
  have cf : Continuous f := by unfold f; fun_prop
  have := isPathConnected_range cf
  convert this using 1
  ext z
  constructor
  · intro hz
    exact ⟨(⟨_, hz⟩, Complex.arg z), Subtype.ext (Complex.norm_mul_exp_arg_mul_I z)⟩
  · rintro ⟨⟨r, s⟩, rfl⟩
    change ‖(r.1 : ℂ) * Complex.exp (s * Complex.I)‖ ∈ J
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hJ _ r.2).1]
    exact r.2

lemma connected_inner : IsPathConnected (inner Φ) := by
  refine IsPathConnected.image ?_ h.cΦ
  have : IsPathConnected (Metric.ball (0 : ℂ) 1) := (convex_ball _ _).isPathConnected (by simp)
  have := this.preimage_coe (U := Metric.closedBall (0 : ℂ) 1) Metric.ball_subset_closedBall
  convert this using 1
  ext z; simp

lemma inter_eq : outer Φ ∩ inner Φ = Φ '' {z | ‖(z : ℂ)‖ ∈ Ioo (0 : ℝ) 1} := by
  ext p
  constructor
  · rintro ⟨h1, z, l, rfl⟩
    exact ⟨z, ⟨norm_pos_iff.mpr (h.ne_ctr.mp h1), l⟩, rfl⟩
  · rintro ⟨z, ⟨l0, l1⟩, rfl⟩
    exact ⟨h.ne_ctr.mpr (norm_pos_iff.mp l0), z, l1, rfl⟩

lemma connected_inter : IsPathConnected (outer Φ ∩ inner Φ) := by
  rw [h.inter_eq]
  exact (ring_connected _ (convex_Ioo _ _) ⟨1 / 2, by norm_num⟩ fun r hr => ⟨hr.1, hr.2.le⟩).image h.cΦ

lemma connected_outer [PathConnectedSpace Y] : IsPathConnected (outer Φ) := by
  have e : outer Φ = range i ∪ Φ '' {z | ‖(z : ℂ)‖ ∈ Ioc (0 : ℝ) 1} := by
    ext p
    constructor
    · intro hp
      rcases h.onto p with ⟨a, rfl⟩ | ⟨z, l, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨z, ⟨norm_pos_iff.mpr (h.ne_ctr.mp hp), l.le⟩, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨z, l, rfl⟩)
      · exact h.i_mem a
      · exact h.ne_ctr.mpr (norm_pos_iff.mp l.1)
  rw [e]
  refine (isPathConnected_range h.ci).union ((ring_connected _ (convex_Ioc _ _) ⟨1, by simp⟩
    fun r hr => hr).image h.cΦ) ⟨i (w 0), ⟨_, rfl⟩, circ 1 (0 : I), ?_, h.border 0⟩
  change ‖(circ 1 ((0 : I) : ℝ) : ℂ)‖ ∈ Ioc (0 : ℝ) 1
  rw [norm_circ]; simp

/-! ### Pushing the disc without its centre to its border -/

/-- `Y` and the disc without its centre, before gluing. -/
lemma quot_outer : IsQuotientMap ((outer Φ).restrictPreimage (Sum.elim i Φ)) :=
  h.quot.restrictPreimage_isOpen h.open_outer

omit h in
/-- The map to `Y`, before gluing. -/
def toY (w : Path y y) : Y ⊕ Disc → Y := Sum.elim id fun z => wrap w (angle z)

omit [TopologicalSpace X] h in
lemma toY_border (t : I) : toY w (Sum.inr (circ 1 t)) = w t := by
  change wrap w (angle (circ 1 t)) = _
  have := angle_circ one_pos (t : ℝ)
  rw [Complex.ofReal_one, one_mul] at this
  rw [this, wrap_apply]

lemma toY_eq {a b : Y ⊕ Disc} (e : Sum.elim i Φ a = Sum.elim i Φ b) : toY w a = toY w b := by
  -- a point of the border may be replaced by a point of `Y`
  have red (a : Y ⊕ Disc) : (∃ c, Sum.elim i Φ a = i c ∧ toY w a = c) ∨
      ∃ z : Disc, a = Sum.inr z ∧ ‖(z : ℂ)‖ < 1 := by
    rcases a with c | z
    · exact Or.inl ⟨c, rfl, rfl⟩
    · rcases cases z with l | ⟨t, rfl⟩
      · exact Or.inr ⟨z, rfl, l⟩
      · exact Or.inl ⟨w t, h.border t, toY_border t⟩
  rcases red a with ⟨c, h1, h2⟩ | ⟨z, rfl, l⟩ <;> rcases red b with ⟨c', h3, h4⟩ | ⟨z', rfl, l'⟩
  · rw [h2, h4]; exact h.inj (h1.symm.trans (e.trans h3))
  · exact absurd (e.symm.trans h1) (h.apart z' l' c)
  · exact absurd (e.trans h3) (h.apart z l c')
  · rw [h.inside z z' l e]

omit [TopologicalSpace X] [TopologicalSpace Y] h in
lemma scale_mem (z : Disc) (s : I) : (((1 - s : ℝ) + s * ‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * z ∈ Metric.closedBall (0 : ℂ) 1 := by
  have l := mem_closedBall_zero_iff.mp z.2
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (add_nonneg (sub_nonneg.mpr s.2.2) (mul_nonneg s.2.1 (by positivity))), add_mul, mul_assoc]
  have : ‖(z : ℂ)‖⁻¹ * ‖(z : ℂ)‖ ≤ 1 := inv_mul_le_one
  nlinarith [s.2.1, s.2.2]

omit h in
/-- The deformation before gluing: a point `z` of the disc moves to `z/|z|`. -/
def slide (i : Y → X) (Φ : Disc → X) (p : (Y ⊕ Disc) × I) : X :=
  Sum.elim i (fun z => Φ ⟨_, scale_mem z p.2⟩) p.1

omit [TopologicalSpace X] [TopologicalSpace Y] h in
lemma slide_eq (z : Disc) (s : I) (hz : ‖(z : ℂ)‖ = 1) : (⟨_, scale_mem z s⟩ : Disc) = z := by
  apply Subtype.ext; simp [hz]

lemma slide_fibre {a b : Y ⊕ Disc} (e : Sum.elim i Φ a = Sum.elim i Φ b) (s : I) :
    slide i Φ (a, s) = slide i Φ (b, s) := by
  have red (a : Y ⊕ Disc) : (∃ c, Sum.elim i Φ a = i c ∧ slide i Φ (a, s) = i c) ∨
      ∃ z : Disc, a = Sum.inr z ∧ ‖(z : ℂ)‖ < 1 := by
    rcases a with c | z
    · exact Or.inl ⟨c, rfl, rfl⟩
    · rcases cases z with l | ⟨t, rfl⟩
      · exact Or.inr ⟨z, rfl, l⟩
      · refine Or.inl ⟨w t, h.border t, ?_⟩
        change Φ _ = _
        rw [slide_eq _ _ (norm_circ _ _), h.border]
  rcases red a with ⟨c, h1, h2⟩ | ⟨z, rfl, l⟩ <;> rcases red b with ⟨c', h3, h4⟩ | ⟨z', rfl, l'⟩
  · rw [h2, h4, h.inj (h1.symm.trans (e.trans h3))]
  · exact absurd (e.symm.trans h1) (h.apart z' l' c)
  · exact absurd (e.trans h3) (h.apart z l c')
  · rw [h.inside z z' l e]

lemma slide_end (a : Y ⊕ Disc) (ha : Sum.elim i Φ a ∈ outer Φ) : slide i Φ (a, 1) = i (toY w a) := by
  rcases a with c | z
  · rfl
  · have z0 : (z : ℂ) ≠ 0 := h.ne_ctr.mp ha
    have pos := norm_pos_iff.mpr z0
    obtain ⟨t, ht, e⟩ := circ_surj (k := 1) one_pos (z := (‖(z : ℂ)‖⁻¹ : ℝ) * (z : ℂ)) (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
        inv_mul_cancel₀ pos.ne'])
    have e' : (⟨_, scale_mem z 1⟩ : Disc) = circ 1 t := by
      apply Subtype.ext; rw [e]; simp
    have ez : (z : ℂ) = (‖(z : ℂ)‖ : ℂ) * circ 1 t := by
      rw [e, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ pos.ne', Complex.ofReal_one, one_mul]
    change Φ _ = i (wrap w (angle z))
    rw [e', ez, angle_circ pos]
    have := h.border ⟨t, by simpa using ht⟩
    rw [← wrap_apply] at this
    exact this

lemma continuousAt_toY (a : Y ⊕ Disc) (ha : Sum.elim i Φ a ∈ outer Φ) : ContinuousAt (toY w) a := by
  rcases a with c | z
  · exact IsOpenEmbedding.inl.continuousAt_iff.mp continuousAt_id
  · refine IsOpenEmbedding.inr.continuousAt_iff.mp ?_
    refine (wrap w).continuous.continuousAt.comp ?_
    exact ContinuousAt.comp (g := angle) (f := fun z : Disc => (z : ℂ))
      (continuousOn_angle.continuousAt (isOpen_compl_singleton.mem_nhds (h.ne_ctr.mp ha)))
      continuous_subtypeVal.continuousAt

lemma continuousAt_slide (a : Y ⊕ Disc) (s : I) (ha : Sum.elim i Φ a ∈ outer Φ) :
    ContinuousAt (slide i Φ) (a, s) := by
  rcases a with c | z
  · have o := (IsOpenEmbedding.inl (X := Y) (Y := Disc)).prodMap (IsOpenEmbedding.id (X := I))
    refine (o.continuousAt_iff (x := (c, s))).mp ?_
    exact (h.ci.comp continuous_fst).continuousAt
  · have o := (IsOpenEmbedding.inr (X := Y) (Y := Disc)).prodMap (IsOpenEmbedding.id (X := I))
    refine (o.continuousAt_iff (x := (z, s))).mp ?_
    refine h.cΦ.continuousAt.comp ?_
    refine IsInducing.subtypeVal.continuousAt_iff.mpr ?_
    have : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (h.ne_ctr.mp ha)
    change ContinuousAt (fun p : Disc × I => (((1 - p.2 : ℝ) + p.2 * ‖(p.1 : ℂ)‖⁻¹ : ℝ) : ℂ) * p.1) (z, s)
    fun_prop (disch := assumption)

/-- The retraction of `U` to `Y` and the deformation in `X`. -/
theorem exists_deformation : ∃ (r : C(outer Φ, Y)) (D : C(outer Φ × I, X)),
    (∀ p, D (p, 0) = p) ∧ (∀ p, D (p, 1) = i (r p)) ∧
    (∀ a (ha : Sum.elim i Φ a ∈ outer Φ), r ⟨_, ha⟩ = toY w a) ∧
    ∀ a (ha : Sum.elim i Φ a ∈ outer Φ) s, D (⟨_, ha⟩, s) = slide i Φ (a, s) := by
  let q := (outer Φ).restrictPreimage (Sum.elim i Φ)
  have hq : IsQuotientMap q := h.quot_outer
  choose g hg using hq.surjective
  have r_eq (a) : toY w (g (q a)).1 = toY w a.1 := h.toY_eq (congrArg Subtype.val (hg (q a)))
  have D_eq (a) (s) : slide i Φ ((g (q a)).1, s) = slide i Φ (a.1, s) :=
    h.slide_fibre (congrArg Subtype.val (hg (q a))) s
  refine ⟨⟨fun p => toY w (g p).1, ?_⟩, ⟨fun p => slide i Φ ((g p.1).1, p.2), ?_⟩, fun p => ?_, fun p => ?_,
    fun a ha => r_eq ⟨a, ha⟩, fun a ha s => D_eq ⟨a, ha⟩ s⟩
  · rw [hq.continuous_iff]
    have : (fun p => toY w (g p).1) ∘ q = fun a => toY w a.1 := funext r_eq
    rw [this]
    exact continuous_iff_continuousAt.mpr fun a =>
      (h.continuousAt_toY a.1 a.2).comp continuous_subtypeVal.continuousAt
  · refine hq.continuous_lift_prod_left ?_
    simp only [D_eq]
    exact continuous_iff_continuousAt.mpr fun p =>
      (h.continuousAt_slide p.1.1 p.2 p.1.2).comp
        (f := fun p : ((Sum.elim i Φ) ⁻¹' outer Φ) × I => (p.1.1, p.2)) (by fun_prop)
  · refine Eq.trans ?_ (congrArg Subtype.val (hg p))
    change slide i Φ ((g p).1, 0) = Sum.elim i Φ (g p).1
    rcases (g p).1 with c | z
    · rfl
    · change Φ _ = Φ z
      congr 1; apply Subtype.ext; simp
  · exact h.slide_end _ (g p).2

end Attached
end
end Arche.Lessons.SurfaceWords.DiscAttached
