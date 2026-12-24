import Arche.Lessons.Fibrations.CircleGroups

/-! top.fibrations.linked.proof: any two fibres of the Hopf map are linked. -/

namespace Arche.Lessons.Fibrations.Linked
open Set Topology HopfSections Spheres CircleGroups Quaternion
open Arche.Lessons.Quaternions.Hopf (turn act Axis sides compose unitSq moveI J)
open scoped unitInterval
noncomputable section

/-- The complement of the fibre over `x`. -/
abbrev Off (x : S2) := {q : S3 // hopf q ≠ x}

/-- For `q = z + j w` with complex `z` and `w`, the number `(1 - t) z + j w`. -/
def push (t : I) (q : ℍ) : ℍ :=
  q - (((t : ℝ) : ℍ) * ((q.re : ℍ) + (q.imI : ℍ) * Quaternions.Hopf.I))

lemma push_parts (t : I) (q : ℍ) : (push t q).re = (1 - t) * q.re ∧
    (push t q).imI = (1 - t) * q.imI ∧ (push t q).imJ = q.imJ ∧ (push t q).imK = q.imK := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [push, Quaternions.Hopf.I] <;> ring

lemma push_continuous {X : Type*} [TopologicalSpace X] {t : X → I} {f : X → ℍ}
    (ht : Continuous t) (hf : Continuous f) : Continuous fun x => push (t x) (f x) := by
  have a : Continuous fun x => ((t x : ℝ) : ℍ) :=
    continuous_coe.comp (continuous_subtypeVal.comp ht)
  have b : Continuous fun x => (((f x).re : ℝ) : ℍ) := continuous_coe.comp (continuous_re.comp hf)
  have c : Continuous fun x => (((f x).imI : ℝ) : ℍ) := continuous_coe.comp (continuous_imI.comp hf)
  exact hf.sub (a.mul (b.add (c.mul continuous_const)))

lemma parts_norm (q : S3) : (q : ℍ).re ^ 2 + (q : ℍ).imI ^ 2 + (q : ℍ).imJ ^ 2 +
    (q : ℍ).imK ^ 2 = 1 := by
  rw [← normSq_def']
  exact (unitSq q).1 (norm_S3 q)

/-- The fibre over `i` is the set `w = 0`. -/
lemma fibre_north (q : S3) : hopf q = north ↔ (q : ℍ).imJ = 0 ∧ (q : ℍ).imK = 0 := by
  have n := parts_norm q
  constructor
  · intro h
    have e := congrArg (fun x : S2 => (x : ℍ).imI) h
    simp only [hopf_val, act, north, Quaternions.Hopf.I] at e
    simp at e
    constructor <;> nlinarith [sq_nonneg (q : ℍ).imJ, sq_nonneg (q : ℍ).imK]
  · rintro ⟨c, d⟩
    rw [c, d] at n
    apply Subtype.ext
    rw [hopf_val]
    ext <;> simp [act, north, Quaternions.Hopf.I, c, d] <;> linarith

/-- As `j i j̄ = -i`, the fibre over `-i` is the set `z = 0`. -/
lemma fibre_south {q : S3} (a : (q : ℍ).re = 0) (b : (q : ℍ).imI = 0) : hopf q = south := by
  have n := parts_norm q
  rw [a, b] at n
  apply Subtype.ext
  rw [hopf_val]
  ext <;> simp [act, south, Quaternions.Hopf.I, a, b] <;> linarith

lemma push_ne (t : I) (q : Off north) : push t q ≠ 0 := by
  intro h
  apply q.2
  obtain ⟨-, -, c, d⟩ := push_parts t (q.1 : ℍ)
  rw [h] at c d
  exact (fibre_north _).2 ⟨c.symm, d.symm⟩

/-- Division by the length. -/
def unitize (q : ℍ) : ℍ := ((‖q‖⁻¹ : ℝ) : ℍ) * q

lemma unitize_norm {q : ℍ} (h : q ≠ 0) : ‖unitize q‖ = 1 := by
  rw [unitize, norm_mul, norm_coe, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma unitize_parts (q : ℍ) : (unitize q).re = ‖q‖⁻¹ * q.re ∧
    (unitize q).imI = ‖q‖⁻¹ * q.imI ∧ (unitize q).imJ = ‖q‖⁻¹ * q.imJ ∧
      (unitize q).imK = ‖q‖⁻¹ * q.imK := by
  simp only [unitize, coe_mul_eq_smul]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma unitize_continuous {X : Type*} [TopologicalSpace X] {f : X → ℍ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => unitize (f x) := by
  have n : Continuous fun x => ‖f x‖⁻¹ := hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)
  have c : Continuous fun x => ((‖f x‖⁻¹ : ℝ) : ℍ) := continuous_coe.comp n
  exact c.mul hf

lemma val_continuous {X : Type*} [TopologicalSpace X] {x : S2} {f : X → Off x}
    (hf : Continuous f) : Continuous fun y => ((f y).1 : ℍ) :=
  continuous_subtypeVal.comp (continuous_subtypeVal.comp hf)

lemma unitize_off (t : I) (q : Off north) (n : ‖unitize (push t q)‖ = 1) :
    hopf ⟨unitize (push t q), mem_sphere_zero_iff_norm.2 n⟩ ≠ north := by
  intro h
  have n := inv_ne_zero (norm_ne_zero_iff.2 (push_ne t q))
  obtain ⟨-, -, c, d⟩ := push_parts t (q.1 : ℍ)
  obtain ⟨-, -, c', d'⟩ := unitize_parts (push t q)
  obtain ⟨k, l⟩ := (fibre_north _).1 h
  change (unitize (push t q)).imJ = 0 at k
  change (unitize (push t q)).imK = 0 at l
  rw [c', c] at k
  rw [d', d] at l
  exact q.2 ((fibre_north _).2 ⟨(mul_eq_zero.1 k).resolve_left n, (mul_eq_zero.1 l).resolve_left n⟩)

/-- The deformation `r_s(z + j w) = ((1-s) z + j w) / |(1-s) z + j w|` of the complement of the
fibre over `i`. -/
def deform : C(I × Off north, Off north) where
  toFun z := ⟨⟨unitize (push z.1 z.2), mem_sphere_zero_iff_norm.2 (unitize_norm (push_ne _ _))⟩,
    unitize_off z.1 z.2 (unitize_norm (push_ne _ _))⟩
  continuous_toFun := by
    have p : Continuous fun z : I × Off north => push z.1 z.2 :=
      push_continuous continuous_fst (val_continuous continuous_snd)
    have u : Continuous fun z : I × Off north => unitize (push z.1 z.2) :=
      unitize_continuous p fun z => push_ne _ _
    exact (u.subtype_mk _).subtype_mk _

lemma deform_val (t : I) (q : Off north) :
    ((deform (t, q)).1 : ℍ) = unitize (push t q) := rfl

/-- The deformation fixes the points with `z = 0`. -/
lemma deform_fix (t : I) {q : Off north} (a : (q.1 : ℍ).re = 0) (b : (q.1 : ℍ).imI = 0) :
    deform (t, q) = q := by
  have e : push t q = q.1 := by
    obtain ⟨p, r, c, d⟩ := push_parts t (q.1 : ℍ)
    rw [a, mul_zero] at p
    rw [b, mul_zero] at r
    ext
    · rw [p, a]
    · rw [r, b]
    · exact c
    · exact d
  refine Subtype.ext (Subtype.ext ?_)
  rw [deform_val, e, unitize, norm_S3, inv_one, coe_one, one_mul]

lemma deform_zero (q : Off north) : deform (0, q) = q := by
  have e : push 0 q = q.1 := by
    obtain ⟨p, r, c, d⟩ := push_parts 0 (q.1 : ℍ)
    ext
    · simpa using p
    · simpa using r
    · exact c
    · exact d
  refine Subtype.ext (Subtype.ext ?_)
  rw [deform_val, e, unitize, norm_S3, inv_one, coe_one, one_mul]

/-- At the end the points are in the fibre over `-i`. -/
lemma deform_one (q : Off north) : hopf (deform (1, q)).1 = south := by
  obtain ⟨p, r, -, -⟩ := push_parts 1 (q.1 : ℍ)
  apply fibre_south
  · rw [deform_val, (unitize_parts _).1, p]; simp
  · rw [deform_val, (unitize_parts _).2.1, r]; simp

/-- The point `j`. -/
def jay : S3 := ⟨J, mem_sphere_zero_iff_norm.2 normJ⟩

lemma hopf_jay : hopf jay = south := fibre_south rfl rfl

lemma hopf_turned (q : S3) (z : S1) : hopf (turned q z) = hopf q := hopf_eq.2 ⟨z, rfl⟩

/-- The circle through `q` in the complement of another fibre. -/
def ring {x : S2} (q : Off x) : C(A, Off x) :=
  ⟨fun a => ⟨turned q.1 (angle a), by rw [hopf_turned]; exact q.2⟩,
    ((turned_continuous.comp (continuous_const.prodMk angle.continuous))).subtype_mk _⟩

lemma turned_zero (q : S3) : turned q (angle 0) = q := by
  apply Subtype.ext
  change (q : ℍ) * angle 0 = q
  have := angle_coe 0
  rw [AddCircle.coe_zero] at this
  rw [this]
  simp [turn]

/-- The point `j` in the complement of the fibre over `i`. -/
def base : Off north := ⟨jay, by rw [hopf_jay]; exact north_ne_south.symm⟩

lemma ring_parts (a : A) : ((ring base a).1 : ℍ).re = 0 ∧ ((ring base a).1 : ℍ).imI = 0 := by
  obtain ⟨t, ht⟩ := (angle a).2
  change (J * (angle a : ℍ)).re = 0 ∧ (J * (angle a : ℍ)).imI = 0
  rw [ht]
  constructor <;> simp [J, turn, Quaternions.Hopf.I]

/-- The end of the deformation, as a map to the circle. -/
def toCircle : C(Off north, A) :=
  ⟨fun q => angle.symm (quot jay (deform (1, q)).1 ((deform_one q).trans hopf_jay.symm)), by
    have d : Continuous fun q : Off north => deform (1, q) :=
      deform.continuous.comp (continuous_const.prodMk continuous_id)
    exact angle.symm.continuous.comp (quot_continuous (continuous_subtypeVal.comp d) _)⟩

lemma ring_toCircle (q : Off north) : ring base (toCircle q) = deform (1, q) := by
  apply Subtype.ext
  change turned jay (angle (angle.symm _)) = _
  rw [angle.apply_symm_apply, turned_quot]

lemma toCircle_ring (a : A) : toCircle (ring base a) = a := by
  apply angle.injective
  change angle (angle.symm _) = _
  rw [angle.apply_symm_apply]
  apply Subtype.ext
  change star J * ((deform (1, ring base a)).1 : ℍ) = _
  rw [deform_fix 1 (ring_parts a).1 (ring_parts a).2]
  change star J * (J * (angle a : ℍ)) = _
  rw [← mul_assoc, (sides normJ).1, one_mul]

/-- Multiplication with `a` from the left sends fibres to fibres. -/
def left {x y : S2} (a : S3) (h : act a x = y) : C(Off x, Off y) :=
  ⟨fun q => ⟨⟨a * q.1, by rw [mem_sphere_zero_iff_norm, norm_mul, norm_S3, norm_S3, one_mul]⟩, by
    intro e
    apply q.2
    have : act (a * q.1) Quaternions.Hopf.I = act a x := (congrArg Subtype.val e).trans h.symm
    rw [compose] at this
    apply Subtype.ext
    rw [hopf_val, ← Quaternions.Hopf.undo (norm_S3 a) (act q.1 _), this,
      Quaternions.Hopf.undo (norm_S3 a)]⟩, by
    have m : Continuous fun q : Off x => (a : ℍ) * (q.1 : ℍ) :=
      continuous_const.mul (val_continuous continuous_id)
    exact (m.subtype_mk _).subtype_mk _⟩

/-- The circle `a j S¹` generates the group of the complement of the fibre over `h(a)`: Step 1,
moved by the multiplication with `a`. -/
theorem generator (x : S2) : ∃ q : Off x, Generates (once.map (ring q).continuous) ∧
    ∀ y : Off x, Joined y q := by
  obtain ⟨a, ha, e⟩ := moveI x.2
  let α : S3 := ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
  let α' : S3 := ⟨star a, mem_sphere_zero_iff_norm.2 (by rw [Quaternion.norm_star, ha])⟩
  let l : C(Off north, Off x) := left α e
  let l' : C(Off x, Off north) := left α' (by rw [← e]; exact Quaternions.Hopf.undo ha _)
  have ll' (q) : l (l' q) = q := Subtype.ext (Subtype.ext (by
    change a * (star a * (q.1 : ℍ)) = q.1
    rw [← mul_assoc, (sides ha).2, one_mul]))
  have l'l (q) : l' (l q) = q := Subtype.ext (Subtype.ext (by
    change star a * (a * (q.1 : ℍ)) = q.1
    rw [← mul_assoc, (sides ha).1, one_mul]))
  have hl (t : A) : ring (l base) t = l (ring base t) := Subtype.ext (Subtype.ext (by
    change a * J * (angle t : ℍ) = a * (J * (angle t : ℍ))
    rw [mul_assoc]))
  let R : C(I × Off x, Off x) := ⟨fun z => l (deform (z.1, l' z.2)), by fun_prop⟩
  have R1 (q) : R (1, q) = ring (l base) (toCircle (l' q)) := by
    rw [hl, ring_toCircle]; rfl
  refine ⟨l base, core (ring (l base)) (toCircle.comp l') (fun t => ?_) R (fun q => ?_) R1
    fun t c => ?_, fun y => ?_⟩
  · change toCircle (l' _) = t
    rw [hl, l'l, toCircle_ring]
  · change l (deform (0, l' q)) = q
    rw [deform_zero, ll']
  · change l (deform (t, l' _)) = _
    rw [hl, l'l, deform_fix t (ring_parts c).1 (ring_parts c).2]
  · have h₁ : Joined y (ring (l base) (toCircle (l' y))) :=
      ⟨{ toFun := fun t => R (t, y)
         continuous_toFun := by fun_prop
         source' := by change l (deform (0, l' y)) = y; rw [deform_zero, ll']
         target' := R1 y }⟩
    have h₂ : Joined (ring (l base) (toCircle (l' y))) (ring (l base) 0) :=
      (PathConnectedSpace.joined _ _).map (ring (l base)).continuous
    have h₃ : ring (l base) 0 = l base := Subtype.ext (turned_zero _)
    rw [h₃] at h₂
    exact h₁.trans h₂

/-- Step 2. Let `q(s)` be a path in the complement from `q` to the point of `generator`. Then the
loop `z ↦ q z` is moved by `q(s) z`. -/
theorem everyRing {x : S2} (q : Off x) : Generates (once.map (ring q).continuous) := by
  obtain ⟨q₀, h, j⟩ := generator x
  obtain ⟨γ⟩ := j q
  refine Generates.move (g := ring q₀) ⟨⟨fun z => ring (γ z.1) z.2, ?_⟩, fun a => ?_, fun a => ?_⟩ h
  · exact ((turned_continuous.comp ((continuous_subtypeVal.comp
      (γ.continuous.comp continuous_fst)).prodMk (angle.continuous.comp continuous_snd)))).subtype_mk _
  · simp
  · simp

/-- top.fibrations.linked.proof. Let `C` and `C'` be the fibres of the Hopf map over different
points `x` and `y`. The complement of `C` is path connected, and its fundamental group is
infinite cyclic at each base point. For `q` in `C'` the loop `t ↦ q (cos 2πt + i sin 2πt)`, which
runs once through `C'`, generates it. The circle `C'` cannot be contracted in the complement of
`C`, even if no point is held fixed. -/
theorem linked (x y : S2) (hxy : y ≠ x) :
    PathConnectedSpace (Off x) ∧
    (∀ q : Off x, Nonempty (FundamentalGroup (Off x) q ≃* Multiplicative ℤ)) ∧
    ∀ (q : S3) (hq : hopf q = y), ∃ (off : ∀ z : S1, hopf (turned q z) ≠ x)
      (γ : Path (⟨q, hq.trans_ne hxy⟩ : Off x) ⟨q, hq.trans_ne hxy⟩),
      (∀ t : I, ((γ t).1 : ℍ) = q * turn Quaternions.Hopf.I (2 * Real.pi * t)) ∧
      (∀ g : FundamentalGroup (Off x) ⟨q, hq.trans_ne hxy⟩, ∃ k : ℤ, g = .of (.mk γ) ^ k) ∧
      ¬ (⟨fun z => ⟨turned q z, off z⟩, (turned_continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk _⟩ : C(S1, Off x)).Nullhomotopic := by
  refine ⟨?_, fun q => ((everyRing q).cast (Subtype.ext (turned_zero _)).symm).iso,
    fun q hq => ?_⟩
  · obtain ⟨q₀, -, j⟩ := generator x
    exact ⟨⟨q₀⟩, fun a b => (j a).trans (j b).symm⟩
  · let q' : Off x := ⟨q, hq.trans_ne hxy⟩
    have h : ring q' 0 = q' := Subtype.ext (turned_zero _)
    refine ⟨fun z => by rw [hopf_turned, hq]; exact hxy,
      (once.map (ring q').continuous).cast h.symm h.symm, fun t => ?_, ?_, fun hn => ?_⟩
    · change (q : ℍ) * angle (once t) = _
      rw [← angle_coe]
      congr 3
      change ((1 : ℤ) • ((t * 1 : ℝ) : A) + ((0 : ℝ) : A)) = _
      simp
    · exact ((everyRing q').cast h.symm).1
    · refine (everyRing q').essential ?_
      exact hn.comp_left (g := ⟨angle, angle.continuous⟩)

end
end Arche.Lessons.Fibrations.Linked
