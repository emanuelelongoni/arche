import Mathlib
import Arche.Lessons.VectorFields.ZeroIndex

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Pole
open Arche.Lessons.VectorFields Rotation ZeroIndex Set Complex Filter
open scoped Real Topology
noncomputable section

abbrev E := ℝ × ℝ × ℝ

def sphere : Set E := {p | p.1^2+p.2.1^2+p.2.2^2 = 1}
def north : E := (0,0,1)
def south : E := (0,0,-1)

def D (z : ℂ) : ℝ := 1+z.re^2+z.im^2
def fromPlane (z : ℂ) : E := (2*z.re/D z, 2*z.im/D z, 1-2/D z)
def toPlane (p : E) : ℂ := ⟨p.1/(1-p.2.2), p.2.1/(1-p.2.2)⟩
def turn (p : E) : E := (p.1,-p.2.1,-p.2.2)
def around (w : ℂ) : E := turn (fromPlane w)
def coord (p : E) : ℂ := toPlane (turn p)

/-- Global ambient formula for the velocity. -/
def wind (p : E) : E := (1-p.2.2-p.1^2, -p.1*p.2.1, p.1*(1-p.2.2))

private lemma pos (z : ℂ) : 0 < D z := by unfold D; positivity

private lemma unit (z : ℂ) : fromPlane z ∈ sphere := by
  have := pos z
  simp only [sphere, mem_ofPred_eq, fromPlane]
  field_simp
  unfold D
  ring

private lemma away (z : ℂ) : fromPlane z ≠ north := by
  intro h
  have he : 1-2/D z = 1 := congrArg (fun p : E => p.2.2) h
  linarith [show 0 < 2/D z by have := pos z; positivity]

private lemma nonzero {p : E} (h : p ∈ sphere) (hn : p ≠ north) : 1-p.2.2 ≠ 0 := by
  change p.1^2+p.2.1^2+p.2.2^2 = 1 at h
  intro e
  have ez : p.2.2 = 1 := by linarith
  rw [ez] at h
  exact hn (Prod.ext (by dsimp [north]; nlinarith)
    (Prod.ext (by dsimp [north]; nlinarith) ez))

private lemma back (z : ℂ) : toPlane (fromPlane z) = z := by
  have := pos z
  apply Complex.ext <;> simp only [toPlane, fromPlane, sub_sub_cancel] <;> field_simp

private lemma onto {p : E} (h : p ∈ sphere) (hn : p ≠ north) : fromPlane (toPlane p) = p := by
  have hn' := nonzero h hn
  change p.1^2+p.2.1^2+p.2.2^2 = 1 at h
  have hd : D (toPlane p) = 2/(1-p.2.2) := by
    simp only [D, toPlane]
    field_simp
    linarith
  rw [fromPlane, hd]
  apply Prod.ext
  · simp only [toPlane]
    field_simp
  apply Prod.ext
  · simp only [toPlane]
    field_simp
  · dsimp
    field_simp
    ring

private lemma turns (p : E) : turn (turn p) = p := by simp [turn]

private lemma reflect {p : E} (h : p ∈ sphere) : turn p ∈ sphere := by
  simpa [turn,sphere] using h

private lemma away' {p : E} (h : p ≠ south) : turn p ≠ north := by
  intro e
  exact h ((turns p).symm.trans ((congrArg turn e).trans (by simp [turn,north,south])))

private lemma smooth : ContDiff ℝ ⊤ fromPlane := by
  have hd (z : ℂ) : D z ≠ 0 := (pos z).ne'
  have hr : ContDiff ℝ ⊤ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ⊤ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hc : ContDiff ℝ ⊤ D := by unfold D; fun_prop
  unfold fromPlane
  fun_prop (disch := exact hd)

private lemma smooth' {p : E} (h : p ∈ sphere) (hn : p ≠ north) :
    ContDiffAt ℝ ⊤ toPlane p := by
  have hne := nonzero h hn
  change ContDiffAt ℝ ⊤ (Complex.equivRealProdCLM.symm ∘ fun q : E => (q.1/(1-q.2.2), q.2.1/(1-q.2.2))) p
  fun_prop (disch := exact hne)

def stereo : ℂ ≃ₜ ↥(sphere \ {north}) where
  toFun z := ⟨fromPlane z, unit z, away z⟩
  invFun p := toPlane p.val
  left_inv := back
  right_inv p := Subtype.ext (onto p.property.1 p.property.2)
  continuous_toFun := smooth.continuous.subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun p =>
    (smooth' p.property.1 p.property.2).continuousAt.comp continuous_subtypeVal.continuousAt

def second : ℂ ≃ₜ ↥(sphere \ {south}) where
  toFun z := ⟨around z, reflect (unit z), fun he => away z
    ((turns _).symm.trans ((congrArg turn he).trans (by simp [turn,south,north])))⟩
  invFun p := coord p.val
  left_inv z := by change toPlane (turn (turn (fromPlane z))) = z; rw [turns,back]
  right_inv p := Subtype.ext (by
    change turn (fromPlane (toPlane (turn p.val))) = p.val
    rw [onto (reflect p.property.1) (away' p.property.2),turns])
  continuous_toFun := by
    have := smooth.continuous
    unfold around turn
    fun_prop
  continuous_invFun := continuous_iff_continuousAt.mpr fun p =>
    (smooth' (reflect p.property.1) (away' p.property.2)).continuousAt.comp (f := fun p : ↥(sphere \ {south}) => turn p.val)
      (show ContinuousAt (fun p : ↥(sphere \ {south}) => turn p.val) p by unfold turn; fun_prop)

lemma transition {z : ℂ} (hz : z ≠ 0) : coord (fromPlane z) = z⁻¹ := by
  have hn : Complex.normSq z ≠ 0 := by simpa using hz
  have hD := pos z
  have e : 1 - -(1-2/D z) = 2 * Complex.normSq z / D z := by
    field_simp
    simp [D,Complex.normSq_apply]
    ring
  apply Complex.ext <;> simp only [coord,toPlane,turn,fromPlane,e,Complex.inv_re,Complex.inv_im] <;>
    field_simp

lemma east (z : ℂ) : HasDerivAt (fun t : ℝ => fromPlane (z + t)) (wind (fromPlane z)) 0 := by
  let d (t : ℝ) := 1 + (z.re + t)^2 + z.im^2
  have hd : HasDerivAt d (2*z.re) 0 := by
    simpa [d] using ((((hasDerivAt_id' (0 : ℝ)).const_add z.re).pow 2).const_add 1).add_const
      (z.im ^ 2)
  have dn : d 0 ≠ 0 := by simpa [D,d] using (pos z).ne'
  have ex := (((hasDerivAt_id' (0 : ℝ)).const_add z.re).const_mul 2).fun_div hd dn
  have ey := (hasDerivAt_const (0 : ℝ) (2*z.im)).fun_div hd dn
  have ez := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div hd dn).const_sub 1
  have e := ex.prodMk (ey.prodMk ez)
  simp only [fromPlane,wind,D,Complex.add_re,Complex.add_im,ofReal_re,ofReal_im,add_zero]
  unfold d at e
  apply e.congr_deriv
  simp only [Prod.mk.injEq,add_zero]
  have h : 0 < 1+z.re^2+z.im^2 := pos z
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

lemma tangent (p : E) (hp : p ∈ sphere) :
    p.1*(wind p).1 + p.2.1*(wind p).2.1 + p.2.2*(wind p).2.2 = 0 := by
  change p.1^2+p.2.1^2+p.2.2^2 = 1 at hp
  unfold wind
  dsimp
  linear_combination -p.1 * hp

lemma only (p : E) (hp : p ∈ sphere) : wind p = 0 ↔ p = north := by
  constructor
  · intro h
    by_contra hn
    have hz : p.1 * (1-p.2.2) = 0 := congrArg (fun q : E => q.2.2) h
    have hx := (mul_eq_zero.mp hz).resolve_right (nonzero hp hn)
    have h₁ : 1-p.2.2-p.1^2 = 0 := congrArg (fun q : E => q.1) h
    exact nonzero hp hn (by simpa [hx] using h₁)
  · rintro rfl
    simp [wind,north]

def localWind (w : ℂ) := fderiv ℝ coord (around w) (wind (around w))

private lemma two : IsIndex (fun w : ℂ => -(w^2)) 0 2 := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  let c (t : ℝ) := (r : ℂ)*exp (t*I)
  have cc : ContinuousOn c (Icc 0 (2*π)) := by unfold c; fun_prop
  have nc : ∀ t ∈ Icc 0 (2*π), c t ≠ 0 :=
    fun t _ => mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
  have e : (0 : ℝ) ≤ 2*π := by positivity
  calc
    _ = rot (fun t => (-1 : ℂ)*(c t*c t)) 0 (2*π) := by
      apply rot_congr
      intro t _
      simp [c,sq]
    _ = 2 := by
      rw [rot_const_mul (c := fun t => c t*c t) (z := -1) e (by norm_num) (cc.mul cc) (fun t ht => mul_ne_zero (nc t ht) (nc t ht)),
        rot_mul e cc nc cc nc, show rot c 0 (2*π) = 1 from rot_round hr]
      norm_num
    _ = _ := by norm_num

private lemma pole : around 0 = north := by
  norm_num [around,turn,fromPlane,D,north]

private lemma smoothCoord {p : E} (h : p ∈ sphere) (hs : p ≠ south) :
    ContDiffAt ℝ ⊤ coord p :=
  (smooth' (reflect h) (away' hs)).comp p (show ContDiffAt ℝ ⊤ turn p by unfold turn; fun_prop)

lemma local_formula : localWind = fun w : ℂ => -(w^2) := by
  funext w
  by_cases hw : w = 0
  · rw [localWind,hw,pole, (only _ (by norm_num [sphere,north])).mpr rfl]
    simp
  let z := w⁻¹
  have hz : z ≠ 0 := inv_ne_zero hw
  have hs : fromPlane z ≠ south := by
    intro e
    have := (back z).symm.trans (congrArg toPlane e)
    exact hz (this.trans (by simp [toPlane,south]; exact Complex.ext (by simp) (by simp)))
  have ht := transition hz
  have eq : around w = fromPlane z := by
    have he := congrArg Subtype.val
      (second.apply_symm_apply (⟨fromPlane z,unit z,hs⟩ : ↥(sphere \ {south})))
    change around (coord (fromPlane z)) = fromPlane z at he
    rwa [ht, show z⁻¹ = w from inv_inv w] at he
  rw [localWind, eq]
  have h := ((smoothCoord (unit z) hs).differentiableAt (by simp)).hasFDerivAt
  have h₁ := h.comp_hasDerivAt_of_eq 0 (east z) (by simp)
  have hc : HasDerivAt (fun t : ℝ => z + t) 1 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_add z)
  have h₂ := hc.inv (by simpa using hz)
  have he : (coord ∘ fun t : ℝ => fromPlane (z+t)) = (fun t : ℝ => z+t)⁻¹ := by
    funext t
    by_cases h0 : z + t = 0
    · change coord (fromPlane (z+t)) = (z+t)⁻¹
      rw [h0]
      apply Complex.ext <;> norm_num [coord,turn,toPlane,fromPlane,D]
    · exact transition h0
  rw [he] at h₁
  exact (h₁.unique h₂).trans (by simp [z,inv_pow])

theorem certificate :
    (∀ z, (stereo z).val = fromPlane z) ∧ (∀ w, (second w).val = around w) ∧
    ContDiff ℝ ⊤ fromPlane ∧ ContDiff ℝ ⊤ around ∧
    (∀ p ∈ sphere, p ≠ north → ContDiffAt ℝ ⊤ toPlane p) ∧
    (∀ p ∈ sphere, p ≠ south → ContDiffAt ℝ ⊤ coord p) ∧
    (∀ z : ℂ, z ≠ 0 → coord (fromPlane z) = z⁻¹) ∧
    (∀ z : ℂ, HasDerivAt (fun t : ℝ => fromPlane (z + t)) (wind (fromPlane z)) 0) ∧
    Continuous wind ∧
    (∀ p ∈ sphere, p.1*(wind p).1 + p.2.1*(wind p).2.1 + p.2.2*(wind p).2.2 = 0) ∧
    (∀ p ∈ sphere, wind p = 0 ↔ p = north) ∧
    around 0 = north ∧ localWind = (fun w : ℂ => -(w^2)) ∧ IsIndex localWind 0 2 := by
  refine ⟨fun _ => rfl, fun _ => rfl, smooth, ?_, fun _ => smooth', fun _ => smoothCoord,
    fun _ => transition, east, ?_, tangent, only, pole, local_formula, local_formula.symm ▸ two⟩
  · exact (show ContDiff ℝ ⊤ turn by unfold turn; fun_prop).comp smooth
  · unfold wind; fun_prop

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Pole
