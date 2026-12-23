import Mathlib
open UpperHalfPlane Set
open scoped MatrixGroups ComplexConjugate
noncomputable section
namespace Arche.Lessons.Hyperbolic.HalfPlane

/-- Each constructor records one C¹ piece or a finite concatenation.
The complex extension outside the interval is unrestricted. -/
inductive Length : ℍ → ℍ → ℝ → Prop
  | piece {a b : ℝ} (hab : a ≤ b) (f v : ℝ → ℂ)
      (hp : ∀ t ∈ Icc a b, 0 < (f t).im)
      (hd : ∀ t ∈ Icc a b, HasDerivAt f (v t) t)
      (hv : ContinuousOn v (Icc a b)) :
      Length ⟨f a, hp a (left_mem_Icc.mpr hab)⟩ ⟨f b, hp b (right_mem_Icc.mpr hab)⟩
        (∫ t in a..b, ‖v t‖ / (f t).im)
  | join {z u w : ℍ} {l r : ℝ} : Length z u l → Length u w r → Length z w (l+r)

def distance (z w : ℍ) := sInf {l | Length z w l}

def Lift (T : ℍ → ℍ) : Prop :=
  ∃ (F : ℂ → ℂ) (V : ℂ → ℂ → ℂ), (∀ z : ℍ, F z = ↑(T z)) ∧
    (∀ (f : ℝ → ℂ) (v : ℂ) (t : ℝ), 0 < (f t).im → HasDerivAt f v t →
      HasDerivAt (F ∘ f) (V (f t) v) t) ∧
    (∀ z v : ℂ, 0 < z.im → ContinuousAt (Function.uncurry V) (z,v)) ∧
    (∀ z v : ℂ, 0 < z.im → ‖V z v‖ / (F z).im = ‖v‖ / z.im)

lemma transfer {T : ℍ → ℍ} (h : Lift T) {z w l} (p : Length z w l) :
    Length (T z) (T w) l := by
  obtain ⟨F,V,he,hd,hc,hn⟩ := h
  induction p with
  | join _ _ i j => exact .join i j
  | @piece a b hab f v hp df cv =>
    have pos (t) (ht : t ∈ Icc a b) : 0 < (F (f t)).im := by
      rw [show F (f t) = ↑(T ⟨f t,hp t ht⟩) from he ⟨f t,hp t ht⟩]
      exact coe_im_pos _
    have c : ContinuousOn (fun t => V (f t) (v t)) (Icc a b) := fun t ht =>
      (hc _ (v t) (hp t ht)).tendsto.comp
        ((df t ht).continuousAt.continuousWithinAt.prodMk_nhds (cv t ht))
    have q := Length.piece hab (F ∘ f) _ pos (fun t ht => hd f _ t (hp t ht) (df t ht)) c
    have e (t) (ht : t ∈ Icc a b) :
        (⟨(F ∘ f) t,pos t ht⟩ : ℍ) = T ⟨f t,hp t ht⟩ := UpperHalfPlane.ext (he ⟨f t,hp t ht⟩)
    rw [e a (left_mem_Icc.mpr hab), e b (right_mem_Icc.mpr hab)] at q
    convert q using 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun t ht => (hn _ _ (hp t ht)).symm

lemma direct (g : GL (Fin 2) ℝ) (hg : g.val.det = 1) :
    Lift (fun z => g • z) := by
  refine ⟨fun z => ↑(g • ofComplex z), fun z v => v * (1 / denom g z ^ 2),
    fun z => by simp, ?_, ?_, ?_⟩
  · intro f v t hp hf
    have d := (hasStrictDerivAt_smul (g := g) (by rw [hg]; norm_num) ⟨f t,hp⟩).hasDerivAt
    rw [hg, Complex.ofReal_one] at d
    exact d.scomp t hf
  · intro z v hz
    have ne := denom_ne_zero g ⟨z,hz⟩
    change denom g z ≠ 0 at ne
    change ContinuousAt (fun p : ℂ × ℂ => p.2 * (1 / denom g p.1 ^ 2)) (z,v)
    unfold denom at *
    fun_prop (disch := exact pow_ne_zero 2 ne)
  · intro z v hz
    let u : ℍ := ⟨z,hz⟩
    change ‖v * (1 / denom g u ^ 2)‖ / (g • ofComplex ↑u).im = ‖v‖ / u.im
    rw [ofComplex_apply, im_smul_eq_div_normSq, norm_mul, norm_div, norm_pow,
      norm_one, Complex.sq_norm]
    change _ / (|g.val.det| * _ / _) = _
    rw [hg, abs_one, one_mul]
    have hn := normSq_denom_ne_zero g u.im_pos.ne'
    change Complex.normSq (denom g u) ≠ 0 at hn
    field_simp

lemma mirror : Lift (fun z => J • z) := by
  refine ⟨fun z => -conj z, fun _ v => -conj v, fun z => (coe_J_smul z).symm, ?_, ?_, ?_⟩
  · intro f v t _ hf
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf).neg
  · intro z v _
    exact (Complex.conjCLE.continuous.comp continuous_snd).neg.continuousAt
  · intros; simp

def Preserves (T : ℍ → ℍ) :=
  Function.Bijective T ∧ ∀ z w, (∀ l, Length (T z) (T w) l ↔ Length z w l) ∧
    distance (T z) (T w) = distance z w

lemma both (g : GL (Fin 2) ℝ) (h : Lift (fun z => g • z))
    (i : Lift (fun z => g⁻¹ • z)) : Preserves (fun z => g • z) := by
  refine ⟨(MulAction.toPerm g : Equiv.Perm ℍ).bijective, fun z w => ?_⟩
  have e (l) : Length (g • z) (g • w) l ↔ Length z w l :=
    ⟨fun p => by simpa using transfer i p, transfer h⟩
  exact ⟨e, congrArg sInf (Set.ext e)⟩

/-- geo.hyperbolic.half-plane.proof (a), by matching height and velocity factors. -/
theorem invariance (g : SL(2, ℝ)) :
    Preserves (fun z => g • z) ∧ Preserves (fun z => J • z) := by
  constructor
  · apply both (g : GL (Fin 2) ℝ) (direct _ (by simp))
    exact direct _ (by simp)
  · apply both J mirror
    have e : J⁻¹ = J := inv_eq_of_mul_eq_one_right (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two])
    rw [e]
    exact mirror

lemma unitFactor (D : ℂ) (h : D ≠ 0) :
    (1/D^2)/↑‖(1/D^2 : ℂ)‖ = conj D/D := by
  rw [norm_div,norm_one,norm_pow,Complex.sq_norm]
  push_cast
  rw [← Complex.mul_conj]
  field_simp

/-- Unit part of 1/D², acting on a unit tangent vector. -/
def act (g : SL(2, ℝ)) (p : ℍ × ℂ) : ℍ × ℂ :=
  (g • p.1, conj (denom g p.1) / denom g p.1 * p.2)

lemma compose (g h : SL(2, ℝ)) (p : ℍ × ℂ) :
    act (g*h) p = act g (act h p) := by
  have e : denom (g*h : SL(2, ℝ)) p.1 = denom g (h • p.1 : ℍ) * denom h p.1 := by
    change denom ((g : GL (Fin 2) ℝ) * (h : GL (Fin 2) ℝ)) _ = _
    rw [denom_cocycle _ _ p.1.im_pos.ne']
    have a : (↑(h • p.1) : ℂ) = num h p.1 / denom h p.1 :=
      coe_smul_of_det_pos (g := (h : GL (Fin 2) ℝ)) (by simp) _
    rw [a]
  simp only [act, mul_smul,e, map_mul (starRingEnd ℂ)]
  congr 1
  ring

lemma undo (g : SL(2, ℝ)) (p : ℍ × ℂ) : act g⁻¹ (act g p) = p := by
  rw [← compose, inv_mul_cancel]
  simp [act,denom]

lemma unitAct (g : SL(2, ℝ)) (p : ℍ × ℂ) (hp : ‖p.2‖ = 1) :
    ‖(act g p).2‖ = 1 := by
  simp [act,hp,denom_ne_zero]

def rot (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos t,-Real.sin t;Real.sin t,Real.cos t], by
    simp [Matrix.det_fin_two]; nlinarith [Real.sin_sq_add_cos_sq t]⟩

open UpperHalfPlane (I)
lemma atI (g : SL(2, ℝ)) : g • I = I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 :=
  gl_smul_I_eq_I_iff_of_pos (g := (g : GL (Fin 2) ℝ)) (by simp)

lemma turn (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ g : SL(2, ℝ), act g (I,v) = (I,Complex.I) := by
  let w := v / Complex.I
  let t := w.arg / 2
  have hw : ‖w‖ = 1 := by simp [w,hv]
  have e : denom (rot t) I = Complex.exp (t * Complex.I) := by
    change (Real.sin t : ℂ)*Complex.I + Real.cos t = _
    rw [Complex.exp_mul_I]
    simp [add_comm]
  have sq : denom (rot t) I ^ 2 = w := by
    rw [e,pow_two,← Complex.exp_add,show (t : ℂ)*Complex.I+t*Complex.I =
      (w.arg : ℂ)*Complex.I by unfold t; push_cast; ring]
    simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
  have inv : conj (denom (rot t) I) * denom (rot t) I = 1 := by
    rw [e, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  refine ⟨rot t,Prod.ext ((atI _).mpr ⟨rfl,rfl⟩) ?_⟩
  change conj (denom (rot t) I) / denom (rot t) I * v = Complex.I
  have ev : v = denom (rot t) I ^ 2 * Complex.I := by rw [sq]; exact (div_mul_cancel₀ v Complex.I_ne_zero).symm
  rw [ev,div_mul_eq_mul_div,div_eq_iff (denom_ne_zero _ _)]
  linear_combination denom (rot t) I * Complex.I * inv

lemma normalize (p : ℍ × ℂ) (hp : ‖p.2‖ = 1) :
    ∃ g : SL(2, ℝ), act g p = (I,Complex.I) := by
  let h := p.1.toSL2R⁻¹
  have e : (act h p).1 = I := by
    change p.1.toSL2R⁻¹ • p.1 = I
    rw [inv_smul_eq_iff, toSL2R_smul_I]
  obtain ⟨g,hg⟩ := turn _ (unitAct h p hp)
  have pair : act h p = (I,(act h p).2) := Prod.ext e rfl
  exact ⟨g*h,by rw [compose,pair]; exact hg⟩

lemma stabilizer (g : SL(2, ℝ)) (h : act g (I,Complex.I) = (I,Complex.I)) (z : ℍ) :
    g • z = z := by
  obtain ⟨a,b⟩ := (atI g).mp (congrArg Prod.fst h)
  have he : conj (denom g I) / denom g I * Complex.I = Complex.I := congrArg Prod.snd h
  have eq := (div_eq_one_iff_eq (denom_ne_zero g I)).mp
    (mul_right_cancel₀ Complex.I_ne_zero (he.trans (one_mul _).symm))
  have c : g 1 0 = 0 := by
    change conj ((g 1 0 : ℂ)*Complex.I+g 1 1) = (g 1 0 : ℂ)*Complex.I+g 1 1 at eq
    have := congrArg Complex.im eq
    simp at this
    linarith
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  apply (div_eq_iff (show ((algebraMap ℝ ℝ (g 1 0) : ℂ)*z+algebraMap ℝ ℝ (g 1 1)) ≠ 0
    from denom_ne_zero g z)).mpr
  simp [a,b,c,mul_comm]

/-- geo.hyperbolic.half-plane.proof (b). Uniqueness is as a map, modulo matrix sign. -/
theorem frames (p q : ℍ × ℂ) (hp : ‖p.2‖ = 1) (hq : ‖q.2‖ = 1) :
    ∃! F : ℍ → ℍ, ∃ g : SL(2, ℝ), F = (fun z => g • z) ∧ act g p = q := by
  obtain ⟨a,ha⟩ := normalize p hp
  obtain ⟨b,hb⟩ := normalize q hq
  refine ⟨fun z => (b⁻¹*a) • z, ⟨b⁻¹*a,rfl,?_⟩,?_⟩
  · rw [compose,ha,← hb,undo]
  rintro _ ⟨g,rfl,hg⟩
  have fix : act (b*(g*a⁻¹)) (I,Complex.I) = (I,Complex.I) := by
    rw [compose,compose,← ha,undo,hg,hb,ha]
  funext z
  have e := stabilizer _ fix (a • z)
  rw [mul_smul,mul_smul,inv_smul_smul] at e
  rw [mul_smul,eq_inv_smul_iff]
  exact e

