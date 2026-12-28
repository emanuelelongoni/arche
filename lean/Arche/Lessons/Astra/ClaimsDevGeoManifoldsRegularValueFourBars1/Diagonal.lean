import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Diagonal
open Shared
noncomputable section
def liftPoint (e f t x : ℝ) : ℂ := ⟨(f^2-e^2-t)/(2*e),x/(2*e)⟩

lemma lift_spec {e f t x : ℝ} (he : e ≠ 0) (hf : 0 < f)
    (h : x^2 = (t-(f-e)^2)*((f+e)^2-t)) :
    ‖liftPoint e f t x‖^2 = t ∧ ‖liftPoint e f t x + e‖ = f ∧
      2*e*(liftPoint e f t x).im = x := by
  rw [← sq_eq_sq₀ (norm_nonneg (_ + _)) hf.le]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,liftPoint,add_zero]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linear_combination h

lemma project_spec {e f t : ℝ} {p : ℂ} (he : e ≠ 0) (ht : ‖p‖^2 = t)
    (hf : ‖p+e‖ = f) :
    (2*e*p.im)^2 = (t-(f-e)^2)*((f+e)^2-t) ∧ liftPoint e f t (2*e*p.im) = p := by
  have h := congrArg (fun x : ℝ => x^2) hf
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero] at h ht
  have g : f^2-e^2-t = 2*e*p.re := by linarith
  constructor
  · have k : (t-(f-e)^2)*((f+e)^2-t) = 4*e^2*t - (f^2-e^2-t)^2 := by ring
    rw [k,g,← ht]; ring
  · unfold liftPoint
    rw [g]
    apply Complex.ext <;> dsimp only <;> field_simp

variable {a b c d : ℝ}
def P (a d : ℝ) (z : Circle × Circle) := (a:ℂ)*z.1.val-d
def Q (a d : ℝ) (z : Circle × Circle) := -P a d z / z.2.val
def encode (a c d : ℝ) (z : Circle × Circle) : ℝ × ℝ × ℝ :=
  (‖P a d z‖^2,2*d*(P a d z).im,2*c*(Q a d z).im)

lemma distQ (z : Circle × Circle) :
    ‖Q a d z + c‖ = ‖(a:ℂ)*z.1.val-(d+(c:ℂ)*z.2.val)‖ := by
  have h := Circle.coe_ne_zero z.2
  rw [show Q a d z + c = -((a:ℂ)*z.1.val-(d+(c:ℂ)*z.2.val))/z.2.val by
    unfold Q P; field_simp; ring]
  simp only [norm_div,norm_neg,Circle.norm_coe,div_one]

lemma specs (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (z : Circle × Circle)
    (hz : z ∈ Positions a b c d) :
    encode a c d z ∈ Model ((a-d)^2) ((a+d)^2) ((b-c)^2) ((b+c)^2) ∧
    liftPoint d a (encode a c d z).1 (encode a c d z).2.1 = P a d z ∧
    liftPoint c b (encode a c d z).1 (encode a c d z).2.2 = Q a d z := by
  have x := project_spec hd.ne' (p := P a d z) rfl
    (show ‖P a d z + d‖ = a by simp [P,abs_of_pos ha])
  have y := project_spec hc.ne' (p := Q a d z)
    (show ‖Q a d z‖^2 = ‖P a d z‖^2 by simp [Q]) ((distQ z).trans (show _ = b from hz))
  exact ⟨⟨x.1,y.1⟩,x.2,y.2⟩


lemma nz (hc : 0 < c) (hd : 0 < d) (ns : ¬ Signed a b c d) {p q : ℂ}
    (hp : ‖p+d‖ = a) (hq : ‖q+c‖ = b) (hn : ‖q‖ = ‖p‖) : p ≠ 0 := by
  rintro rfl
  have hq0 : q = 0 := norm_eq_zero.mp (hn.trans norm_zero)
  simp [hq0, abs_of_pos hc,abs_of_pos hd] at hp hq
  exact ns ⟨1,1,-1,Or.inl rfl,Or.inl rfl,Or.inr rfl,by linarith⟩

theorem correspondence (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ns : ¬ Signed a b c d) :
    Nonempty (↥(Positions a b c d) ≃ₜ ↥(Model ((a-d)^2) ((a+d)^2) ((b-c)^2) ((b+c)^2))) := by
  let f : Positions a b c d → Model ((a-d)^2) ((a+d)^2) ((b-c)^2) ((b+c)^2) :=
    fun z => ⟨encode a c d z.val,(specs ha hc hd _ z.property).1⟩
  have inj : Function.Injective f := by
    intro z w e
    have eq := congrArg Subtype.val e
    change encode a c d z.val = encode a c d w.val at eq
    obtain ⟨_,xz,yz⟩ := specs ha hc hd _ z.property
    obtain ⟨_,xw,yw⟩ := specs ha hc hd _ w.property
    rw [eq,xw] at xz
    rw [eq,yw] at yz
    have hp : P a d z.val ≠ 0 := nz hc hd ns
      (by simp [P,abs_of_pos ha]) ((distQ z.val).trans (show _ = b from z.property)) (by simp [Q])
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · unfold P at xz
      exact (mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a:ℂ) ≠ 0) (sub_left_inj.mp xz)).symm
    · unfold Q at yz
      rw [xz] at yz
      rw [div_eq_mul_inv,div_eq_mul_inv] at yz
      exact inv_injective (mul_left_cancel₀ (neg_ne_zero.mpr hp) yz.symm)
  have sur : Function.Surjective f := by
    rintro ⟨⟨t,x,y⟩,hx,hy⟩
    let p := liftPoint d a t x
    let q := liftPoint c b t y
    obtain ⟨pt,pa,px⟩ := lift_spec hd.ne' ha (t := t) (x := x) hx
    obtain ⟨qt,qb,qy⟩ := lift_spec hc.ne' hb (t := t) (x := y) hy
    have hn : ‖q‖ = ‖p‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (qt.trans pt.symm)
    have hp : p ≠ 0 := nz hc hd ns pa qb hn
    have hq : q ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hp)
    let z : Circle := ⟨(p+d)/a,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,pa,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_self ha.ne'])⟩
    let w : Circle := ⟨-p/q,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,norm_neg,hn,div_self (norm_ne_zero_iff.mpr hp)])⟩
    have ez : P a d (z,w) = p := by
      change (a:ℂ)*((p+d)/a)-d = p
      field_simp
      ring
    have ew : Q a d (z,w) = q := by
      unfold Q
      rw [ez]
      change -p/(-p/q) = q
      field_simp
    have mem : (z,w) ∈ Positions a b c d := by
      change ‖q+c‖ = b at qb
      rw [← ew,distQ] at qb
      exact qb
    refine ⟨⟨(z,w),mem⟩,Subtype.ext ?_⟩
    change encode a c d (z,w) = (t,x,y)
    unfold encode
    rw [ez,ew,pt,px,qy]
  have closed : IsClosed (Positions a b c d) := isClosed_eq (by fun_prop) continuous_const
  let := isCompact_iff_compactSpace.mp closed.isCompact
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    unfold encode Q P
    fun_prop (disch := intro z; exact Circle.coe_ne_zero _)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,sur⟩) cf⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Diagonal
