import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.RotationReflections
noncomputable section

def I : ℍ := ⟨0,1,0,0⟩
def J : ℍ := ⟨0,0,1,0⟩
def K : ℍ := ⟨0,0,0,1⟩

def turn (n : ℍ) (t : ℝ) : ℍ := cos t • (1 : ℍ) + sin t • n
def act (q v : ℍ) := q * v * star q

lemma compose (p q v : ℍ) : act (p*q) v = act p (act q v) := by
  simp [act, star_mul, mul_assoc]

lemma unitSq (q : ℍ) : ‖q‖ = 1 ↔ normSq q = 1 := by
  rw [normSq_eq_norm_mul_self]
  constructor
  · intro h; rw [h, one_mul]
  · intro h; nlinarith [norm_nonneg q]

def Axis (n : ℍ) := n.re = 0 ∧ ‖n‖ = 1

lemma sides {q : ℍ} (h : ‖q‖ = 1) : star q * q = 1 ∧ q * star q = 1 := by
  rw [star_mul_self, self_mul_star, (unitSq q).mp h]; simp

lemma negative (q v : ℍ) : act (-q) v = act q v := by simp [act]

lemma undo {q : ℍ} (h : ‖q‖ = 1) (v : ℍ) : act (star q) (act q v) = v := by
  rw [← compose, (sides h).1]; simp [act]

lemma commute {q v : ℍ} (h : ‖q‖ = 1) : act q v = v ↔ q*v = v*q := by
  constructor
  · intro e
    calc
      q*v = act q v * q := by rw [act, mul_assoc (q*v), (sides h).1, mul_one]
      _ = v*q := by rw [e]
  · intro e; rw [act, e, mul_assoc, (sides h).2, mul_one]

lemma circle {x y : ℝ} (h : x^2+y^2 = 1) : ∃ t, cos t = x ∧ sin t = y := by
  let z : ℂ := ⟨x,y⟩
  have u : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, h]
  refine ⟨z.arg, ?_, ?_⟩
  · simpa [u, z] using (show cos z.arg = x from by
      simpa only [u, one_mul] using Complex.norm_mul_cos_arg z)
  · simpa only [u, one_mul] using Complex.norm_mul_sin_arg z

lemma turnUnit {n : ℍ} (hn : Axis n) (t : ℝ) : ‖turn n t‖ = 1 := by
  have h := (unitSq n).mp hn.2
  rw [normSq_def', hn.1] at h
  rw [unitSq, normSq_def']
  simp [turn, hn.1]
  linear_combination sin t ^ 2 * h + sin_sq_add_cos_sq t
lemma polar {q : ℍ} (h : ‖q‖ = 1) : ∃ n t, Axis n ∧ q = turn n t := by
  have e : q.re^2 + ‖q.im‖^2 = 1 := by
    rw [sq ‖_‖,← normSq_eq_norm_mul_self,normSq_def']
    rw [unitSq,normSq_def'] at h
    simpa [add_assoc] using h
  obtain ⟨t,a,b⟩ := circle e
  have split : q = q.re • (1 : ℍ) + q.im := by ext <;> simp
  by_cases z : q.im = 0
  · refine ⟨I,t,⟨rfl,by rw [unitSq,normSq_def']; norm_num [I]⟩,?_⟩
    rw [turn,a,b,z,norm_zero,zero_smul]; rwa [z] at split
  · refine ⟨‖q.im‖⁻¹ • q.im,t,⟨by simp,?_⟩,?_⟩
    · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]
    · rw [turn,a,b,smul_inv_smul₀ (norm_ne_zero_iff.mpr z)]; exact split

lemma minusOne {n : ℍ} (hn : Axis n) : n*n = -1 := by
  have e := (sides hn.2).2
  rw [star_eq_neg.mpr hn.1,mul_neg] at e
  exact neg_eq_iff_eq_neg.mp e

-- On pure vectors, (n*v).re is minus the dot product and (n*v).im the cross product.
def Perp (n v : ℍ) := v.re = 0 ∧ (n*v).re = 0

lemma anti {n v : ℍ} (hn : Axis n) (hv : Perp n v) : v*n = -(n*v) := by
  have e := star_eq_neg.mpr hv.2
  rwa [star_mul,star_eq_neg.mpr hn.1,star_eq_neg.mpr hv.1,neg_mul_neg] at e

lemma quarter {n v : ℍ} (hn : Axis n) (hv : Perp n v) :
    Perp n (n*v) ∧ (v*(n*v)).re = 0 ∧ ‖n*v‖ = ‖v‖ := by
  refine ⟨⟨hv.2,by rw [← mul_assoc,minusOne hn,neg_one_mul]; simp [hv.1]⟩,?_,
    by rw [norm_mul,hn.2,one_mul]⟩
  apply star_eq_neg.mp
  rw [star_mul,star_eq_neg.mpr hv.2,star_eq_neg.mpr hv.1,neg_mul_neg,
    ← mul_assoc v n v,anti hn hv,neg_mul,neg_neg]

def Rotates (f : ℍ → ℍ) (n : ℍ) (θ : ℝ) :=
  f n = n ∧ ∀ v, Perp n v → f v = cos θ • v + sin θ • (n*v)
lemma mapsAxis {q v : ℍ} (hq : ‖q‖ = 1) (hv : Axis v) : Axis (act q v) := by
  constructor
  · apply star_eq_neg.mp
    simp [act,star_mul,star_eq_neg.mpr hv.1,mul_assoc]
  · rw [act,norm_mul,norm_mul,Quaternion.norm_star,hq,hv.2,one_mul,one_mul]
lemma moveI {u : ℍ} (hu : Axis u) : ∃ q : ℍ, ‖q‖ = 1 ∧ act q I = u := by
  -- Construct the required rotation, including the antipodal case.
  by_cases h : u + I = 0
  · refine ⟨J, by rw [unitSq,normSq_def']; norm_num [J], ?_⟩
    rw [eq_neg_of_add_eq_zero_left h]
    ext <;> norm_num [act,I,J]
  let q := ‖u+I‖⁻¹ • (u+I)
  have hq : ‖q‖ = 1 := by
    unfold q; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have uu : u*u = -1 := by
    have e := (sides hu.2).2
    rw [star_eq_neg.mpr hu.1,mul_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  have ii : I*I = -1 := by ext <;> norm_num [I]
  have e : q*I = u*q := by
    unfold q; rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,uu,ii,add_comm (u*I)]
  exact ⟨q,hq,by rw [act,e,mul_assoc,(sides hq).2,mul_one]⟩
lemma normal {n : ℍ} (hn : Axis n) : ∃ a, Axis a ∧ Perp n a := by
  obtain ⟨q,hq,rfl⟩ := moveI hn
  have hj : Axis J := ⟨rfl,by rw [unitSq,normSq_def']; norm_num [J]⟩
  have e : act q I * act q J = act q (I*J) := by
    simp only [act,mul_assoc]
    rw [← mul_assoc (star q) q,(sides hq).1,one_mul]
  have h := mapsAxis hq hj
  exact ⟨_,h,h.1,by rw [e]; exact (mapsAxis hq (v := I*J)
    ⟨by norm_num [I,J],by rw [unitSq,normSq_def']; norm_num [I,J]⟩).1⟩
def mirror (a v : ℍ) := a*v*a

lemma reflect {a : ℍ} (ha : Axis a) :
    mirror a a = -a ∧ ∀ v, Perp a v → mirror a v = v := by
  constructor
  · rw [mirror,minusOne ha,neg_one_mul]
  · intro v hv
    rw [mirror,mul_assoc,anti ha hv,mul_neg,← mul_assoc,minusOne ha,neg_one_mul,neg_neg]

lemma pair {a b : ℍ} (ha : Axis a) (hb : Axis b) (v : ℍ) :
    act (b*a) v = mirror b (mirror a v) := by
  simp only [act,mirror,star_mul,star_eq_neg.mpr ha.1,star_eq_neg.mpr hb.1,
    neg_mul_neg,mul_assoc]

def second (n a : ℍ) (t : ℝ) := cos t • a + sin t • (n*a)

lemma mirrors {n a : ℍ} (hn : Axis n) (ha : Axis a) (h : Perp n a) (t : ℝ) :
    Axis (second n a t) ∧ second n a t * a = -turn n t ∧
    Rotates (fun v => mirror (second n a t) (mirror a v)) n (2*t) := by
  let b := second n a t
  have B : Axis b := by
    constructor
    · simp [-re_mul,b,second,ha.1,h.2]
    · have e : b = turn n t * a := by simp [b,second,turn,add_mul]
      rw [e,norm_mul,turnUnit hn,ha.2,one_mul]
  have ba : b*a = -turn n t := by
    simp [-re_mul,b,second,turn,add_mul,mul_assoc,minusOne ha,add_comm]
  have ab : a*b = -(cos t • (1:ℍ)) + sin t • n := by
    have e := congrArg star ba
    simpa [star_mul,star_eq_neg.mpr ha.1,star_eq_neg.mpr B.1,turn,
      star_eq_neg.mpr hn.1,add_comm] using e
  refine ⟨B,ba,?_,?_⟩
  · have na : Perp a n := ⟨hn.1,by rw [anti hn h]; simp [-re_mul,h.2]⟩
    have nb : Perp b n := by
      refine ⟨hn.1,?_⟩
      have bn : b*n = -(n*b) := by
        apply anti hn
        exact ⟨B.1,by simp [-re_mul,b,second,mul_add,h.2, (quarter hn h).1.2]⟩
      rw [bn]; simp [-re_mul,b,second,mul_add,h.2,(quarter hn h).1.2]
    exact ((congrArg (mirror b) ((reflect ha).2 _ na)).trans ((reflect B).2 _ nb))
  · intro v hv
    change mirror b (mirror a v) = _
    have expand : mirror b (mirror a v) = (b*a)*v*(a*b) := by simp [mirror,mul_assoc]
    have nvn : n*v*n = v := (reflect hn).2 v hv
    rw [expand,ba,ab]
    simp only [turn,neg_add,add_mul,mul_add,neg_mul,mul_neg,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,nvn,anti hn hv,cos_two_mul',sin_two_mul,smul_neg]
    module

lemma plane {n : ℍ} (hn : Axis n) (t : ℝ) : Rotates (act (turn n t)) n (2*t) := by
  obtain ⟨a,ha,h⟩ := normal hn
  obtain ⟨hb,e,rot⟩ := mirrors hn ha h t
  have f : act (turn n t) = fun v => mirror (second n a t) (mirror a v) := by
    funext v; rw [← pair ha hb,e,negative]
  rw [f]; exact rot

lemma central {r : ℍ} (hr : ‖r‖ = 1) (e : ∀ v : ℍ, v.re = 0 → act r v = v) :
    r = 1 ∨ r = -1 := by
  obtain ⟨n,t,hn,rfl⟩ := polar hr
  obtain ⟨a,ha,h⟩ := normal hn
  have f := (plane hn t).2 a h
  rw [e a ha.1] at f
  have c := congrArg (fun x : ℍ => (x * star a).re) f
  simp only [add_mul,smul_mul_assoc,mul_assoc,(sides ha.2).2,mul_one] at c
  simp [hn.1] at c
  have z : sin t = 0 := by nlinarith [cos_two_mul' t,sin_sq_add_cos_sq t]
  have d : cos t = 1 ∨ cos t = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq; nlinarith [sin_sq_add_cos_sq t]
  rcases d with d|d <;> simp [turn,z,d]
lemma signs {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (∀ v : ℍ, v.re = 0 → act p v = act q v) ↔ p = q ∨ p = -q := by
  constructor
  · intro e
    have u : ‖star q * p‖ = 1 := by rw [norm_mul, Quaternion.norm_star, hp,hq,one_mul]
    have f : ∀ v : ℍ, v.re = 0 → act (star q * p) v = v := by
      intro v hv; rw [compose, e v hv, undo hq]
    have back : q * (star q * p) = p := by rw [← mul_assoc, (sides hq).2, one_mul]
    rcases central u f with a|a
    · left; rw [← back,a,mul_one]
    · right; rw [← back,a,mul_neg,mul_one]
  · rintro (rfl|rfl) v _ <;> simp [negative]
/-- geo.quaternions.rotation.proof-by-reflections. Rotations specified by the positive action on the axis and its normal plane. -/
theorem rotation :
    (∀ n, Axis n → ∀ θ : ℝ, ‖turn n (θ/2)‖ = 1 ∧ Rotates (act (turn n (θ/2))) n θ) ∧
    (∀ q : ℍ, ‖q‖ = 1 → ∃ n θ, Axis n ∧ Rotates (act q) n θ) ∧
    (∀ p q v, act (p*q) v = act p (act q v)) ∧
    ∀ p q : ℍ, ‖p‖ = 1 → ‖q‖ = 1 →
      ((∀ v : ℍ, v.re = 0 → act p v = act q v) ↔ p = q ∨ p = -q) := by
  refine ⟨?_,?_,compose,fun _ _ hp hq => signs hp hq⟩
  · intro n hn θ
    exact ⟨turnUnit hn _,by
      have e := plane hn (θ/2)
      rw [show 2*(θ/2) = θ by ring] at e
      exact e⟩
  · intro q hq
    obtain ⟨n,t,hn,rfl⟩ := polar hq
    exact ⟨n,2*t,hn,plane hn t⟩


abbrev U := {q : ℍ // ‖q‖ = 1}
abbrev V := {v : ℍ // v.re = 0}
def action (q : U) (v : V) : ℍ := act q v

-- An axis-angle rotation on all pure vectors, splitting off the axial component.
def rotate (n : ℍ) (θ : ℝ) (v : V) : ℍ :=
  let a := -(n*v.val).re
  let w := v.val - a • n
  a • n + (cos θ • w + sin θ • (n*w))

def rotations := {f : V → ℍ | ∃ n θ, Axis n ∧ f = rotate n θ}

lemma identify (q n : ℍ) (θ : ℝ) (hn : Axis n) (h : Rotates (act q) n θ) (v : V) :
    act q v = rotate n θ v := by
  let a := -(n*v.val).re
  let w := v.val - a • n
  have hw : Perp n w := by
    constructor
    · simp [w,v.property,hn.1]
    · unfold w; rw [mul_sub,mul_smul_comm,minusOne hn]
      simp [-re_mul,a]
  have e : act q v = a • act q n + act q w := by
    simp [act,w,mul_sub,sub_mul]
  rw [e,h.1,h.2 w hw]; rfl

def quotientAction : Quotient (Setoid.ker action) → (V → ℍ) :=
  Quotient.lift action (fun _ _ h => h)

/-- geo.quaternions.rotation.proof-by-reflections. The sign quotient parametrizes precisely the axis-angle maps. -/
theorem quotient :
    (∀ p q : U, (Setoid.ker action).r p q ↔ p.val = q.val ∨ p.val = -q.val) ∧
    Function.Injective quotientAction ∧ Set.range quotientAction = rotations := by
  constructor
  · intro p q
    rw [← signs p.property q.property]
    change action p = action q ↔ _
    exact ⟨fun h v hv => congrFun h ⟨v,hv⟩,fun h => funext fun v => h _ v.property⟩
  constructor
  · intro p q
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact fun e => Quotient.sound e
  ext f
  constructor
  · rintro ⟨p,rfl⟩
    induction p using Quotient.inductionOn with
    | _ q =>
      obtain ⟨n,θ,hn,h⟩ := rotation.2.1 q q.property
      exact ⟨n,θ,hn,funext (identify q n θ hn h)⟩
  · rintro ⟨n,θ,hn,rfl⟩
    obtain ⟨u,h⟩ := rotation.1 n hn θ
    exact ⟨Quotient.mk _ ⟨_,u⟩,funext (identify _ n θ hn h)⟩

end
end Arche.Lessons.Quaternions.RotationReflections