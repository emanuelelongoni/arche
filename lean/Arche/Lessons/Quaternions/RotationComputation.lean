import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.RotationComputation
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
lemma double (n : ℍ) (hn : Axis n) (t : ℝ) :
    turn n t * turn n t = turn n (2*t) := by
  simp only [turn,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    minusOne hn,cos_two_mul',sin_two_mul,smul_neg]
  module

lemma plane {n : ℍ} (hn : Axis n) (t : ℝ) : Rotates (act (turn n t)) n (2*t) := by
  constructor
  · apply (commute (turnUnit hn t)).mpr
    simp [turn,add_mul,mul_add]
  · intro v hv
    have swap : v * star (turn n t) = turn n t * v := by
      simp [turn,star_eq_neg.mpr hn.1,mul_add,add_mul,anti hn hv]
    rw [act,mul_assoc,swap,← mul_assoc,double n hn]
    simp [turn,add_mul]
lemma central {r : ℍ} (h : ‖r‖ = 1) (e : ∀ v : ℍ, v.re = 0 → act r v = v) :
    r = 1 ∨ r = -1 := by
  have a := (commute h).mp (e I rfl)
  have b := (commute h).mp (e J rfl)
  have y := congrArg (fun x : ℍ => x.imK) a
  have z := congrArg (fun x : ℍ => x.imJ) a
  have x := congrArg (fun x : ℍ => x.imK) b
  simp [I,J] at x y z
  have X : r.imI = 0 := by linarith
  have Y : r.imJ = 0 := by linarith
  have Z : r.imK = 0 := by linarith
  rw [unitSq, normSq_def', X,Y,Z] at h
  have d : r.re = 1 ∨ r.re = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq; nlinarith
  rcases d with d|d
  · left; ext <;> simp [X,Y,Z,d]
  · right; ext <;> simp [X,Y,Z,d]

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
/-- geo.quaternions.rotation.proof-by-computation. Rotations specified by the positive action on the axis and its normal plane. -/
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

/-- geo.quaternions.rotation.proof-by-computation. The sign quotient parametrizes precisely the axis-angle maps. -/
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
end Arche.Lessons.Quaternions.RotationComputation