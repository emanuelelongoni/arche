import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.Hopf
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
lemma fiber {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    act p I = act q I ↔ ∃ t, p = q * turn I t := by
  constructor
  · intro h
    let r := star q * p
    have hr : ‖r‖ = 1 := by unfold r; rw [norm_mul,Quaternion.norm_star,hp,hq,one_mul]
    have fixed : act r I = I := by unfold r; rw [compose,h,undo hq]
    have c := (commute hr).mp fixed
    have y := congrArg (fun x : ℍ => x.imK) c
    have z := congrArg (fun x : ℍ => x.imJ) c
    simp [I] at y z
    have Y : r.imJ = 0 := by linarith
    have Z : r.imK = 0 := by linarith
    rw [unitSq,normSq_def',Y,Z] at hr
    obtain ⟨t,a,b⟩ := circle (x := r.re) (y := r.imI) (by simpa using hr)
    have rep : turn I t = r := by ext <;> simp [turn,I,a,b,Y,Z]
    exact ⟨t,by rw [rep]; unfold r; rw [← mul_assoc,(sides hq).2,one_mul]⟩
  · rintro ⟨t,rfl⟩
    have hi : Axis I := ⟨rfl,by rw [unitSq,normSq_def']; norm_num [I]⟩
    have fixed := (commute (turnUnit hi t) (v := I)).mpr (by
      simp [turn,add_mul,mul_add ])
    rw [compose,fixed]

lemma mapsAxis {q v : ℍ} (hq : ‖q‖ = 1) (hv : Axis v) : Axis (act q v) := by
  constructor
  · apply star_eq_neg.mp
    simp [act,star_mul,star_eq_neg.mpr hv.1,mul_assoc]
  · rw [act,norm_mul,norm_mul,Quaternion.norm_star,hq,hv.2,one_mul,one_mul]

def plane (q p : ℍ) := ∃ a b : ℝ, p = a • q + b • (q*I)

/-- geo.quaternions.hopf.proof. The image, fibres and their two-dimensional planes. -/
theorem hopf :
    (∀ q : ℍ, ‖q‖ = 1 → Axis (act q I)) ∧
    (∀ u, Axis u → ∃ q, ‖q‖ = 1 ∧ act q I = u) ∧
    ∀ q : ℍ, ‖q‖ = 1 →
      (∀ a b : ℝ, a • q + b • (q*I) = 0 → a = 0 ∧ b = 0) ∧
      ∀ p : ℍ, (‖p‖ = 1 ∧ act p I = act q I ↔ ∃ t, p = q * turn I t) ∧
        ((∃ t, p = q * turn I t) ↔ ‖p‖ = 1 ∧ plane q p) := by
  refine ⟨fun _ h => mapsAxis h ⟨rfl,by rw [unitSq,normSq_def']; norm_num [I]⟩, fun _ h => moveI h, ?_⟩
  intro q hq
  have hi : Axis I := ⟨rfl,by rw [unitSq,normSq_def']; norm_num [I]⟩
  have expand (a b : ℝ) : q * (a • (1:ℍ) + b • I) = a • q + b • (q*I) := by
    simp [mul_add]
  have length (t) : ‖q * turn I t‖ = 1 := by rw [norm_mul,hq,turnUnit hi,one_mul]
  constructor
  · intro a b e
    rw [← expand,mul_eq_zero] at e
    have z := e.resolve_left (norm_ne_zero_iff.mp (by rw [hq]; norm_num))
    constructor
    · simpa [I] using congrArg (fun x : ℍ => x.re) z
    · simpa [I] using congrArg (fun x : ℍ => x.imI) z
  intro p
  refine ⟨⟨fun h => (fiber h.1 hq).mp h.2, ?_⟩, ⟨?_,?_⟩⟩
  · rintro ⟨t,rfl⟩; exact ⟨length t,(fiber (length t) hq).mpr ⟨t,rfl⟩⟩
  · rintro ⟨t,rfl⟩; exact ⟨length t, cos t,sin t,expand _ _⟩
  · rintro ⟨hp,a,b,rfl⟩
    rw [← expand,norm_mul,hq,one_mul,unitSq,normSq_def'] at hp
    obtain ⟨t,x,y⟩ := circle (x := a) (y := b) (by simpa [I] using hp)
    exact ⟨t,by rw [turn,x,y,expand]⟩

end
end Arche.Lessons.Quaternions.Hopf