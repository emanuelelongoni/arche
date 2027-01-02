import Arche.Lessons.Astra.NtPlacesNumbers2.Shared

/-! If the prime divisors have distinct prime norms, a cube norm forces a cube ideal. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.IdealCube

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open Ideal
variable {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}

def regular (I : Ideal (𝓞 K)) : Prop := ∀ P : Ideal (𝓞 K), Prime P → P ∣ I →
  (absNorm P).Prime ∧ ∀ Q : Ideal (𝓞 K), Prime Q → Q ∣ I → absNorm Q = absNorm P → Q = P

theorem sub (h : regular I) (d : J ∣ I) : regular J := by
  intro P hp u
  obtain ⟨p,uniq⟩ := h P hp (u.trans d)
  exact ⟨p,fun Q hq v => uniq Q hq (v.trans d)⟩

theorem find {p : ℕ} (hp : p.Prime) (reg : regular I) (nz : absNorm I ≠ 0)
    (dvd : p ∣ absNorm I) : ∃ P : Ideal (𝓞 K), Prime P ∧ P ∣ I ∧ absNorm P = p := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd (map_zero absNorm) nz
  | h₂ I hi =>
    rw [absNorm_eq_one_iff.mpr (Ideal.isUnit_iff.mp hi)] at dvd
    exact absurd dvd hp.not_dvd_one
  | h₃ I P _ hP ih =>
    rw [map_mul] at nz dvd
    rcases hp.dvd_mul.mp dvd with a|b
    · have h := (reg P hP (dvd_mul_right _ _)).1
      exact ⟨P,hP,dvd_mul_right _ _,((Nat.dvd_prime h).mp a |>.resolve_left hp.ne_one).symm⟩
    · obtain ⟨Q,hq,d,e⟩ := ih (sub reg (dvd_mul_left _ _)) (right_ne_zero_of_mul nz) b
      exact ⟨Q,hq,d.trans (dvd_mul_left _ _),e⟩

theorem divide {P : Ideal (𝓞 K)} {p n : ℕ} (reg : regular I)
    (hp : p.Prime) (prime : Prime P) (d : P ∣ I) (norm : absNorm P = p)
    (small : J ∣ I) (pos : n ≠ 0) (e : absNorm J = p*n) :
    ∃ B, J = P*B ∧ absNorm B = n := by
  obtain ⟨Q,hq,q,h⟩ := find hp (sub reg small) (e.symm ▸ mul_ne_zero hp.ne_zero pos)
    (e.symm ▸ dvd_mul_right _ _)
  have := (reg P prime d).2 Q hq (q.trans small) (h.trans norm.symm)
  subst Q
  obtain ⟨B,rfl⟩ := q
  rw [map_mul,norm] at e
  exact ⟨B,rfl,Nat.eq_of_mul_eq_mul_left hp.pos e⟩

theorem cube (reg : regular I) {n : ℕ} (pos : n ≠ 0) (e : absNorm I = n^3) :
    ∃ J : Ideal (𝓞 K), I = J^3 := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases one : n = 1
    · rw [one,one_pow] at e
      exact ⟨1,by rw [one_pow,Ideal.one_eq_top]; exact absNorm_eq_one_iff.mp e⟩
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd one
    have kn := right_ne_zero_of_mul pos
    have kp : k < p*k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero kn) hp.one_lt
    rw [mul_pow,show p^3 * k^3 = p*(p*(p*k^3)) by ring] at e
    have nz : absNorm I ≠ 0 := by rw [e]; have := hp.pos; positivity
    obtain ⟨P,prime,d,norm⟩ := find hp reg nz (by rw [e]; exact dvd_mul_right _ _)
    have h := hp.pos
    obtain ⟨A,u,a⟩ := divide reg hp prime d norm dvd_rfl (by positivity) e
    have l : A ∣ I := u.symm ▸ dvd_mul_left _ _
    obtain ⟨B,v,b⟩ := divide reg hp prime d norm l (by positivity) a
    have ll : B ∣ I := dvd_trans (show B ∣ A by rw [v]; exact dvd_mul_left _ _) l
    obtain ⟨C,w,c⟩ := divide reg hp prime d norm ll (by positivity) b
    have incl : C ∣ I := dvd_trans (show C ∣ B by rw [w]; exact dvd_mul_left _ _) ll
    obtain ⟨D,r⟩ := ih _ kp (sub reg incl) kn c
    exact ⟨P*D,by rw [u,v,w,r]; ring⟩

end Arche.Lessons.Astra.NtPlacesNumbers2.IdealCube
