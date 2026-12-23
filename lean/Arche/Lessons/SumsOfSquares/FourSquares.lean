import Mathlib

namespace Arche.Lessons.SumsOfSquares.FourSquares

open Matrix ComplexConjugate
set_option maxHeartbeats 600000

private noncomputable def H (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a,b;-conj b,conj a]

private lemma detH (a b : ℂ) :
    (H a b).det = ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) := by
  simp [H,det_fin_two,Complex.normSq_eq_conj_mul_self]
  ring

private lemma product (a b c d : ℂ) :
    H a b * H c d = H (a*c-b*conj d) (a*d+b*conj c) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [H,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private lemma norms (a b c d : ℂ) :
    (Complex.normSq a + Complex.normSq b)*(Complex.normSq c + Complex.normSq d) =
    Complex.normSq (a*c-b*conj d) + Complex.normSq (a*d+b*conj c) := by
  have h := Matrix.det_mul (H a b) (H c d)
  rw [product,detH,detH,detH,← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h.symm

/-- nt.squares.euler-four.proof -/
theorem euler (a b c d u v w t : ℤ) :
    (a^2+b^2+c^2+d^2)*(u^2+v^2+w^2+t^2) =
    (a*u-b*v-c*w-d*t)^2+(a*v+b*u+c*t-d*w)^2+
    (a*w-b*t+c*u+d*v)^2+(a*t+b*w-c*v+d*u)^2 := by
  have h := norms ⟨a,b⟩ ⟨c,d⟩ ⟨u,v⟩ ⟨w,t⟩
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im] at h
  apply Int.cast_injective (α := ℝ)
  push_cast
  linear_combination h

def Four (n : ℤ) := ∃ a b c d : ℤ, n = a^2+b^2+c^2+d^2

private lemma reduction (pr : ∀ p : ℕ, p.Prime → p%2 = 1 → Four p) (n : ℕ) :
    Four n := by
  induction n using Nat.recOnMul with
  | zero => exact ⟨0,0,0,0,by norm_num⟩
  | one => exact ⟨1,0,0,0,by norm_num⟩
  | prime p hp =>
    rcases hp.eq_two_or_odd with rfl|h
    · exact ⟨1,1,0,0,by norm_num⟩
    exact pr p hp h
  | mul m n hm hn =>
    obtain ⟨a,b,c,d,h⟩ := hm
    obtain ⟨u,v,w,t,g⟩ := hn
    rw [Nat.cast_mul,h,g]
    exact ⟨_,_,_,_,euler a b c d u v w t⟩

private lemma centered {m : ℕ} (odd : m%2 = 1) (x : ZMod m) :
    4*x.valMinAbs^2 < (m:ℤ)^2 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨lo,hi⟩ := ((x.valMinAbs_spec _).mp rfl).2
  have lt : x.valMinAbs*2 < (m:ℤ) := by omega
  nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr lo)]

private lemma initial (p : ℕ) (hp : p.Prime) (odd : p%2 = 1) :
    ∃ m : ℕ, 0 < m ∧ m < p ∧ Four ((m:ℤ)*p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,h⟩ := ZMod.sq_add_sq p (-1)
  have div : (p:ℤ) ∣ x.valMinAbs^2+y.valMinAbs^2+1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [h]
  obtain ⟨m,hm⟩ := div
  have pp : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  have pos : 0 < m := pos_of_mul_pos_right (by
    rw [← hm]; positivity : 0 < (p:ℤ)*m) (by omega)
  have lt : m < p := lt_of_mul_lt_mul_left (by
    nlinarith [centered odd x,centered odd y] : (p:ℤ)*m < p*p) (by omega)
  exact ⟨m.toNat,by omega,by omega,x.valMinAbs,y.valMinAbs,1,0,by
    rw [Int.toNat_of_nonneg pos.le]; linarith⟩

private lemma halfPair (a b : ℤ) (h : a%2 = b%2) :
    2*(((a+b)/2)^2+((a-b)/2)^2) = a^2+b^2 := by
  have h₁ : 2*((a+b)/2) = a+b := by omega
  have h₂ : 2*((a-b)/2) = a-b := by omega
  nlinarith [congrArg (· ^ 2) h₁,congrArg (· ^ 2) h₂]

private lemma halve (n : ℤ) (h : Four (2*n)) : Four n := by
  obtain ⟨a,b,c,d,e⟩ := h
  have pair (x y z t : ℤ) (eq : 2*n = x^2+y^2+z^2+t^2)
      (xy : x%2 = y%2) (zt : z%2 = t%2) : Four n :=
    ⟨(x+y)/2,(x-y)/2,(z+t)/2,(z-t)/2,by linarith [halfPair x y xy,halfPair z t zt]⟩
  have parity (u : ℤ) : u^2%2 = u%2 := by
    rw [sq,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one u with h|h <;> norm_num [h]
  have ha := parity a
  have hb := parity b
  have hc := parity c
  have hd := parity d
  by_cases ab : a%2 = b%2
  · exact pair a b c d e ab (by omega)
  by_cases ac : a%2 = c%2
  · exact pair a c b d (by linarith) ac (by omega)
  exact pair a d b c (by linarith) (by omega) (by omega)

private lemma shrink (p m : ℕ) (hp : p.Prime) (odd : m%2 = 1)
    (lo : 1 < m) (hi : m < p) (h : Four ((m:ℤ)*p)) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ Four ((r:ℤ)*p) := by
  obtain ⟨a,b,c,d,e⟩ := h
  let f := fun x : ℤ => (x : ZMod m).valMinAbs
  have red (x : ℤ) : (f x : ZMod m) = x := ZMod.coe_valMinAbs _
  have bound (x : ℤ) : 4*(f x)^2 < (m:ℤ)^2 := centered odd _
  have mod : (a:ZMod m)^2+b^2+c^2+d^2 = 0 := by
    have H := congrArg (Int.cast : ℤ → ZMod m) e.symm
    push_cast at H
    simpa using H
  have div : (m:ℤ) ∣ (f a)^2+(f b)^2+(f c)^2+(f d)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [red,mod]
  obtain ⟨r,er⟩ := div
  have mp : (0:ℤ) < m := by omega
  have rn : 0 ≤ r := nonneg_of_mul_nonneg_right (by
    rw [← er]; positivity : 0 ≤ (m:ℤ)*r) mp
  have lt : r < m := lt_of_mul_lt_mul_left (by
    nlinarith [bound a,bound b,bound c,bound d] : (m:ℤ)*r < m*m) mp.le
  have pos : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega,mul_zero] at er
    have van (x : ℤ) (hx : f x = 0) : (m:ℤ) ∣ x := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← red x,hx,Int.cast_zero]
    have s := sq_nonneg (f a)
    have t := sq_nonneg (f b)
    have u := sq_nonneg (f c)
    have v := sq_nonneg (f d)
    obtain ⟨i,ei⟩ := van a (by nlinarith)
    obtain ⟨j,ej⟩ := van b (by nlinarith)
    obtain ⟨k,ek⟩ := van c (by nlinarith)
    obtain ⟨l,el⟩ := van d (by nlinarith)
    rw [ei,ej,ek,el] at e
    have dv : (m:ℤ) ∣ p := ⟨i^2+j^2+k^2+l^2, by
      apply mul_left_cancel₀ mp.ne'
      rw [e]; ring⟩
    have dm : m ∣ p := by exact_mod_cast dv
    rcases (Nat.dvd_prime hp).mp dm with h|h <;> omega
  have E := euler a b c d (f a) (-(f b)) (-(f c)) (-(f d))
  simp only [neg_sq, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at E
  rw [← e,er] at E
  have d₁ : (m:ℤ) ∣ a*f a+b*f b+c*f c+d*f d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [red,← sq,mod]
  have d₂ : (m:ℤ) ∣ -(a*f b)+b*f a-c*f d+d*f c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [red]
    ring
  have d₃ : (m:ℤ) ∣ -(a*f c)+b*f d+c*f a-d*f b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [red]
    ring
  have d₄ : (m:ℤ) ∣ -(a*f d)-b*f c+c*f b+d*f a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [red]
    ring
  obtain ⟨i,ei⟩ := d₁
  obtain ⟨j,ej⟩ := d₂
  obtain ⟨k,ek⟩ := d₃
  obtain ⟨l,el⟩ := d₄
  rw [ei,ej,ek,el] at E
  refine ⟨r.toNat,by omega,by omega,i,j,k,l,?_⟩
  rw [Int.toNat_of_nonneg rn]
  apply mul_left_cancel₀ (pow_ne_zero 2 mp.ne')
  linear_combination E

/-- nt.squares.four-squares.proof-descent-on-the-multiple -/
theorem descent (n : ℕ) : Four n := by
  classical
  apply reduction _ n
  intro p hp odd
  obtain ⟨t,ht,tp,ft⟩ := initial p hp odd
  have ex : ∃ m : ℕ, 0 < m ∧ Four ((m:ℤ)*p) := ⟨t,ht,ft⟩
  let m := Nat.find ex
  obtain ⟨pos,rep⟩ := Nat.find_spec ex
  have least (r : ℕ) (hr : 0 < r) (fr : Four ((r:ℤ)*p)) : m ≤ r :=
    Nat.find_min' ex ⟨hr,fr⟩
  have lt := lt_of_le_of_lt (least t ht ft) tp
  change 0 < m at pos
  change Four ((m:ℤ)*p) at rep
  have mo : m%2 = 1 := by
    by_contra h
    have he : (m:ℤ) = 2*((m/2:ℕ):ℤ) := by omega
    rw [he,mul_assoc] at rep
    have := least (m/2) (by omega) (halve _ rep)
    omega
  have one : m = 1 := by
    by_contra h
    obtain ⟨r,hr,rm,fr⟩ := shrink p m hp mo (by omega) lt rep
    exact rm.not_ge (least r hr fr)
  simpa [one] using rep

end Arche.Lessons.SumsOfSquares.FourSquares
