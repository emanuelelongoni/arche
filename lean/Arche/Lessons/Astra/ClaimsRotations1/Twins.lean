import Mathlib

namespace Arche.Lessons.Astra.ClaimsRotations1.Twins
noncomputable section
open Real
open scoped goldenRatio ComplexConjugate

def w : ℂ := Complex.exp (↑(π/5 : ℝ) * Complex.I)
lemma unit : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ten : w ^ 10 = 1 := by
  rw [w, ← Complex.exp_natCast_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

lemma traces : 2 * w.re = φ ∧ 2 * (w^3).re = ψ := by
  constructor
  · rw [w, Complex.exp_ofReal_mul_I_re, cos_pi_div_five, goldenRatio]
    ring
  · rw [w, ← Complex.exp_natCast_mul,
      show (↑(3:ℕ):ℂ) * (↑(π/5 : ℝ) * Complex.I) = ↑(π - 2 * (π/5) : ℝ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, cos_pi_sub, cos_two_mul,
        cos_pi_div_five, goldenConj]
    linear_combination -1/4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

def Pair (a b : ℝ) : Prop := ∃ i j : ℤ, a = i + j * φ ∧ b = i + j * ψ

lemma zero : Pair 0 0 := ⟨0,0,by simp⟩
lemma one : Pair 1 1 := ⟨1,0,by simp⟩
lemma golden : Pair φ ψ := ⟨0,1,by simp⟩

variable {a b c d : ℝ} {x y z t : ℂ}

lemma Pair.add (h : Pair a b) (k : Pair c d) : Pair (a+c) (b+d) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  obtain ⟨m,n,rfl,rfl⟩ := k
  exact ⟨i+m,j+n,by push_cast; constructor <;> ring⟩

lemma Pair.neg (h : Pair a b) : Pair (-a) (-b) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  exact ⟨-i,-j,by push_cast; constructor <;> ring⟩

lemma Pair.mul (h : Pair a b) (k : Pair c d) : Pair (a*c) (b*d) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  obtain ⟨m,n,rfl,rfl⟩ := k
  refine ⟨i*m+j*n,i*n+j*m+j*n,?_⟩
  push_cast
  constructor
  · linear_combination (j:ℝ)*n*goldenRatio_sq
  · linear_combination (j:ℝ)*n*goldenConj_sq

lemma Pair.vanish (h : Pair a b) : a = 0 ↔ b = 0 := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  by_cases e : j = 0
  · simp [e]
  constructor
  · intro l
    exact absurd (show (j:ℝ)*φ = ↑(-i) by push_cast; linarith)
      ((goldenRatio_irrational.intCast_mul e).ne_int (-i))
  · intro l
    exact absurd (show (j:ℝ)*ψ = ↑(-i) by push_cast; linarith)
      ((goldenConj_irrational.intCast_mul e).ne_int (-i))

lemma Pair.integer (h : Pair a b) : ∃ n : ℤ, a*b = (n:ℝ) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  refine ⟨i^2+i*j-j^2,?_⟩
  push_cast
  linear_combination (i:ℝ)*j*goldenRatio_add_goldenConj +
    (j:ℝ)^2*goldenRatio_mul_goldenConj

/-- Write a walk in the real basis 1,w, and its twin in 1,w³. -/
def Good (x y : ℂ) : Prop :=
  ∃ a b c d : ℝ, Pair a c ∧ Pair b d ∧ x = a+b*w ∧ y = c+d*w^3

lemma Good.add (h : Good x y) (k : Good z t) : Good (x+z) (y+t) := by
  obtain ⟨a,b,c,d,ha,hb,rfl,rfl⟩ := h
  obtain ⟨i,j,m,n,hi,hj,rfl,rfl⟩ := k
  exact ⟨_,_,_,_,ha.add hi,hb.add hj,by push_cast; constructor <;> ring⟩

lemma Good.sub (h : Good x y) (k : Good z t) : Good (x-z) (y-t) := by
  obtain ⟨i,j,m,n,hi,hj,rfl,rfl⟩ := k
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add ⟨_,_,_,_,hi.neg,hj.neg,by push_cast; constructor <;> ring⟩

lemma rotate {u : ℂ} {r : ℝ} (hu : ‖u‖ = 1) (hr : 2*u.re = r) (s t : ℝ) :
    u * (s + t*u) = ↑(-t) + ↑(s + t*r) * u := by
  have hm := Complex.mul_conj u
  rw [Complex.normSq_eq_norm_sq,hu] at hm
  norm_num at hm
  have h : (r:ℂ) = u + conj u := by rw [← hr, Complex.add_conj]
  push_cast
  rw [h]
  linear_combination -(t:ℂ)*hm

lemma Good.turn (h : Good x y) : Good (w*x) (w^3*y) := by
  obtain ⟨a,b,c,d,ha,hb,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,hb.neg,ha.add (hb.mul golden),rotate unit traces.1 _ _,
    rotate (by rw [norm_pow,unit,one_pow]) traces.2 _ _⟩

lemma sq {u : ℂ} {r : ℝ} (hu : ‖u‖ = 1) (hr : 2*u.re = r) (s t : ℝ) :
    ‖(s:ℂ) + t*u‖^2 = s*s + t*t + s*t*r := by
  have e := Complex.sq_norm_sub_sq_re u
  rw [hu] at e
  rw [← hr,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,zero_add]
  linear_combination -t^2*e

lemma Good.squares (h : Good x y) : Pair (‖x‖^2) (‖y‖^2) := by
  obtain ⟨a,b,c,d,ha,hb,rfl,rfl⟩ := h
  rw [sq unit traces.1, sq (by rw [norm_pow,unit,one_pow]) traces.2]
  exact ((ha.mul ha).add (hb.mul hb)).add ((ha.mul hb).mul golden)

lemma Good.unique (h : Good x y) (k : Good x t) : y = t := by
  have e := (h.sub k).squares.vanish
  simpa [sub_eq_zero] using e.mp (by simp)

lemma Good.positive (h : Good x y) (hx : x ≠ 0) :
    ∃ n : ℤ, 1 ≤ n ∧ ‖x‖^2 * ‖y‖^2 = (n:ℝ) := by
  have hy : y ≠ 0 := by
    intro e
    simpa [hx] using h.squares.vanish.mpr (by simp [e])
  obtain ⟨n,hn⟩ := h.squares.integer
  have : (0:ℝ) < n := by rw [← hn]; positivity
  have : (0:ℤ) < n := by exact_mod_cast this
  exact ⟨n,by omega,hn⟩

abbrev Walk := List (Fin 10)

def place (l : Walk) : ℂ := (l.map fun k => w ^ k.val).sum
def twin (l : Walk) : Walk := l.map fun k => ⟨(3*k.val)%10,by omega⟩
def turn (l : Walk) (n : ℕ) : Walk := l.map fun k => ⟨(n+k.val)%10,by omega⟩
def kept : Set ℂ := {x | ∃ l : Walk, place l = x ∧ ‖place (twin l)‖ ≤ 2}

lemma step (k : Fin 10) (l : Walk) :
    place (twin (k::l)) = (w^3)^k.val + place (twin l) := by
  simp only [twin,place,List.map_cons,List.sum_cons,← pow_eq_pow_mod _ ten,pow_mul]

lemma good (l : Walk) : Good (place l) (place (twin l)) := by
  have pow (n : ℕ) : Good (w^n) ((w^3)^n) := by
    induction n with
    | zero => exact ⟨_,_,_,_,one,zero,by simp⟩
    | succ n ih => rw [pow_succ',pow_succ']; exact ih.turn
  induction l with
  | nil => exact ⟨_,_,_,_,zero,zero,by simp [place,twin]⟩
  | cons k l ih => rw [step]; exact (pow k.val).add ih

lemma apart (hx : x ∈ kept) (hy : y ∈ kept) (hne : x ≠ y) : (1:ℝ)/4 ≤ ‖x-y‖ := by
  obtain ⟨l,rfl,hl⟩ := hx
  obtain ⟨m,rfl,hm⟩ := hy
  obtain ⟨n,hn,eq⟩ := ((good l).sub (good m)).positive (sub_ne_zero.mpr hne)
  have low : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← eq, ← mul_pow, one_le_sq_iff₀ (by positivity)] at low
  have up : ‖place (twin l) - place (twin m)‖ ≤ 4 := by
    linarith [norm_sub_le (place (twin l)) (place (twin m))]
  linarith [mul_le_mul_of_nonneg_left up (norm_nonneg (place l - place m))]

lemma turns (hx : x ∈ kept) (n : ℕ) : w^n * x ∈ kept := by
  obtain ⟨l,rfl,hl⟩ := hx
  refine ⟨turn l n,?_,?_⟩
  · clear hl
    induction l with
    | nil => simp [turn,place]
    | cons k l ih =>
      change w^((n + k.val)%10) + place (turn l n) = w^n * (w^k.val + place l)
      rw [← pow_eq_pow_mod _ ten, pow_add, ih, mul_add]
  · have eq : place (twin (turn l n)) = (w^3)^n * place (twin l) := by
      clear hl
      induction l with
      | nil => simp [turn,place,twin]
      | cons k l ih =>
        change place (twin (⟨(n+k.val)%10,by omega⟩ :: turn l n)) = _
        rw [step,step,ih]
        have h : (w^3)^10 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,ten,one_pow]
        rw [← pow_eq_pow_mod (n+k.val) h,pow_add,mul_add]
    simpa [eq,norm_mul,norm_pow,unit] using hl

lemma symmetry : (fun x => w*x) '' kept = kept := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    simpa using turns h 1
  · intro h
    refine ⟨_,turns h 9,?_⟩
    change w * (w^9*x) = x
    rw [← mul_assoc, ← pow_succ',ten,one_mul]

lemma shift (s : ℂ) (hs : ∀ x ∈ kept, x+s ∈ kept) : s = 0 := by
  have empty : (0:ℂ) ∈ kept := ⟨[],rfl,by norm_num [place,twin]⟩
  have all (n : ℕ) : n • s ∈ kept := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul]; exact hs _ ih
  obtain ⟨l,hl,_⟩ := show s ∈ kept by simpa using hs _ empty
  have g : Good s (place (twin l)) := hl ▸ good l
  have g' (n : ℕ) : Good (n • s) (n • place (twin l)) := by
    induction n with
    | zero => simp only [zero_smul]; exact ⟨_,_,_,_,zero,zero,by simp⟩
    | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add g
  by_contra e
  have ne : place (twin l) ≠ 0 := by
    intro eq
    simpa [e] using g.squares.vanish.mpr (by simp [eq])
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / ‖place (twin l)‖)
  rw [div_lt_iff₀ (norm_pos_iff.mpr ne)] at hn
  obtain ⟨m,hm,hm'⟩ := all n
  have gm : Good (n • s) (place (twin m)) := hm ▸ good m
  rw [← (g' n).unique gm,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hm'
  exact hn.not_ge hm'

theorem certificate :
    (∀ l : Walk, place l ≠ 0 → ∃ n : ℤ, 1 ≤ n ∧
      ‖place l‖^2 * ‖place (twin l)‖^2 = (n:ℝ)) ∧
    (∀ l m : Walk, place l = place m → place (twin l) = place (twin m)) ∧
    (∀ x ∈ kept, ∀ y ∈ kept, x ≠ y → (1:ℝ)/4 ≤ ‖x-y‖) ∧
    (fun x => w*x) '' kept = kept ∧
    (∀ s : ℂ, (fun x => x+s) '' kept = kept → s = 0) := by
  refine ⟨fun l => (good l).positive, ?_, fun _ hx _ hy => apart hx hy, symmetry, ?_⟩
  · intro l m h
    exact (good l).unique (h.symm ▸ good m)
  · intro s hs
    apply shift s
    intro x hx
    exact hs ▸ (show x+s ∈ (fun x => x+s) '' kept from ⟨x,hx,rfl⟩)

end
end Arche.Lessons.Astra.ClaimsRotations1.Twins
