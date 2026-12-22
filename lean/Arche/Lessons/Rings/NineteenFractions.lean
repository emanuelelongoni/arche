import Arche.Lessons.Rings.NineteenNorm

namespace Arche.Minus19
open QuadraticAlgebra

def Z (u v : ℤ) : R := u + v*β

theorem normZ (u v : ℤ) : N (Z u v) = u^2 + 19*v^2 := by
  simp [Z,N,β]
  ring

theorem castN (w : ℤ) : N (w : R) = w^2 := by simp [N]

theorem castNe {w : ℤ} (h : w ≠ 0) : (w : R) ≠ 0 := by
  intro e
  have := congrArg QuadraticAlgebra.re e
  simpa using h (by simpa using this)

theorem triple (U V W : ℤ) (p : 0 < W) :
    ∃ d u v w i j l : ℤ, 0 < d ∧ U = d*u ∧ V = d*v ∧ W = d*w ∧
      0 < w ∧ i*u + j*v + l*w = 1 := by
  let g : ℤ := Int.gcd U V
  let d : ℤ := Int.gcd W g
  have dp : 0 < d := by unfold d; exact_mod_cast Int.gcd_pos_of_ne_zero_left g p.ne'
  have dg : d ∣ g := Int.gcd_dvd_right _ _
  obtain ⟨u,eu⟩ := dvd_trans dg (Int.gcd_dvd_left U V)
  obtain ⟨v,ev⟩ := dvd_trans dg (Int.gcd_dvd_right U V)
  obtain ⟨w,ew⟩ := (show d ∣ W from Int.gcd_dvd_left W g)
  refine ⟨d,u,v,w,Int.gcdA U V * Int.gcdB W g,Int.gcdB U V * Int.gcdB W g,
    Int.gcdA W g,dp,eu,ev,ew,?_,?_⟩
  · exact pos_of_mul_pos_right (ew ▸ p : 0 < d*w) dp.le
  · apply mul_left_cancel₀ dp.ne'
    have h : d = W*Int.gcdA W g + g*Int.gcdB W g := Int.gcd_eq_gcd_ab W g
    have e : g = U*Int.gcdA U V + V*Int.gcdB U V := Int.gcd_eq_gcd_ab U V
    linear_combination -h - Int.gcdB W g * e - Int.gcdA W g * ew -
      Int.gcdA U V * Int.gcdB W g * eu - Int.gcdB U V * Int.gcdB W g * ev

theorem fraction {a b : R} (ha : a ≠ 0) (nd : ¬ a ∣ b) :
    ∃ u v w i j l : ℤ, 2 ≤ w ∧ i*u + j*v + l*w = 1 ∧ (w:R)*b = a*Z u v := by
  let c : R := ⟨a.re + a.im,-a.im⟩
  have hc : (N a : R) = a*c := by
    ext <;> simp only [re_intCast,im_intCast,re_mul,im_mul,N,c,Int.cast_id] <;> ring
  let z := b*c
  have e : Z (2*z.re+z.im) z.im = 2*z := by
    ext <;> simp [Z,β]; ring
  have f : ((2*N a:ℤ):R)*b = a*Z (2*z.re+z.im) z.im := by
    rw [e,Int.cast_mul,hc]
    norm_num [z]
    ring
  obtain ⟨d,u,v,w,i,j,l,dp,eu,ev,ew,wp,bez⟩ :=
    triple (2*z.re+z.im) z.im (2*N a) (by linarith [pos ha])
  rw [ew,eu,ev] at f
  have reduced : (w:R)*b = a*Z u v := by
    apply mul_left_cancel₀ (castNe dp.ne')
    unfold Z at *
    push_cast at f
    linear_combination f
  refine ⟨u,v,w,i,j,l,?_,bez,reduced⟩
  by_contra! h
  have ww : w = 1 := by omega
  rw [ww,Int.cast_one,one_mul] at reduced
  exact nd ⟨_,reduced⟩

theorem centred (n w : ℤ) (hp : 0 < w) :
    ∃ q r : ℤ, n = q*w+r ∧ -w ≤ 2*r ∧ 2*r ≤ w := by
  have eq : n = n / w * w + n % w := by rw [Int.emod_def]; ring
  have l := Int.emod_nonneg n hp.ne'
  have u := Int.emod_lt_of_pos n hp
  by_cases h : 2*(n%w) ≤ w
  · exact ⟨n/w,n%w,eq,by omega,h⟩
  exact ⟨n/w+1,n%w-w,by linear_combination eq,by omega,by omega⟩

theorem large {u v w i j l : ℤ} (hw : 5 ≤ w) (bez : i*u + j*v + l*w = 1) :
    ∃ x y : R, 0 < N ((w:R)*x + Z u v*y) ∧ N ((w:R)*x + Z u v*y) < w^2 := by
  obtain ⟨q,r,eq,lo,hi⟩ := centred (j*u-19*i*v) w (by omega)
  have e : (w:R)*Z (-q) l + Z u v*Z j i = Z r 1 := by
    have c := coordinates.2.2
    have b : (i:R)*u + j*v + l*w = 1 := by exact_mod_cast bez
    have t : (j:R)*u-19*i*v = q*w+r := by exact_mod_cast eq
    unfold Z
    push_cast
    linear_combination t + β * b + (v:R)*i*c
  refine ⟨Z (-q) l,Z j i,?_⟩
  rw [e,normZ]
  constructor
  · positivity
  by_cases h : w = 5
  · subst w
    have h1 : -2 ≤ r := by omega
    have h2 : r ≤ 2 := by omega
    nlinarith
  have b : 6 ≤ w := by omega
  nlinarith [mul_nonneg (show 0 ≤ w + 2*r by omega) (show 0 ≤ w - 2*r by omega)]

end Arche.Minus19
