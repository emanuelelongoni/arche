import Mathlib

namespace Arche.Lessons.Astra.TreatisesNew.Grids

open Ideal
abbrev R := QuadraticAlgebra ℤ (-5) 0
def s : R := ⟨0, 1⟩
def P : Ideal R := span {2, 1+s}
def Q : Ideal R := span {3, 1+s}
def Q' : Ideal R := span {3, 1-s}

private theorem generators (a b c d z : R)
    (ha : z ∣ a) (hb : z ∣ b) (hc : z ∣ c) (hd : z ∣ d)
    (u v w t : R) (h : z = u*a + v*b + w*c + t*d) :
    span {a,b,c,d} = span {z} := by
  apply le_antisymm
  · rw [span_le]
    rintro x (rfl|rfl|rfl|rfl) <;> apply mem_span_singleton.mpr <;> assumption
  · rw [span_singleton_le_iff_mem, h]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_ <;>
      apply Ideal.mul_mem_left <;> apply Ideal.subset_span <;> simp

theorem products : P * P = span {2} ∧ Q * Q' = span {3} ∧
    P * Q = span {1+s} ∧ P * Q' = span {1-s} := by
  unfold P Q Q'
  simp only [span_pair_mul_span_pair]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact generators _ _ _ _ _ ⟨2, by decide⟩ ⟨1+s, by decide⟩
      ⟨1+s, by decide⟩ ⟨s-2, by decide⟩ (-1) 1 0 (-1) (by decide)
  · exact generators _ _ _ _ _ ⟨3, by decide⟩ ⟨1-s, by decide⟩
      ⟨1+s, by decide⟩ ⟨2, by decide⟩ 1 0 0 (-1) (by decide)
  · exact generators _ _ _ _ _ ⟨1-s, by decide⟩ ⟨2, by decide⟩
      ⟨3, by decide⟩ ⟨1+s, by decide⟩ 0 (-1) 1 0 (by decide)
  · exact generators _ _ _ _ _ ⟨1+s, by decide⟩ ⟨2, by decide⟩
      ⟨s-2, by decide⟩ ⟨1+s, by decide⟩ (-1) 2 1 0 (by decide)

set_option maxHeartbeats 1500000 in
theorem forty (x : ℕ) (h : x ≤ 39) : Nat.Prime (x^2 + x + 41) := by
  interval_cases x <;> norm_num

private theorem residues (x : ℤ) :
    (x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4) ∧
    (x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4) := by
  constructor
  · rw [pow_two, Int.mul_emod]
    have := Int.emod_nonneg x (by decide : (5:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (5:ℤ) > 0)
    interval_cases x % 5 <;> decide
  · rw [pow_two, Int.mul_emod]
    have := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (8:ℤ) > 0)
    interval_cases x % 8 <;> decide

theorem formResidues (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) (x y : ℤ) :
    ((p:ℤ) = x^2 + 5*y^2 → p % 20 = 1 ∨ p % 20 = 9) ∧
    (2*(p:ℤ) = x^2 + 5*y^2 → p % 20 = 3 ∨ p % 20 = 7) := by
  have ho := hp.eq_two_or_odd.resolve_left h₂
  have h5 : p % 5 ≠ 0 := fun h =>
    h₅ ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hx := (residues x).1
  have hx' := (residues x).2
  have hy' := (residues y).2
  constructor <;> intro H
  · have a : p % 5 = 1 ∨ p % 5 = 4 := by omega
    have b : p % 4 = 1 := by omega
    omega
  · have a : p % 5 = 2 ∨ p % 5 = 3 := by omega
    have b : p % 4 = 3 := by omega
    omega

theorem reciprocity (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    (∃ n : ℕ, p ∣ n^2 + 5) ↔ p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nz : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 5 h₅
  have h : (∃ n : ℕ, p ∣ n^2 + 5) ↔ IsSquare ((-5 : ℤ) : ZMod p) := by
    simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Int.cast_neg, Int.cast_ofNat, IsSquare, pow_two]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (eq_neg_of_add_eq_zero_left hn).symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n.val, by rw [ZMod.natCast_zmod_val, ← hn, neg_add_cancel]⟩
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) h₂
  rw [h, ← legendreSym.eq_one_iff _ nz, show (-5:ℤ) = -1*(5:ℕ) by decide,
    legendreSym.mul, legendreSym.at_neg_one h₂, qr, ZMod.χ₄_nat_eq_if_mod_four,
    legendreSym.mod, ← Int.natCast_emod]
  have ho := hp.eq_two_or_odd.resolve_left h₂
  have lt := Nat.mod_lt p (by decide : 0 < 5)
  rw [ho]
  by_cases e₄ : p % 4 = 1 <;> simp only [e₄, ite_true, ite_false, Nat.one_ne_zero] <;>
    interval_cases e : p % 5 <;> norm_num <;> omega

section Shortest
open QuadraticAlgebra
variable {a b : ℤ}
local notation "A" => QuadraticAlgebra ℤ a b

private lemma normPos (hd : 0 < -(4*a+b^2)) (x : A) (hx : x ≠ 0) : 0 < x.norm := by
  have H : 4*x.norm = (2*x.re+b*x.im)^2 + (-(4*a+b^2))*x.im^2 := by
    rw [norm_def]; ring
  by_cases h : x.im = 0
  · have hr : x.re ≠ 0 := fun hz => hx (QuadraticAlgebra.ext hz h)
    simp [norm_def, h, mul_self_pos.mpr hr]
  nlinarith [mul_pos hd (sq_pos_of_ne_zero h), sq_nonneg (2*x.re+b*x.im)]

private lemma normCast (x : A) : (x.norm : A) = x * star x := by
  simpa using algebraMap_norm_eq_mul_star x

private lemma shortest (I : Ideal A) (hI : I ≠ ⊥) (hd : 0 < -(4*a+b^2)) :
    ∃ α ∈ I, 0 < α.norm ∧ ∀ z ∈ span {star α} * I, z ≠ 0 → α.norm^2 ≤ z.norm := by
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨m,⟨α,hα,hne,rfl⟩,hmin⟩ := Int.exists_least_of_bdd
    (P := fun m => ∃ y ∈ I, y ≠ 0 ∧ y.norm = m)
    ⟨0, by rintro _ ⟨y,_,hy,rfl⟩; exact (normPos hd y hy).le⟩
    ⟨_,x,hx,h0,rfl⟩
  have hp := normPos hd α hne
  refine ⟨α,hα,hp,?_⟩
  intro z hz hn
  obtain ⟨y,hy,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
  have neq : y ≠ 0 := by intro e; simp [e] at hn
  rw [map_mul, QuadraticAlgebra.norm_star, sq]
  exact mul_le_mul_of_nonneg_left (hmin _ ⟨y,hy,neq,rfl⟩) hp.le

private lemma realMultiple (J : Ideal A) (m : ℤ) (hm : 0 < m) (hmJ : (m : A) ∈ J)
    (hmin : ∀ z ∈ J, z ≠ 0 → m^2 ≤ z.norm) (x : ℤ) (hx : (x : A) ∈ J) : m ∣ x := by
  apply Int.dvd_of_emod_eq_zero
  have h : ((x % m : ℤ) : A) ∈ J := by
    rw [Int.emod_def, Int.cast_sub, Int.cast_mul]
    exact J.sub_mem hx (J.mul_mem_right _ hmJ)
  by_contra hn
  have hn' : ((x % m : ℤ) : A) ≠ 0 := by
    intro e
    exact hn (by simpa using congrArg QuadraticAlgebra.re e)
  have hi := hmin _ h hn'
  rw [norm_intCast, Int.cast_id] at hi
  nlinarith [Int.emod_nonneg x hm.ne', Int.emod_lt_of_pos x hm]

/-- The imaginary coordinates of J form a nonzero subgroup of the integers.
Stability under ω implies the same divisibility for both coordinates. -/
private lemma height (J : Ideal A) (m : ℤ) (hm : 0 < m) (hmJ : (m : A) ∈ J) :
    ∃ h : ℤ, 0 < h ∧ (∃ z ∈ J, z.im = h) ∧ h ∣ m ∧
      ∀ y ∈ J, h ∣ y.re ∧ h ∣ y.im := by
  have hw : (⟨0,m⟩ : A) ∈ J := by
    convert J.mul_mem_left (QuadraticAlgebra.omega : A) hmJ using 1
    ext <;> simp [QuadraticAlgebra.omega]
  obtain ⟨h,⟨hp,z,hz,hzi⟩,hmin⟩ := Int.exists_least_of_bdd
    (P := fun h => 0 < h ∧ ∃ z ∈ J, z.im = h)
    ⟨0,fun _ e => e.1.le⟩ ⟨m,hm,_,hw,rfl⟩
  have div (y : A) (hy : y ∈ J) : h ∣ y.im := by
    apply Int.dvd_of_emod_eq_zero
    by_contra hn
    have pos := lt_of_le_of_ne (Int.emod_nonneg y.im hp.ne') (Ne.symm hn)
    refine (Int.emod_lt_of_pos y.im hp).not_ge (hmin _ ⟨pos,_,J.sub_mem hy
      (J.mul_mem_right ((y.im/h : ℤ) : A) hz),?_⟩)
    simp [Int.emod_def,hzi]
  refine ⟨h,hp,⟨z,hz,hzi⟩,div _ hw,fun y hy => ⟨?_,div y hy⟩⟩
  have d := div _ (J.mul_mem_left (QuadraticAlgebra.omega : A) hy)
  simp [QuadraticAlgebra.omega] at d
  exact (dvd_add_left (dvd_mul_of_dvd_right (div y hy) b)).mp d

/-- Choose a representative with centered real coordinate. -/
private lemma centered (J : Ideal A) (h k : ℤ) (hk : 0 < k)
    (hmJ : ((h*k : ℤ) : A) ∈ J)
    (hz : ∃ z ∈ J, z.im = h) (hd : ∀ y ∈ J, h ∣ y.re ∧ h ∣ y.im) :
    ∃ t : ℤ, -k ≤ 2*t ∧ 2*t < k ∧ (⟨h*t,h⟩ : A) ∈ J := by
  obtain ⟨z,hz,hi⟩ := hz
  obtain ⟨u,hu⟩ := (hd _ hz).1
  have hlo := Int.le_bmod (x:=u) (m:=k.toNat) (by omega)
  have hhi := Int.bmod_le (x:=u) (m:=k.toNat) (by omega)
  refine ⟨u.bmod k.toNat,by omega,by omega,?_⟩
  convert J.sub_mem hz (J.mul_mem_right ((u.bdiv k.toNat : ℤ) : A) hmJ) using 1
  ext
  · simp [hu]
    have e := Int.bmod_add_bdiv u k.toNat
    rw [Int.toNat_of_nonneg hk.le] at e
    linear_combination h * e
  · simp [hi]

private lemma shape (J : Ideal A) (h k t : ℤ) (hp : 0 < h) (hk : 0 < k)
    (hmJ : ((h*k : ℤ) : A) ∈ J)
    (hmin : ∀ z ∈ J, z ≠ 0 → (h*k)^2 ≤ z.norm)
    (hz : (⟨h*t,h⟩ : A) ∈ J) (hd : ∀ y ∈ J, h ∣ y.re ∧ h ∣ y.im) :
    k^2 ≤ t^2+b*t-a ∧ k ∣ t^2+b*t-a ∧
      J = span {(h : A)} * span {(k : A), (⟨t,1⟩ : A)} := by
  have hr := realMultiple J _ (mul_pos hp hk) hmJ hmin
  refine ⟨?_,?_,?_⟩
  · have ne : (⟨h*t,h⟩ : A) ≠ 0 := fun e => hp.ne' (congrArg QuadraticAlgebra.im e)
    have hN := hmin _ hz ne
    rw [norm_def] at hN
    change (h*k)^2 ≤ h*t*(h*t)+b*(h*t)*h-a*h*h at hN
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linear_combination hN
  · apply (mul_dvd_mul_iff_left hp.ne').mp
    apply hr
    convert J.mul_mem_left (⟨t+b,-1⟩ : A) hz using 1
    ext <;> simp [pow_two] <;> ring
  · let K : Ideal A := span {(h : A)} * span {(k : A), (⟨t,1⟩ : A)}
    have G : K = span {((h*k : ℤ) : A), (⟨h*t,h⟩ : A)} := by
      unfold K
      rw [Ideal.span_mul_span]
      congr 1
      have e : (h : A) * (⟨t,1⟩ : A) = (⟨h*t,h⟩ : A) := by ext <;> simp
      ext x
      simp [e, Int.cast_mul]
    change J = K
    rw [G]
    apply le_antisymm
    · intro y hy
      obtain ⟨u,hu⟩ := (hd _ hy).2
      have rem : ((y.re - h*t*u : ℤ) : A) = y - (⟨h*t,h⟩ : A) * (u : A) := by
        ext <;> simp [hu]
      have hmem := J.sub_mem hy (J.mul_mem_right (u : A) hz)
      rw [← rem] at hmem
      obtain ⟨v,hv⟩ := hr _ hmem
      rw [hv, Int.cast_mul] at rem
      rw [← sub_add_cancel y ((⟨h*t,h⟩ : A) * (u : A)), ← rem]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro x (rfl|rfl) <;> assumption

/-- Multiply I by the conjugate of a shortest member, then clear the scale
of the resulting lattice. The divisor k is bounded by the norm of t + ω. -/
private lemma reduceIdeal (I : Ideal A) (hI : I ≠ ⊥) (hd : 0 < -(4*a+b^2)) :
    ∃ (α : A) (k t : ℤ), α ≠ 0 ∧ 0 < k ∧ -k ≤ 2*t ∧ 2*t < k ∧
      k^2 ≤ t^2+b*t-a ∧ k ∣ t^2+b*t-a ∧
      span {(k : A)} * I = span {α} * span {(k : A), (⟨t,1⟩ : A)} := by
  let : NoZeroDivisors A := by
    constructor
    intro x y he
    by_contra! h
    have hh := mul_pos (normPos hd x h.1) (normPos hd y h.2)
    rw [← map_mul, he, QuadraticAlgebra.norm_zero] at hh
    exact lt_irrefl _ hh
  let : IsDomain A := NoZeroDivisors.to_isDomain _
  obtain ⟨α,hα,hp,hmin⟩ := shortest I hI hd
  have hn : α ≠ 0 := by intro e; rw [e,QuadraticAlgebra.norm_zero] at hp; omega
  let J := span {star α} * I
  have hmJ : (α.norm : A) ∈ J := by
    rw [normCast, mul_comm]
    exact Ideal.mem_span_singleton_mul.mpr ⟨α,hα,rfl⟩
  obtain ⟨h,hh,hz,⟨k,hk⟩,hdiv⟩ := height J _ hp hmJ
  rw [hk] at hp hmJ hmin
  have hk' : 0 < k := pos_of_mul_pos_right hp hh.le
  obtain ⟨t,ht,ht',hz'⟩ := centered J h k hk' hmJ hz hdiv
  obtain ⟨h1,h2,h3⟩ := shape J h k t hh hk' hmJ hmin hz' hdiv
  refine ⟨α,k,t,hn,hk',ht,ht',h1,h2,?_⟩
  apply (Ideal.span_singleton_mul_right_inj (x:=star α) (star_ne_zero.mpr hn)).mp
  rw [← mul_assoc, mul_comm (span {star α}), mul_assoc, ← mul_assoc (span {star α}),
      Ideal.span_singleton_mul_span_singleton, mul_comm (star α), ← normCast, hk,
      Int.cast_mul, ← Ideal.span_singleton_mul_span_singleton]
  change span {(k : A)} * J = _
  rw [h3]
  ac_rfl

private lemma spanOne (z : A) : span {(1:A), z} = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))

end Shortest

/-- Clearing the factor 1/2 gives an equality of integral ideals. -/
theorem twoShapes (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ α : R, α ≠ 0 ∧ (I = span {α} ∨ span {2} * I = span {α} * P) := by
  obtain ⟨α,k,t,hn,hk,hl,hr,hN,hd,he⟩ := reduceIdeal I hI (by decide)
  refine ⟨α,hn,?_⟩
  have bound : k ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le)
      (show 0 ≤ k+2*t by omega)]
  interval_cases k
  · left
    simpa [spanOne] using he
  · right
    have e : t = -1 := by
      have caseT : t = -1 ∨ t = 0 := by omega
      rcases caseT with e|e
      · exact e
      · norm_num [e] at hd
    subst t
    have pair : span {(2:R), (⟨-1,1⟩ : R)} = P := by
      rw [← Ideal.span_pair_add_left, show (⟨-1,1⟩ : R) + 2 = 1+s by decide]
      rfl
    norm_num only [Int.cast_ofNat] at he
    rwa [pair] at he

set_option maxHeartbeats 1000000 in
/-- The order ℤ[ω], ω² = ω − 41, is the grid with ω = (1 + √−163)/2.
All nonzero ideals are principal, so there is only one ideal class. -/
theorem oneShape (I : Ideal (QuadraticAlgebra ℤ (-41) 1)) (hI : I ≠ ⊥) :
    ∃ α, α ≠ 0 ∧ I = span {α} := by
  obtain ⟨α,k,t,hn,hk,hl,hr,hN,hd,he⟩ := reduceIdeal I hI (by decide)
  have bound : k ≤ 7 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le)
      (show 0 ≤ k+2*t by omega)]
  have ek : k = 1 := by
    by_contra h
    have lo : 2 ≤ k := by omega
    have high : t ≤ 3 := by omega
    have low : -3 ≤ t := by omega
    interval_cases k <;> interval_cases t <;> norm_num at hd
  subst k
  exact ⟨α,hn,by simpa [spanOne] using he⟩

end Arche.Lessons.Astra.TreatisesNew.Grids
