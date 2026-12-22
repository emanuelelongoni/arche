import Mathlib

namespace Arche.QuadraticDomains

def spanPair (w : ℂ) : Set ℂ := {x | ∃ a b : ℤ, x = a + b * w}

def formsDomain (w : ℂ) : Prop :=
  ∃ S : Subring ℂ, (S : Set ℂ) = spanPair w ∧ IsDomain S

theorem closePair {w : ℂ} {p q : ℤ} (h : w ^ 2 = p + q * w) :
    formsDomain w := by
  let S : Subring ℂ := {
    carrier := spanPair w
    zero_mem' := ⟨0, 0, by simp⟩
    one_mem' := ⟨1, 0, by simp⟩
    neg_mem' := by
      rintro _ ⟨a,b,rfl⟩
      exact ⟨-a,-b, by push_cast; ring⟩
    add_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨a+c,b+d,by push_cast; ring⟩
    mul_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      refine ⟨a*c+b*d*p,a*d+b*c+b*d*q,?_⟩
      push_cast
      linear_combination (b:ℂ)*d*h
  }
  exact ⟨S, rfl, inferInstance⟩

theorem integers {m : ℤ} {z : ℂ} (hz : z^2 = m) : formsDomain z :=
  closePair (p := m) (q := 0) (by simpa using hz)

theorem independent {m u v : ℤ} {z : ℂ} (hm : ¬IsSquare m) (hz : z^2 = m)
    (h : (v : ℂ)*z = u) : v = 0 := by
  by_contra hv
  have he : z = (u:ℂ)/v := (eq_div_iff (by exact_mod_cast hv : (v:ℂ) ≠ 0)).2
    (by rw [mul_comm,h])
  apply hm
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(u:ℚ)/v, ?_⟩
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [← he, ← sq, hz]

def closed (w : ℂ) : Prop := ∀ x ∈ spanPair w, ∀ y ∈ spanPair w, x*y ∈ spanPair w

theorem closureCriterion {m : ℤ} {z : ℂ} (hm : ¬IsSquare m) (hz : z^2 = m) :
    closed ((1+z)/2) ↔ m % 4 = 1 := by
  constructor
  · intro hclosed
    have hw : (1+z)/2 ∈ spanPair ((1+z)/2) := ⟨0,1,by simp⟩
    have he := hclosed _ hw _ hw
    obtain ⟨a,b,h⟩ := he
    have hb : 2*(b-1) = 0 := by
      apply independent (u := m+1-4*a-2*b) hm hz
      push_cast
      linear_combination hz - 4*h
    have hb1 : b = 1 := by omega
    subst b
    have ha : m = 4*a+1 := by
      have : (m:ℂ) = 4*a+1 := by
        push_cast at h
        linear_combination 4*h - hz
      exact_mod_cast this
    omega
  · intro hm4
    have hd : formsDomain ((1+z)/2) := by
      apply closePair (p := m / 4) (q := 1)
      have h : m = 4*(m/4)+1 := by omega
      have hc : (m : ℂ) = 4*((m/4:ℤ):ℂ)+1 := by exact_mod_cast h
      push_cast
      linear_combination hz/4 + hc/4
    obtain ⟨S,hS,_⟩ := hd
    unfold closed
    rw [← hS]
    exact fun _ hx _ hy => S.mul_mem hx hy

theorem halves {m : ℤ} {z : ℂ} (hm : ¬IsSquare m) (hz : z^2 = m) :
    formsDomain ((1+z)/2) ↔ m % 4 = 1 := by
  let w := (1+z)/2
  rw [← closureCriterion hm hz]
  constructor
  · rintro ⟨S,hS,_⟩
    unfold closed
    rw [← hS]
    exact fun _ hx _ hy => S.mul_mem hx hy
  · intro hc
    have hw : w ∈ spanPair w := ⟨0,1,by simp⟩
    obtain ⟨p,q,h⟩ := hc w hw w hw
    exact closePair (p := p) (q := q) (by rw [sq]; exact h)

def cancels (R : Type*) [Ring R] : Prop :=
  ∀ a : R, a ≠ 0 → Function.Injective (a * ·)

theorem cancelCriterion (R : Type*) [CommRing R] [Nontrivial R] :
    IsDomain R ↔ cancels R := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · rintro ⟨h,_⟩ a ha b c he
    change a*b = a*c at he
    apply sub_eq_zero.mp
    exact (h.eq_zero_or_eq_zero_of_mul_eq_zero (by rw [mul_sub,he,sub_self] :
      a*(b-c) = 0)).resolve_left ha
  · intro h
    refine ⟨⟨?_⟩,inferInstance⟩
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    exact Or.inr (h a ha (hab.trans (mul_zero a).symm))

theorem zeroRing : cancels (ZMod 1) ∧ (1 : ZMod 1) = 0 :=
  ⟨fun _ h => (h (Subsingleton.elim _ _)).elim, Subsingleton.elim _ _⟩

theorem quaternion : cancels (Quaternion ℝ) ∧
    ∃ i j : Quaternion ℝ, i*j ≠ j*i := by
  refine ⟨fun a ha _ _ h => mul_left_cancel₀ ha h,
    ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ?_⟩
  intro he
  have h := congrArg (fun q : Quaternion ℝ => q.imK) he
  norm_num at h

theorem matrix (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) F, A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨Matrix.single i i 1, Matrix.single j j 1, ?_, ?_, ?_⟩
  · intro h
    simpa using congrArg (fun A : Matrix (Fin n) (Fin n) F => A i i) h
  · intro h
    simpa using congrArg (fun A : Matrix (Fin n) (Fin n) F => A j j) h
  · ext a b
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [Matrix.single_apply,hij.symm]
    simp [Matrix.single_apply,Ne.symm hk]

theorem exactQuotient {R : Type*} [CommRing R] [IsDomain R] (a b : R) (ha : a ≠ 0)
    (hd : a ∣ b) : ∃! c, b = a*c := by
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc,fun _ h => (cancelCriterion R).mp inferInstance a ha (h.symm.trans hc)⟩

theorem zeroCofactor (R : Type*) [CommRing R] [IsDomain R] :
    (∀ x : R, 0 = 0*x) ∧ (0:R) ≠ 1 := ⟨by simp,zero_ne_one⟩

theorem primeZero (R : Type*) [CommRing R] :
    IsDomain R ↔ (⊥ : Ideal R).IsPrime := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨bot_ne_top,fun {_ _} he => h.eq_zero_or_eq_zero_of_mul_eq_zero he⟩
  · intro h
    exact ⟨⟨fun he => h.mem_or_mem he⟩,⟨0,1,fun e => h.one_notMem e.symm⟩⟩

def zd {R : Type*} [CommRing R] (x : R) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x*y = 0

theorem nonideal (R : Type*) [CommRing R] :
    (∀ I : Ideal R, (I : Set R) ≠ {x | zd x}) ∧
    zd (2 : ZMod 6) ∧ zd (3 : ZMod 6) ∧ IsUnit ((2:ZMod 6)+3) ∧
    (2:ZMod 6)+3 ≠ 0 ∧ ¬zd ((2:ZMod 6)+3) := by
  refine ⟨?_,⟨by decide,3,by decide,by decide⟩,⟨by decide,2,by decide,by decide⟩,
    ⟨⟨2+3,5,by decide,by decide⟩,rfl⟩, by decide, ?_⟩
  · intro I he
    have h : (0:R) ∈ {x | zd x} := he ▸ I.zero_mem
    exact h.1 rfl
  · rintro ⟨_,x,hx,h⟩
    apply hx
    calc
      x = (5*((2:ZMod 6)+3))*x := by rw [show (5:ZMod 6)*(2+3) = 1 by decide,one_mul]
      _ = 0 := by rw [mul_assoc,h,mul_zero]

theorem shift {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hg : Nat.Coprime m n) :
    ∃ r s : ℕ, m*r = 1+n*s := by
  have he := Nat.gcd_eq_gcd_ab m n
  rw [hg.gcd_eq_one, Nat.cast_one] at he
  let x := Nat.gcdA m n
  let y := Nat.gcdB m n
  let k := |x|+|y|
  have hk : 0 ≤ k := by unfold k; positivity
  have hm' : (1:ℤ) ≤ m := by omega
  have hn' : (1:ℤ) ≤ n := by omega
  have h1 : 0 ≤ x + n*k := by
    have : -x ≤ k := (neg_le_abs x).trans (le_add_of_nonneg_right (abs_nonneg y))
    nlinarith
  have h2 : 0 ≤ (m:ℤ)*k-y := by
    have : y ≤ k := (le_abs_self y).trans (le_add_of_nonneg_left (abs_nonneg x))
    nlinarith
  refine ⟨(x+n*k).toNat, ((m:ℤ)*k-y).toNat, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg h1,Int.toNat_of_nonneg h2]
  change 1 = (m:ℤ)*x+n*y at he
  linear_combination -he

theorem powers {R : Type*} [CommRing R] [IsDomain R] {a b : R} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hg : Nat.Coprime m n)
    (em : a^m = b^m) (en : a^n = b^n) : a = b := by
  by_cases ha : a = 0
  · rw [ha,zero_pow hm.ne'] at em
    exact ha.trans (eq_zero_of_pow_eq_zero em.symm).symm
  by_cases hb : b = 0
  · rw [hb,zero_pow hm.ne'] at em
    exact (eq_zero_of_pow_eq_zero em).trans hb.symm
  obtain ⟨r,s,he⟩ := shift hm hn hg
  apply mul_right_cancel₀ (pow_ne_zero (n*s) hb)
  calc
    a * b^(n*s) = a * a^(n*s) := by rw [pow_mul,← en,← pow_mul]
    _ = a^(m*r) := by rw [he,pow_add,pow_one]
    _ = b^(m*r) := by rw [pow_mul,em,pow_mul]
    _ = b * b^(n*s) := by rw [he,pow_add,pow_one]

end Arche.QuadraticDomains
