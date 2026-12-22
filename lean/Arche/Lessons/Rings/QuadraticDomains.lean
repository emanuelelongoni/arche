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

theorem irrationalRoot {m : ℤ} {z : ℂ} (hm : ¬IsSquare m) (hz : z^2 = m)
    (t : ℚ) (ht : z = (t:ℂ)) : False := by
  have hs : t^2 = (m:ℚ) := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [← ht,hz]
  have hden : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hsq : t.num^2 = m*(t.den:ℤ)^2 := by
    have hq : (t.num:ℚ)^2 = (m:ℚ)*(t.den:ℚ)^2 := by
      rw [← hs,← mul_pow,← (eq_div_iff hden).mp t.num_div_den.symm]
    exact_mod_cast hq
  obtain ⟨x,y,hxy⟩ := t.isCoprime_num_den
  let k := x*m*t.den + y*t.num
  have hk : t.num = k*t.den := by
    unfold k
    linear_combination x*hsq - t.num*hxy
  have htk : t = (k:ℚ) := by
    rw [← t.num_div_den]
    exact (div_eq_iff hden).mpr (by exact_mod_cast hk)
  rw [htk] at hs
  apply hm
  refine ⟨k,?_⟩
  rw [← sq]
  exact_mod_cast hs.symm

theorem independent {m u v : ℤ} {z : ℂ} (hm : ¬IsSquare m) (hz : z^2 = m)
    (h : (v : ℂ)*z = u) : v = 0 := by
  by_contra hv
  have he : z = (u:ℂ)/v := (eq_div_iff (by exact_mod_cast hv : (v:ℂ) ≠ 0)).2
    (by rw [mul_comm,h])
  let t : ℚ := (u:ℚ)/v
  have ht : z = (t:ℂ) := by unfold t; push_cast; exact he
  exact irrationalRoot hm hz t ht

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

theorem quaternion : (1 : Quaternion ℝ) ≠ 0 ∧ cancels (Quaternion ℝ) ∧
    ∃ i j : Quaternion ℝ, i*j ≠ j*i := by
  refine ⟨one_ne_zero, ?_, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ?_⟩
  · intro a ha b c h
    change a*b = a*c at h
    calc
      b = (a⁻¹*a)*b := by rw [inv_mul_cancel₀ ha,one_mul]
      _ = a⁻¹*(a*c) := by rw [mul_assoc,h]
      _ = c := by rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  · intro he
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
    (0:R) ∣ 0 ∧ (∀ x : R, 0 = 0*x) ∧ (0:R) ≠ 1 ∧ ¬∃! x : R, 0 = 0*x := by
  refine ⟨dvd_refl _,by simp,zero_ne_one,?_⟩
  rintro ⟨x,_,hu⟩
  exact zero_ne_one ((hu 0 (zero_mul 0).symm).trans (hu 1 (zero_mul 1).symm).symm)

theorem primeZero (R : Type*) [CommRing R] :
    IsDomain R ↔ (⊥ : Ideal R).IsPrime := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨bot_ne_top,fun {_ _} he => h.eq_zero_or_eq_zero_of_mul_eq_zero he⟩
  · intro h
    exact ⟨⟨fun he => h.mem_or_mem he⟩,⟨0,1,fun e => h.one_notMem e.symm⟩⟩

def zd {R : Type*} [CommRing R] (x : R) : Prop := x ≠ 0 ∧ ∃ y ≠ 0, x*y = 0

theorem residues (R : Type*) [CommRing R] :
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

theorem nonideal (R : Type*) [CommRing R] :
    (∀ I : Ideal R, (I : Set R) ≠ {x | zd x}) ∧
    zd (2 : ZMod 6) ∧ zd (3 : ZMod 6) ∧ IsUnit ((2:ZMod 6)+3) ∧
    (2:ZMod 6)+3 ≠ 0 ∧ ¬zd ((2:ZMod 6)+3) ∧
    (∀ I : Ideal (ZMod 6), (I : Set (ZMod 6)) ≠ {x | zd x} ∪ {0}) := by
  obtain ⟨h,h2,h3,hu,hne,hnd⟩ := residues R
  refine ⟨h,h2,h3,hu,hne,hnd,?_⟩
  intro I he
  have a : (2 : ZMod 6) ∈ (I : Set (ZMod 6)) := by rw [he]; exact Or.inl h2
  have b : (3 : ZMod 6) ∈ (I : Set (ZMod 6)) := by rw [he]; exact Or.inl h3
  have c : (2:ZMod 6)+3 ∈ (I : Set (ZMod 6)) := I.add_mem a b
  rw [he] at c
  exact c.elim hnd hne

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

theorem halfCriteria {m : ℤ} {z : ℂ} (hm : ¬IsSquare m) (hz : z^2 = m) :
    let w := (1+z)/2
    w^2 = w + ((m:ℂ)-1)/4 ∧
    (∀ a b : ℚ, w^2 = a+b*w → a = ((m:ℚ)-1)/4 ∧ b = 1) ∧
    (closed w ↔ m % 4 = 1) ∧ (formsDomain w ↔ m % 4 = 1) := by
  intro w
  have hw : w^2 = w + ((m:ℂ)-1)/4 := by unfold w; linear_combination hz/4
  refine ⟨hw,?_,closureCriterion hm hz,halves hm hz⟩
  intro a b hab
  have hb : b = 1 := by
    by_contra hb
    have hc : (b:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb)
    apply irrationalRoot hm hz (2*((((m:ℚ)-1)/4-a)/(b-1))-1)
    push_cast
    field_simp
    unfold w at hab hw
    linear_combination 8*hw - 8*hab
  subst b
  refine ⟨?_,rfl⟩
  apply Rat.cast_injective (α := ℂ)
  push_cast at hab ⊢
  linear_combination hw - hab

theorem integerProducts {m : ℤ} {z : ℂ} (hz : z^2 = m) :
    formsDomain z ∧ ∀ a b c d : ℤ,
      ((a:ℂ)+b*z)*(c+d*z) = (a*c+m*b*d : ℤ) + (a*d+b*c : ℤ)*z := by
  refine ⟨integers hz,?_⟩
  intro a b c d
  push_cast
  linear_combination (b:ℂ)*d*hz

theorem matrixFailure (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    (∃ A B : Matrix (Fin n) (Fin n) F, A ≠ 0 ∧ B ≠ 0 ∧ A * B = 0) ∧
    ¬ IsDomain (Matrix (Fin n) (Fin n) F) := by
  refine ⟨matrix F n hn,?_⟩
  intro h
  obtain ⟨A,B,hA,hB,hAB⟩ := matrix F n hn
  exact mul_ne_zero hA hB hAB

theorem cancellationExercise (R : Type*) [CommRing R] [Nontrivial R] :
    (IsDomain R ↔ cancels R) ∧
    (cancels (ZMod 1) ∧ (1 : ZMod 1) = 0) ∧
    ((1 : Quaternion ℝ) ≠ 0 ∧ cancels (Quaternion ℝ) ∧
      ∃ i j : Quaternion ℝ, i*j ≠ j*i) :=
  ⟨cancelCriterion R,zeroRing,quaternion⟩

end Arche.QuadraticDomains
