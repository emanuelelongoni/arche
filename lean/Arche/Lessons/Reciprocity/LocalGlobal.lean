import Mathlib

namespace Arche.Lessons.Reciprocity.LocalGlobal

open ZMod Polynomial

private lemma splitSquare {a : ℤ} (ha : ¬IsSquare a) :
    ∃ (s : ℕ) (d : ℤ), 0 < s ∧ a = (s : ℤ)^2*d ∧ d ≠ 1 ∧
      ∀ p : ℕ, p.Prime → ¬ p^2 ∣ d.natAbs := by
  have pos : 0 < a.natAbs := by
    have : a ≠ 0 := by rintro rfl; simp at ha
    omega
  let P := fun t : ℕ => t^2 ∣ a.natAbs
  let s := Nat.findGreatest P a.natAbs
  have one : P 1 := by simp [P]
  have hs : 1 ≤ s := Nat.le_findGreatest pos one
  have div : s^2 ∣ a.natAbs := Nat.findGreatest_spec (P := P) pos one
  obtain ⟨d,hd⟩ := Int.natCast_dvd.mpr div
  rw [Nat.cast_pow] at hd
  refine ⟨s,d,hs,hd,?_,?_⟩
  · rintro rfl
    exact ha ⟨s, by simpa [sq] using hd⟩
  intro p hp h
  have bigger : (s*p)^2 ∣ a.natAbs := by
    rw [hd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_pow]
    exact mul_dvd_mul_left _ h
  have bound := (Nat.le_self_pow (by decide : 2 ≠ 0) (s*p)).trans (Nat.le_of_dvd pos bigger)
  have max : s*p ≤ s := Nat.le_findGreatest (P := P) bound bigger
  exact (show s < s*p by nlinarith [hp.one_lt]).not_ge max

-- Use modulus eight at index two. Extra primes dividing a retain their original prescription.
private lemma prescribe (T : Finset ℕ) (ht : 2 ∈ T) (pr : ∀ p ∈ T, Nat.Prime p)
    (b : ℕ) (hb : b%2 = 1) (c : ℕ → ℕ) (hc : ∀ p ∈ T, p ≠ 2 → ¬ p ∣ c p) :
    ∃ n : ℕ, Odd n ∧ n%8 = b%8 ∧ (∀ p ∈ T, ¬p ∣ n) ∧
      ∀ p ∈ T, p ≠ 2 → n ≡ c p [MOD p] := by
  let M := fun p : ℕ => if p = 2 then 8 else p
  let A := fun p : ℕ => if p = 2 then b else c p
  have nz : ∀ p ∈ T, M p ≠ 0 := by
    intro p h
    unfold M
    split
    · decide
    · exact (pr p h).ne_zero
  have pair : (T : Set ℕ).Pairwise (Function.onFun Nat.Coprime M) := by
    intro p hp q hq ne
    have h := (Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne
    change (M p).Coprime (M q)
    by_cases ep : p = 2
    · subst p
      simpa [M, Ne.symm ne] using h.pow_left 3
    by_cases eq : q = 2
    · subst q
      simpa [M, ep] using h.pow_right 3
    simpa [M,ep,eq] using h
  obtain ⟨n,h⟩ := Nat.chineseRemainderOfFinset A M T nz pair
  have rem : n ≡ b [MOD 8] := by simpa [A,M] using h 2 ht
  have rest : ∀ p ∈ T, p ≠ 2 → n ≡ c p [MOD p] := by
    intro p hp ne
    simpa [A,M,ne] using h p hp
  change n%8 = b%8 at rem
  refine ⟨n,Nat.odd_iff.mpr (by omega),rem,?_,rest⟩
  intro p hp
  by_cases e : p = 2
  · subst p; omega
  exact mt ((rest p hp e).dvd_iff (dvd_refl p)).mp (hc p hp e)

private lemma allOne (n m : ℕ) (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → jacobiSym p n = 1) : jacobiSym m n = 1 := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one => simp [jacobiSym.one_left]
  | prime_mul p a hp ih =>
    rw [Nat.cast_mul, jacobiSym.mul_left, h p hp (dvd_mul_right ..), one_mul]
    exact ih (right_ne_zero_of_mul hm) (fun q hq d => h q hq (dvd_mul_of_dvd_right d _))

private lemma detect (d : ℤ) (nz : d ≠ 0) (ne : d ≠ 1)
    (sf : ∀ p : ℕ, p.Prime → ¬ p^2 ∣ d.natAbs)
    (T : Finset ℕ) (ht : 2 ∈ T) (pr : ∀ p ∈ T, Nat.Prime p)
    (inc : ∀ p : ℕ, p.Prime → p ∣ d.natAbs → p ∈ T) :
    ∃ n : ℕ, Odd n ∧ (∀ p ∈ T, ¬p ∣ n) ∧ jacobiSym d n = -1 := by
  by_cases ex : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ d.natAbs
  · obtain ⟨r,hr,odd,dr⟩ := ex
    let _ : Fact r.Prime := ⟨hr⟩
    obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod r)
      (by rw [ringChar.eq (ZMod r) r]; exact odd)
    let c := fun p : ℕ => if p = r then x.val else 1
    have hc : ∀ p ∈ T, p ≠ 2 → ¬p ∣ c p := by
      intro p hp _
      unfold c
      split
      · subst p
        rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
        rintro rfl
        simp at hx
      · exact (pr p hp).not_dvd_one
    obtain ⟨n,ho,h8,avoid,rest⟩ := prescribe T ht pr 1 rfl c hc
    refine ⟨n,ho,avoid,?_⟩
    change n%8 = 1 at h8
    have h4 : n%4 = 1 := by omega
    have sign := (jacobiSym.at_neg_one ho).trans (χ₄_nat_one_mod_four h4)
    have two : jacobiSym 2 n = 1 := by
      rw [jacobiSym.at_two ho, χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp ho, h8]; decide
    have swap (p : ℕ) (hp : p.Prime) (dp : p ∣ d.natAbs) (op : p ≠ 2) :
        jacobiSym p n = jacobiSym (c p) p := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left op)) h4]
      apply jacobiSym.mod_left'
      exact_mod_cast (show n%p = c p%p from rest p (inc p hp dp) op)
    have bad : jacobiSym r n = -1 := by
      rw [swap r hr dr odd, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']
      simpa [c] using hx
    obtain ⟨m,hm⟩ := dr
    have good : jacobiSym m n = 1 := by
      apply allOne n m (by intro h; rw [h,mul_zero] at hm; omega)
      intro p hp dp
      by_cases ep : p = 2
      · subst p; simpa using two
      have er : p ≠ r := by
        rintro rfl
        apply sf p hp
        rw [hm,sq]
        exact mul_dvd_mul_left _ dp
      rw [swap p hp (by rw [hm]; exact dvd_mul_of_dvd_right dp _) ep]
      simp [c,er,jacobiSym.one_left]
    have abs : jacobiSym d.natAbs n = -1 := by
      rw [hm,Nat.cast_mul,jacobiSym.mul_left,bad,good,mul_one]
    rcases (show d = (d.natAbs : ℤ) ∨ d = -1*(d.natAbs : ℤ) by omega) with h|h
    · exact (congrArg (fun z => jacobiSym z n) h).trans abs
    · rw [h,jacobiSym.mul_left,sign,one_mul]; exact abs
  · have only (p : ℕ) (hp : p.Prime) (dp : p ∣ d.natAbs) : p = 2 :=
      by_contra fun h => ex ⟨p,hp,h,dp⟩
    have small : d.natAbs = 1 ∨ d.natAbs = 2 := by
      by_cases h : d.natAbs = 1
      · exact .inl h
      obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd h
      rw [only p hp dp] at dp
      obtain ⟨m,hm⟩ := dp
      by_cases e : m = 1
      · omega
      obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd e
      rw [only q hq (by rw [hm]; exact dvd_mul_of_dvd_right dq _)] at dq
      exfalso
      apply sf 2 Nat.prime_two
      rw [hm,sq]
      exact mul_dvd_mul_left _ dq
    let b := if d = -1 then 3 else 5
    obtain ⟨n,ho,h8,avoid,_⟩ := prescribe T ht pr b (by unfold b; split <;> decide)
      (fun _ => 1) (fun p hp _ => (pr p hp).not_dvd_one)
    refine ⟨n,ho,avoid,?_⟩
    by_cases hd : d = -1
    · simp [b,hd] at h8
      rw [hd,jacobiSym.at_neg_one ho,χ₄_nat_three_mod_four (by omega)]
    simp [b,hd] at h8
    have two : jacobiSym 2 n = -1 := by
      rw [jacobiSym.at_two ho,χ₈_nat_eq_if_mod_eight,Nat.odd_iff.mp ho,h8]; decide
    rcases (show d = 2 ∨ d = -1*2 by omega) with h|h
    · rwa [h]
    · rw [h,jacobiSym.mul_left,jacobiSym.at_neg_one ho,χ₄_nat_one_mod_four (by omega),two,one_mul]


/-- nt.reciprocity.local-global-square.proof, including finite exceptions. -/
theorem obstruction {a : ℤ} (ha : ¬IsSquare a) (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ¬ IsSquare (a : ZMod p) := by
  obtain ⟨s,d,_,eq,ne,sf⟩ := splitSquare ha
  have nz : a ≠ 0 := by rintro rfl; simp at ha
  have nd : d ≠ 0 := by intro h; simp [h,nz] at eq
  let T := insert 2 (a.natAbs.primeFactors ∪ S.filter Nat.Prime)
  have pr : ∀ p ∈ T, Nat.Prime p := by
    intro p h
    simp only [T,Finset.mem_insert,Finset.mem_union,Finset.mem_filter,Nat.mem_primeFactors] at h
    rcases h with rfl|h|h
    · exact Nat.prime_two
    · exact h.1
    · exact h.2
  have inc (p : ℕ) (hp : p.Prime) (dp : p ∣ a.natAbs) : p ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,dp,by omega⟩))
  have form : a.natAbs = s^2*d.natAbs := by
    rw [eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  obtain ⟨n,_,avoid,neg⟩ := detect d nd ne sf T (by simp [T]) pr
    (fun p hp dp => inc p hp (by rw [form]; exact dvd_mul_of_dvd_right dp _))
  have co : a.natAbs.Coprime n := Nat.coprime_of_dvd fun p hp dp => avoid p (inc p hp dp)
  have cs : s.Coprime n := co.of_dvd_left (by
    rw [form]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  have gcd : Int.gcd s n = 1 := by simpa [Int.gcd,Nat.Coprime] using cs
  have bad : jacobiSym a n = -1 := by
    rw [eq,jacobiSym.mul_left,jacobiSym.sq_one' gcd,neg,one_mul]
  obtain ⟨p,hp,dp,j⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one bad
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at j
  refine ⟨p,hp,?_,(legendreSym.eq_neg_one_iff p).mp j⟩
  intro h
  exact avoid p (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨h,hp⟩))) dp

/-- nt.reciprocity.local-global-square.proof, both directions. -/
theorem localGlobal (a : ℤ) :
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, (x : ZMod p)^2 = a) ↔ ∃ b : ℤ, a = b^2 := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨p,hp,_,no⟩ := obstruction (a := a) (by simpa [IsSquare,sq] using bad) ∅
    obtain ⟨x,hx⟩ := h p hp
    exact no ⟨x, by rw [← sq,hx]⟩
  · rintro ⟨b,rfl⟩ p _
    exact ⟨b,by simp⟩


private lemma modThree : ¬IsSquare (2 : ZMod 3) := by
  rintro ⟨x,h⟩
  fin_cases x <;> revert h <;> decide

private lemma reduceThree {n : ℕ} (h : 3 ∣ n) : ¬IsSquare (2 : ZMod n) := by
  intro hs
  apply modThree
  simpa only [map_ofNat] using hs.map (ZMod.castHom h (ZMod 3))

/-- nt.reciprocity.false-jacobi-square.witness -/
theorem fifteen : Odd (15 : ℕ) ∧ 0 < (15 : ℕ) ∧ Nat.Coprime 2 15 ∧
    jacobiSym 2 15 = 1 ∧ ¬ IsSquare (2 : ZMod 15) ∧
    jacobiSym 2 9 = 1 ∧ ¬ IsSquare (2 : ZMod 9) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have five : ¬IsSquare (2 : ZMod 5) := by
    rintro ⟨x,h⟩
    fin_cases x <;> revert h <;> decide
  have a : jacobiSym 2 3 = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff]
    simpa using modThree
  have b : jacobiSym 2 5 = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff]
    simpa using five
  refine ⟨by rw [Nat.odd_iff],by decide,by decide,?_,reduceThree (by decide),?_,
    reduceThree (by decide)⟩
  · rw [show 15 = 3*5 by decide,jacobiSym.mul_right,a,b]; decide
  · rw [show 9 = 3*3 by decide,jacobiSym.mul_right,a]; decide

noncomputable def poly : ℤ[X] := (X^2+C 1)*(X^2-C 2)*(X^2+C 2)

private lemma roots (p : ℕ) (hp : p.Prime) :
    ∃ x : ZMod p, poly.eval₂ (Int.castRingHom _) x = 0 := by
  by_cases e : p = 2
  · subst p
    refine ⟨1,?_⟩
    simp [poly,eval₂_mul,show (1 : ZMod 2)+1 = 0 by decide]
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : IsSquare (-1 : ZMod p)
  · obtain ⟨x,hx⟩ := h
    exact ⟨x, by simp [poly,eval₂_mul,sq,← hx]⟩
  by_cases k : IsSquare (2 : ZMod p)
  · obtain ⟨x,hx⟩ := k
    exact ⟨x, by simp [poly,eval₂_mul,sq,← hx]⟩
  have a : legendreSym p (-1) = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using h)
  have b : legendreSym p 2 = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using k)
  have c : legendreSym p (-2) = 1 := by
    rw [show (-2 : ℤ) = -1*2 by decide, legendreSym.mul,a,b]; decide
  have nz : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne,← legendreSym.eq_zero_iff,c]; decide
  obtain ⟨x,hx⟩ := (legendreSym.eq_one_iff p nz).mp c
  push_cast at hx
  exact ⟨x, by simp [poly,eval₂_mul,sq,← hx]⟩

/-- nt.reciprocity.false-root-modulo-every-prime.witness -/
theorem polynomialWitness : poly.natDegree = 6 ∧
    (∀ x : ℚ, poly.eval₂ (Int.castRingHom ℚ) x ≠ 0) ∧
    ∀ p : ℕ, p.Prime → ∃ x : ℤ, ((poly.eval x : ℤ) : ZMod p) = 0 := by
  refine ⟨?_,?_,?_⟩
  · have a : (X^2+C (1 : ℤ)) ≠ 0 := fun h => by
      have := natDegree_X_pow_add_C (r := (1 : ℤ)) (n := 2); rw [h,natDegree_zero] at this; contradiction
    have b : (X^2-C (2 : ℤ)) ≠ 0 := fun h => by
      have := natDegree_X_pow_sub_C (n := 2) (2 : ℤ); rw [h,natDegree_zero] at this; contradiction
    have c : (X^2+C (2 : ℤ)) ≠ 0 := fun h => by
      have := natDegree_X_pow_add_C (r := (2 : ℤ)) (n := 2); rw [h,natDegree_zero] at this; contradiction
    rw [poly,natDegree_mul (mul_ne_zero a b) c,natDegree_mul a b,
      natDegree_X_pow_add_C,natDegree_X_pow_sub_C,natDegree_X_pow_add_C]
  · intro x
    have no : ¬IsSquare (2 : ℚ) := by
      exact_mod_cast (mt Rat.isSquare_natCast_iff.mp (Nat.prime_iff.mp Nat.prime_two).not_isSquare)
    have ne : x^2-2 ≠ 0 := fun h => no ⟨x,by rw [← sq,sub_eq_zero.mp h]⟩
    simpa [poly,eval₂_mul] using mul_ne_zero
      (mul_ne_zero (show x^2+1 ≠ 0 by positivity) ne) (show x^2+2 ≠ 0 by positivity)
  · intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    refine ⟨x.cast,?_⟩
    change Int.castRingHom (ZMod p) (poly.eval _) = 0
    simp only [← eval₂_at_apply,Int.coe_castRingHom,ZMod.intCast_zmod_cast]
    exact hx


end Arche.Lessons.Reciprocity.LocalGlobal
