import Mathlib

namespace Arche.Lessons.Reciprocity.Jacobi

open ZMod

def e (n : ℕ) := (n-1)/2
def f (n : ℕ) := (n^2-1)/8

private lemma residues (n : ℕ) (h : Odd n) :
    n^2 % 8 = 1 ∧ (f n % 2 = 0 ↔ n%8 = 1 ∨ n%8 = 7) := by
  let k := n/8
  let r := n%8
  have form : n^2 = 16*(4*k^2+k*r)+r^2 := by
    conv => lhs; rw [show n = 8*k+r by unfold k r; omega]
    ring
  rw [Nat.odd_iff] at h
  have cases : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by unfold r; omega
  unfold f
  rcases cases with a|a|a|a <;> rw [a] at form <;> omega

-- For k = 2 or 8, the cross term after division is k*u*v.
private lemma parity {x y k : ℕ} (hk : 0 < k) (even : Even k)
    (hx : x%k = 1) (hy : y%k = 1) :
    (-1 : ℤ)^((x*y-1)/k) = (-1)^((x-1)/k)*(-1)^((y-1)/k) := by
  let u := x/k
  let v := y/k
  have a : x = 1+k*u := by simpa [hx,u] using (Nat.mod_add_div x k).symm
  have b : y = 1+k*v := by simpa [hy,v] using (Nat.mod_add_div y k).symm
  have ab : x*y = 1+k*(k*u*v+(u+v)) := by rw [a,b]; ring
  rw [ab,a,b]
  simp only [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hk, pow_add,
    ((even.mul_right u).mul_right v).neg_one_pow, one_mul]

private lemma signE {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    (-1 : ℤ)^e (a*b) = (-1)^e a * (-1)^e b :=
  parity (by decide) (by decide) (Nat.odd_iff.mp ha) (Nat.odd_iff.mp hb)

private lemma signF {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    (-1 : ℤ)^f (a*b) = (-1)^f a * (-1)^f b := by
  unfold f
  rw [mul_pow]
  exact parity (by decide) (by decide) (residues a ha).1 (residues b hb).1

private lemma halves {n : ℕ} (h : Odd n) : e n = n/2 := by
  rw [Nat.odd_iff] at h
  unfold e
  omega

private lemma twoSign {n : ℕ} (h : Odd n) :
    (-1 : ℤ)^f n = if n%8 = 1 ∨ n%8 = 7 then 1 else -1 := by
  simp only [← (residues n h).2]
  split
  · exact (Nat.even_iff.mpr ‹_›).neg_one_pow
  · exact (Nat.odd_iff.mpr (by omega : f n % 2 = 1)).neg_one_pow

/-- nt.reciprocity.jacobi.proof (a) and (b), including the classes modulo eight. -/
theorem supplements (n : ℕ) (h : Odd n) :
    jacobiSym (-1) n = (-1)^e n ∧ jacobiSym 2 n = (-1)^f n ∧
    jacobiSym 2 n = if n%8 = 1 ∨ n%8 = 7 then 1 else -1 := by
  suffices H : jacobiSym (-1) n = (-1)^e n ∧ jacobiSym 2 n = (-1)^f n from
    ⟨H.1,H.2,H.2.trans (twoSign h)⟩
  induction n using Nat.recOnMul with
  | zero => simp at h
  | one => simp [jacobiSym.one_right,e,f]
  | prime p hp =>
    let _ : Fact p.Prime := ⟨hp⟩
    have ne : p ≠ 2 := by rw [Nat.odd_iff] at h; omega
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      legendreSym.at_neg_one ne, legendreSym.at_two ne,
      χ₄_eq_neg_one_pow (Nat.odd_iff.mp h), halves h, twoSign h,
      χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp h]
    simp
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp h
    rw [jacobiSym.mul_right' _ ha.pos.ne' hb.pos.ne',
        jacobiSym.mul_right' _ ha.pos.ne' hb.pos.ne', signE ha hb, signF ha hb]
    exact ⟨congrArg₂ _ (ia ha).1 (ib hb).1, congrArg₂ _ (ia ha).2 (ib hb).2⟩

private def PairLaw (m n : ℕ) : Prop :=
  jacobiSym m n * jacobiSym n m = (-1)^(e m * e n)

private lemma flip {m n : ℕ} (h : PairLaw m n) : PairLaw n m := by
  unfold PairLaw at *
  rwa [mul_comm, Nat.mul_comm]

private lemma combine {a b n : ℕ} (ha : Odd a) (hb : Odd b)
    (x : PairLaw a n) (y : PairLaw b n) : PairLaw (a*b) n := by
  unfold PairLaw at *
  rw [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_right' _ ha.pos.ne' hb.pos.ne',
    pow_mul, signE ha hb, mul_pow, ← pow_mul, ← pow_mul, ← x, ← y]
  ring

/-- nt.reciprocity.jacobi.proof (c), expanding each argument into prime factors. -/
theorem reciprocity (m n : ℕ) (hm : Odd m) (hn : Odd n) (co : m.Coprime n) :
    jacobiSym m n * jacobiSym n m = (-1)^(e m * e n) := by
  change PairLaw m n
  induction m using Nat.recOnMul with
  | zero => simp at hm
  | one => simp [PairLaw,e,jacobiSym.one_left,jacobiSym.one_right]
  | mul a b ia ib =>
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp hm
    obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_left.mp co
    exact combine ha hb (ia ha ca) (ib hb cb)
  | prime p hp =>
    induction n using Nat.recOnMul with
    | zero => simp at hn
    | one => simp [PairLaw,e,jacobiSym.one_left,jacobiSym.one_right]
    | mul a b ia ib =>
      obtain ⟨ha,hb⟩ := Nat.odd_mul.mp hn
      obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_right.mp co
      exact flip (combine ha hb (flip (ia ha ca)) (flip (ib hb cb)))
    | prime q hq =>
      let _ : Fact p.Prime := ⟨hp⟩
      let _ : Fact q.Prime := ⟨hq⟩
      unfold PairLaw
      rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym, halves hm, halves hn]
      rw [Nat.odd_iff] at hm hn
      exact legendreSym.quadratic_reciprocity (by omega) (by omega)
        ((Nat.coprime_primes hp hq).mp co)

/-- nt.reciprocity.eg-jacobi -/
theorem example9907 : Nat.Prime 9907 ∧ jacobiSym 1001 9907 = -1 ∧
    ¬ IsSquare (1001 : ZMod 9907) := by
  have prime : Nat.Prime 9907 := by norm_num
  let _ : Fact (Nat.Prime 9907) := ⟨prime⟩
  have h : jacobiSym 1001 9907 = -1 := calc
    _ = jacobiSym 9907 1001 := jacobiSym.quadratic_reciprocity_one_mod_four
      (a := 1001) (b := 9907) (by decide) (by rw [Nat.odd_iff])
    _ = jacobiSym 898 1001 := jacobiSym.mod_left' (by decide)
    _ = jacobiSym 2 1001 * jacobiSym 449 1001 := jacobiSym.mul_left 2 449 _
    _ = jacobiSym 449 1001 := by rw [(supplements 1001 (by rw [Nat.odd_iff])).2.2, ite_eq_left (by decide), one_mul]
    _ = jacobiSym 1001 449 := jacobiSym.quadratic_reciprocity_one_mod_four
      (a := 449) (b := 1001) (by decide) (by rw [Nat.odd_iff])
    _ = jacobiSym 103 449 := jacobiSym.mod_left' (by decide)
    _ = jacobiSym 449 103 := jacobiSym.quadratic_reciprocity_one_mod_four'
      (a := 103) (b := 449) (by rw [Nat.odd_iff]) (by decide)
    _ = jacobiSym 37 103 := jacobiSym.mod_left' (by decide)
    _ = jacobiSym 103 37 := jacobiSym.quadratic_reciprocity_one_mod_four
      (a := 37) (b := 103) (by decide) (by rw [Nat.odd_iff])
    _ = jacobiSym 29 37 := jacobiSym.mod_left' (by decide)
    _ = jacobiSym 37 29 := jacobiSym.quadratic_reciprocity_one_mod_four
      (a := 29) (b := 37) (by decide) (by rw [Nat.odd_iff])
    _ = jacobiSym 8 29 := jacobiSym.mod_left' (by decide)
    _ = jacobiSym 2 29 ^ 3 := jacobiSym.pow_left 2 3 _
    _ = -1 := by rw [(supplements 29 (by rw [Nat.odd_iff])).2.2]; decide
  refine ⟨prime,h,?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  simpa using (legendreSym.eq_neg_one_iff 9907).mp h

/-- nt.reciprocity.jacobi.proof, all three laws. -/
theorem laws (m n : ℕ) (hm : Odd m) (hn : Odd n) :
    jacobiSym (-1) n = (-1)^e n ∧ jacobiSym 2 n = (-1)^f n ∧
    (jacobiSym 2 n = if n%8 = 1 ∨ n%8 = 7 then 1 else -1) ∧
    (m.Coprime n → jacobiSym m n * jacobiSym n m = (-1)^(e m * e n)) :=
  ⟨(supplements n hn).1, (supplements n hn).2.1, (supplements n hn).2.2,
    reciprocity m n hm hn⟩

end Arche.Lessons.Reciprocity.Jacobi
