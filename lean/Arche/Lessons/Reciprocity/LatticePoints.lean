import Mathlib
namespace Arche.Lessons.Reciprocity.LatticePoints
open Finset
variable {p q : ℕ} [P : Fact p.Prime] [Q : Fact q.Prime]

private def H (n : ℕ) := Ico 1 (n / 2).succ
private def S (p q : ℕ) := ∑ x ∈ H p, q*x/p

private lemma nz (d : p ≠ q) : (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact P.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes P.out Q.out).mpr d)

omit P in
private lemma small {x : ℕ} (hx : x ∈ H p) : 0 < x ∧ x < p := by
  simp [H] at hx
  omega

private lemma nonzero (d : p ≠ q) {x : ℕ} (hx : x ∈ H p) :
    (q*x : ZMod p) ≠ 0 := by
  apply mul_ne_zero (nz d)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (small hx).1 (small hx).2

-- Step 1. Fold each remainder into the lower half.
private lemma floors (hp : p ≠ 2) (hq : q ≠ 2) (d : p ≠ q) :
    legendreSym p q = (-1)^S p q := by
  have po := Nat.odd_iff.mp (P.out.odd_of_ne_two hp)
  have qo := Nat.odd_iff.mp (Q.out.odd_of_ne_two hq)
  let v (x : ℕ) := (q*x : ZMod p).val
  let r (x : ℕ) := min (v x) (p - v x)
  have bounds (x) (hx : x ∈ H p) : 0 < v x ∧ v x < p :=
    ⟨Nat.pos_of_ne_zero (by simpa [v] using nonzero d hx), ZMod.val_lt _⟩
  have maps : Set.MapsTo r ↑(H p) ↑(H p) := by
    intro x hx
    have := bounds x hx
    simp [r,H]
    omega
  have inj : Set.InjOn r ↑(H p) := by
    intro x hx y hy e
    have bx := bounds x hx
    have by' := bounds y hy
    unfold r at e
    have alt : v x = v y ∨ v x + v y = p := by omega
    rcases alt with a|a
    · have b := mul_left_cancel₀ (nz d) (ZMod.val_injective p a :
        (q*x : ZMod p) = q*y)
      simpa [ZMod.val_cast_of_lt (small hx).2, ZMod.val_cast_of_lt (small hy).2]
        using congrArg ZMod.val b
    · have b := congrArg (fun n : ℕ => (n : ZMod p)) a
      simp [v, ← mul_add, nz d] at b
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at b
      have xx := mem_Ico.mp (show x ∈ H p from hx)
      have yy := mem_Ico.mp (show y ∈ H p from hy)
      exact False.elim (Nat.not_dvd_of_pos_of_lt (by omega : 0 < x+y)
        (by omega : x+y < p) b)
  have rs : ∑ x ∈ H p, r x = ∑ x ∈ H p, x :=
    sum_nbij r maps inj (surjOn_of_injOn_of_card_le r maps inj le_rfl)
      (by intros; rfl)
  have point (x) (hx : x ∈ H p) :
      x % 2 = (q*x/p + r x + if p/2 < v x then 1 else 0) % 2 := by
    have a := congrArg (fun n => n % 2) (Nat.mod_add_div (q*x) p)
    change ((q*x)%p + p*(q*x/p))%2 = (q*x)%2 at a
    rw [Nat.add_mod, Nat.mul_mod p, po, Nat.mul_mod q x 2, qo] at a
    have b : v x = q*x%p := by simp [v, ← Nat.cast_mul, ZMod.val_natCast]
    have := bounds x hx
    unfold r
    simp only [one_mul, Nat.mod_mod] at a
    split <;> omega
  have t := Nat.ModEq.sum (s := H p) (n := 2) (f := id)
    (g := fun x => q*x/p + r x + if p/2 < v x then 1 else 0) point
  simp only [Nat.ModEq, id_eq, sum_add_distrib, rs, sum_boole, Nat.cast_id] at t
  rw [ZMod.gauss_lemma hp (by simpa using nz d), neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (S p q)]
  simp only [Int.cast_natCast]
  change (-1 : ℤ) ^ ((#((H p).filter fun x => p/2 < v x))%2) = _
  unfold S
  congr 1
  omega

-- Step 2. A column is an initial interval, with no point on the line.
private lemma column (d : p ≠ q) (x) (hx : x ∈ H p) :
    q*x/p = ∑ y ∈ H q, if p*y < q*x then 1 else 0 := by
  have np : ¬ p ∣ q*x := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
    exact nonzero d hx
  have bound : q*x/p ≤ q/2 := by
    have a := Nat.mul_le_mul_left q (show 2*x ≤ p by have := mem_Ico.mp hx; omega)
    have b := Nat.div_mul_le_self (q*x) p
    have c : 2*(q*x/p) ≤ q := by
      apply le_of_mul_le_mul_right _ P.out.pos
      nlinarith
    omega
  have eq : ((H q).filter fun y => p*y < q*x) = Ico 1 (q*x/p+1) := by
    ext y
    have ne : p*y ≠ q*x := fun e => np ⟨y,e.symm⟩
    have := Nat.le_div_iff_mul_le P.out.pos (x := y) (y := q*x)
    rw [mul_comm y] at this
    simp only [mem_filter,H,mem_Ico]
    omega
  rw [sum_boole, eq, Nat.card_Ico]
  simp

/-- nt.reciprocity.reciprocity.proof-lattice-points -/
theorem reciprocity (hp : p ≠ 2) (hq : q ≠ 2) (d : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1)^((p/2)*(q/2)) := by
  have rectangle : S p q + S q p = p/2 * (q/2) := by
    unfold S
    rw [sum_congr rfl (column d), sum_congr rfl (column d.symm),
      sum_comm (s := H q), ← sum_add_distrib]
    calc
      _ = ∑ x ∈ H p, ∑ _y ∈ H q, (1 : ℕ) := by
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        have ne : p*y ≠ q*x := by
          intro e
          have b : p ∣ q*x := ⟨y,e.symm⟩
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul] at b
          exact nonzero d hx b
        split_ifs <;> omega
      _ = _ := by simp [H]
  rw [floors hq hp d.symm, floors hp hq d, ← pow_add, add_comm, rectangle]
end Arche.Lessons.Reciprocity.LatticePoints
