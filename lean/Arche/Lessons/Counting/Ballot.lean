import Mathlib
import Arche.Lessons.Counting.Cycle

namespace Arche.Lessons.Counting.Ballot
open Finset Arche.Lessons.Counting.Cycle
open scoped Classical
noncomputable section

variable {m a : ℕ} [NeZero m]

abbrev Orders (m a : ℕ) := {S : Finset (ZMod m) // S.card = a}

def vote (S : Orders m a) (i : ℤ) : ℤ :=
  if (i : ZMod m) ∈ S.val then 1 else -1

lemma total (S : Orders m a) :
    ∑ i ∈ range m, vote S i = 2*(a : ℤ)-m := by
  let f (z : ZMod m) : ℤ := if z ∈ S.val then 1 else -1
  have reindex : ∑ i ∈ range m, vote S i = ∑ z, f z := by
    refine sum_bij (fun (i : ℕ) _ => (i : ZMod m)) (by simp) ?_ ?_ ?_
    · intro i hi j hj e
      apply_fun ZMod.val at e
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi),
        Nat.mod_eq_of_lt (mem_range.mp hj)] using e
    · intro z _
      exact ⟨z.val, mem_range.mpr z.val_lt, ZMod.natCast_zmod_val z⟩
    · intro i _
      simp [vote, f]
  rw [reindex]
  have rewriteF (z : ZMod m) : f z = 2*(if z ∈ S.val then 1 else 0 : ℤ)-1 := by
    unfold f
    split <;> decide
  simp_rw [rewriteF]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp [S.property, ZMod.card]

def rotate (j : ℤ) : Orders m a ≃ Orders m a :=
  (Equiv.subRight (j : ZMod m)).finsetCongr.subtypeEquiv (by
    intro S
    simp [Equiv.finsetCongr_apply])

omit [NeZero m] in
lemma rotated (j : ℤ) (S : Orders m a) :
    Good (vote (rotate j S)) m 0 ↔ Good (vote S) m j := by
  have v (i : ℤ) : vote (rotate j S) i = vote S (j+i) := by
    have e : (i : ZMod m) ∈ (rotate j S).val ↔ (↑(j+i) : ZMod m) ∈ S.val := by
      change _ ∈ S.val.map (Equiv.subRight (j : ZMod m)).toEmbedding ↔ _
      simp [add_comm]
    simp only [vote, e]
  simp only [Good, zero_add, v]

def winners (m a : ℕ) [NeZero m] :=
  univ.filter (fun S : Orders m a => Good (vote S) m 0)

lemma columns (j : ℕ) :
    (∑ S : Orders m a, if Good (vote S) m j then 1 else 0 : ℕ) =
    (winners m a).card := by
  simp_rw [← rotated (j : ℤ)]
  rw [Equiv.sum_comp (rotate (m := m) (a := a) j)
    (fun S => if Good (vote S) m 0 then (1 : ℕ) else 0)]
  simp [winners]

lemma rows (b : ℕ) (h : b < a) (hm : m = a+b) (S : Orders m a) :
    (∑ j ∈ range m, if Good (vote S) m j then 1 else 0 : ℕ) = a-b := by
  have periodic (j : ℤ) : vote S (j+m) = vote S j := by simp [vote]
  have unit (j : ℤ) : vote S j = 1 ∨ vote S j = -1 := by unfold vote; split <;> simp
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one,
    rotations _ _ _ periodic unit (total S) (by omega)]
  omega

lemma ordersCard (m a : ℕ) [NeZero m] : Fintype.card (Orders m a) = m.choose a := by
  have e : univ.filter (fun S : Finset (ZMod m) => S.card = a) =
      powersetCard a univ := by ext; simp
  rw [Fintype.card_subtype, e, card_powersetCard, card_univ, ZMod.card]

/-- comb.count.ballot.proof. A subset records the positions of A's votes. -/
theorem ballot (a b : ℕ) (h : a > b) :
    letI : NeZero (a+b) := ⟨by omega⟩
    ((winners (a+b) a).card : ℚ) = ((a : ℚ)-b)/(a+b) * (a+b).choose a := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  have pairs : (a+b)*(winners (a+b) a).card = (a+b).choose a * (a-b) := by
    have E := sum_comm (s := range (a+b)) (t := (univ : Finset (Orders (a+b) a)))
      (f := fun j S => if Good (vote S) (a+b) (j : ℕ) then (1 : ℕ) else 0)
    simp_rw [columns, rows b h rfl] at E
    simpa only [sum_const, smul_eq_mul, card_range, card_univ, ordersCard] using E
  have E := congrArg (Nat.cast (R := ℚ)) pairs
  push_cast [Nat.cast_sub h.le] at E
  have pos : (0 : ℚ) < a+b := by
    have : 0 < a := by omega
    positivity
  field_simp
  linarith
end
end Arche.Lessons.Counting.Ballot
