import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.FiveChairs.Claim5

/-!
Certificate for the claim `m5` of `dev.grp.permutations.transposition-graph.five-chairs`, stated in
the problem "Ann and Ben".

`P` is the set of the `n` persons. The chairs are written `0, ..., n - 1`, the elements of `Fin n`.
A seating is a bijection `p` from the persons to the chairs: `p x` is the chair of the person `x`.
-/

open Equiv

/-- The seating after `p` when all move on by one chair, and from the last chair to the first. -/
def moveOn {n : ℕ} {P : Type*} (p : P ≃ Fin n) : P ≃ Fin n := p.trans (finRotate n)

/-- The seating after `p` when the persons `a` and `b` exchange their chairs, wherever they sit. -/
def exchange {n : ℕ} {P : Type*} [DecidableEq P] (a b : P) (p : P ≃ Fin n) : P ≃ Fin n :=
  (swap a b).trans p

/-- One allowed move leads from the seating `p` to `q`. -/
def Move {n : ℕ} {P : Type*} [DecidableEq P] (a b : P) (p q : P ≃ Fin n) : Prop :=
  q = moveOn p ∨ q = exchange a b p

/-- The seating after `p` when `a` and `b` have exchanged their chairs or not, as `e` says, and all
have moved on by `k` chairs. -/
def seat {n : ℕ} {P : Type*} [DecidableEq P] (a b : P) (p : P ≃ Fin n) (e : Bool) (k : ℕ) :
    P ≃ Fin n :=
  (if e then swap a b else 1).trans (p.trans (finRotate n ^ k))

/-- After `k` moves by one chair the person from the chair `i` sits on the chair `i + k`, counted
round the table. -/
theorem rotate_pow {n : ℕ} (k : ℕ) (i : Fin n) : ((finRotate n ^ k) i : ℕ) = (i + k) % n := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt i.2).symm
  | succ k ih =>
    have := i.neZero
    rw [pow_succ', Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod,
      add_assoc]

/-- Moving on `n` times leads back. -/
theorem rotate_pow_mod {n : ℕ} (k : ℕ) : finRotate n ^ (k % n) = finRotate n ^ k := by
  ext i
  rw [rotate_pow, rotate_pow, Nat.add_mod_mod]

section

variable {n : ℕ} {P : Type*} [DecidableEq P] {a b : P} (p : P ≃ Fin n)

/-- What moving on does to `seat`. -/
theorem moveOn_seat (e : Bool) (k : ℕ) : moveOn (seat a b p e k) = seat a b p e (k + 1) := by
  ext x
  simp [moveOn, seat, pow_succ']

/-- What the exchange does to `seat`. -/
theorem exchange_seat (e : Bool) (k : ℕ) : exchange a b (seat a b p e k) = seat a b p (!e) k := by
  ext x
  cases e <;> simp [exchange, seat]

/-- The reachable seatings are the seatings `seat a b p e k`. -/
theorem reachable_iff (q : P ≃ Fin n) :
    Relation.ReflTransGen (Move a b) p q ↔ ∃ e k, q = seat a b p e k := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨false, 0, by ext x; simp [seat]⟩
    | tail _ hm ih =>
      obtain ⟨e, k, rfl⟩ := ih
      rcases hm with rfl | rfl
      · exact ⟨e, k + 1, moveOn_seat p e k⟩
      · exact ⟨!e, k, exchange_seat p e k⟩
  · have h0 : ∀ e, Relation.ReflTransGen (Move a b) p (seat a b p e 0) := by
      have h : seat a b p false 0 = p := by ext x; simp [seat]
      intro e
      cases e
      · rw [h]
      · refine .single (.inr ?_)
        conv_rhs => rw [← h]
        exact (exchange_seat p false 0).symm
    rintro ⟨e, k, rfl⟩
    induction k with
    | zero => exact h0 e
    | succ k ih => exact ih.tail (.inl (moveOn_seat p e k).symm)

/-- For different persons `a`, `b` and a third person the seatings `seat a b p e k` with `k < n` are
all different. -/
theorem seat_injective (hab : a ≠ b) {c : P} (hca : c ≠ a) (hcb : c ≠ b) :
    Function.Injective fun x : Bool × Fin n => seat a b p x.1 x.2 := by
  rintro ⟨e, k⟩ ⟨f, l⟩ h
  have hc : ∀ e k, seat a b p e k c = (finRotate n ^ k) (p c) := by
    intro e k
    cases e <;> simp [seat, swap_apply_of_ne_of_ne hca hcb]
  -- the third person shows how far all have moved
  have h1 : (k : ℕ) = l := by
    have h2 := Equiv.congr_fun h c
    simp only [hc] at h2
    have h3 := congrArg Fin.val h2
    rw [rotate_pow, rotate_pow] at h3
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ h3) k.2 l.2
  obtain rfl : k = l := Fin.ext h1
  -- the first person shows whether the two have exchanged
  have h4 := Equiv.congr_fun h a
  cases e <;> cases f <;> simp [seat, hab, hab.symm] at h4 ⊢

end

/-- From each seating exactly `2 n` seatings can be reached. -/
theorem card_reachable {n : ℕ} {P : Type*} [DecidableEq P] (hn : 3 ≤ n) {a b : P} (hab : a ≠ b)
    (p : P ≃ Fin n) : Nat.card {q // Relation.ReflTransGen (Move a b) p q} = 2 * n := by
  have : Fintype P := Fintype.ofEquiv _ p.symm
  have hP : Fintype.card P = n := by rw [Fintype.card_congr p, Fintype.card_fin]
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b} : Finset P) := by
    by_contra! h
    have h1 := Finset.card_le_card (fun x _ => h x : Finset.univ ⊆ ({a, b} : Finset P))
    have h2 := Finset.card_le_two (a := a) (b := b)
    rw [Finset.card_univ] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hbij : Function.Bijective fun x : Bool × Fin n =>
      (⟨seat a b p x.1 x.2, (reachable_iff p _).2 ⟨_, _, rfl⟩⟩ :
        {q // Relation.ReflTransGen (Move a b) p q}) := by
    refine ⟨fun x y h => seat_injective p hab hc.1 hc.2 (congrArg Subtype.val h), ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨e, k, rfl⟩ := (reachable_iff p q).1 hq
    refine ⟨(e, ⟨k % n, Nat.mod_lt _ (by omega)⟩), Subtype.ext ?_⟩
    simp only [seat, rotate_pow_mod]
  rw [← Nat.card_eq_of_bijective _ hbij]
  simp

/-- The claim `m5`. -/
theorem certificate :
    -- `n ≥ 3` persons, two of them `a` and `b`
    (∀ (n : ℕ) (P : Type*) [DecidableEq P], 3 ≤ n → ∀ a b : P, a ≠ b → ∀ p : P ≃ Fin n,
      -- from each seating exactly `2 n` seatings can be reached
      Nat.card {q // Relation.ReflTransGen (Move a b) p q} = 2 * n ∧
      -- the two moves commute
      moveOn (exchange a b p) = exchange a b (moveOn p)) ∧
    -- five persons: exactly 10 seatings
    (∀ (P : Type*) [DecidableEq P] (a b : P), a ≠ b → ∀ p : P ≃ Fin 5,
      Nat.card {q // Relation.ReflTransGen (Move a b) p q} = 10) :=
  ⟨fun _ _ _ hn _ _ hab p => ⟨card_reachable hn hab p, rfl⟩,
    fun _ _ _ _ hab p => card_reachable (by decide) hab p⟩

end Arche.Developments.FiveChairs.Claim5
