import Arche.Lessons.Automata.Pumping

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.NoPrimes

open Arche.Lessons.Automata.Pumping

/-- Most significant digit first. -/
def value : List (Fin 2) → ℕ
  | [] => 0
  | b :: w => b.val * 2 ^ w.length + value w

def canonical (w : List (Fin 2)) : Prop := ∃ t, w = 1 :: t

private theorem join (x y : List (Fin 2)) :
    value (x ++ y) = value x * 2 ^ y.length + value y := by
  induction x with
  | nil => simp [value]
  | cons b x ih =>
    rw [List.cons_append, value, value, ih, List.length_append, pow_add]
    ring

private theorem binary (n : ℕ) (hn : 0 < n) :
    ∃ w, canonical w ∧ value w = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · exact ⟨[1], ⟨[], rfl⟩, h.symm⟩
    obtain ⟨w, ⟨t, rfl⟩, hw⟩ := ih (n/2) (by omega) (by omega)
    let b : Fin 2 := ⟨n % 2, by omega⟩
    refine ⟨(1 :: t) ++ [b], ⟨_, rfl⟩, ?_⟩
    rw [join, hw]
    simp [value, b]
    omega

private theorem upper (w : List (Fin 2)) : value w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [value, List.length_cons, pow_succ]
    have := Nat.mul_le_mul_right (2 ^ w.length) (show b.val ≤ 1 by omega)
    omega

private theorem same (x y : List (Fin 2)) (p : ℕ) [Fact p.Prime]
    (hy : 1 < 2 ^ y.length) (small : 2 ^ y.length < p) :
    (value (x ++ copies y p) : ZMod p) = (value (x ++ y) : ZMod p) := by
  let B : ZMod p := ((2 ^ y.length : ℕ) : ZMod p)
  have ne : B ≠ 1 := by
    intro h
    have hc : ((2 ^ y.length : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa only [Nat.cast_one] using h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (hy.trans small)] at hc
    omega
  -- Multiply the finite geometric series by B - 1 before using Fermat.
  have expansion (k : ℕ) :
      (value (x ++ copies y k) : ZMod p) * (B - 1) =
        value x * B ^ k * (B - 1) + value y * (B ^ k - 1) := by
    induction k with
    | zero => simp [copies]
    | succ k ih =>
      rw [copies, ← List.append_assoc, join (x ++ copies y k), Nat.cast_add, Nat.cast_mul,
        pow_succ]
      change (_ * B + _) * _ = _
      linear_combination B * ih
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [expansion, ZMod.pow_card, join, Nat.cast_add, Nat.cast_mul]
  change _ = (_ * B + _) * _
  ring

private theorem longer (x y z : List (Fin 2)) (hy : y ≠ []) (p : ℕ) (hp : 1 < p)
    (hc : canonical (x ++ y ++ z)) :
    canonical (x ++ copies y p ++ z) ∧ value (x ++ y ++ z) < value (x ++ copies y p ++ z) := by
  have hlen (k : ℕ) : (copies y k).length = k * y.length := by
    induction k with
    | zero => simp [copies]
    | succ k ih => rw [copies, List.length_append, ih, Nat.succ_mul]
  have hs : y.length < p * y.length := by
    simpa using Nat.mul_lt_mul_of_pos_right hp (List.length_pos_iff.mpr hy)
  have hfirst : canonical (x ++ copies y p ++ z) := by
    obtain ⟨t, ht⟩ := hc
    cases x with
    | cons a x =>
      have ha : a = 1 := (List.cons.inj ht).1
      subst a
      exact ⟨_, rfl⟩
    | nil =>
      cases y with
      | nil => contradiction
      | cons a y =>
        have ha : a = 1 := (List.cons.inj ht).1
        subst a
        suffices ∀ k : ℕ, canonical (copies (1 :: y) (k+1)) by
          cases p with
          | zero => omega
          | succ p =>
            obtain ⟨s, e⟩ := this p
            rw [e]
            exact ⟨_, rfl⟩
        intro k
        induction k with
        | zero => exact ⟨_, rfl⟩
        | succ k ih =>
          obtain ⟨s, e⟩ := ih
          rw [copies, e]
          exact ⟨_, rfl⟩
  refine ⟨hfirst, ?_⟩
  obtain ⟨s, he⟩ := hfirst
  have h := congrArg List.length he
  simp only [List.length_append, hlen, List.length_cons] at h
  apply lt_of_lt_of_le (upper _)
  rw [he, value, Fin.val_one, one_mul]
  apply le_add_right
  exact Nat.pow_le_pow_right (by decide) (by simp only [List.length_append]; omega)

theorem certificate {σ : Type} [Fintype σ] (M : DFA (Fin 2) σ) :
    ¬ ∀ w, canonical w → (w ∈ M.accepts ↔ (value w).Prime) := by
  intro correct
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (2 ^ Fintype.card σ + 1)
  have large : 2 ^ Fintype.card σ < p := hp
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨w, hc, hw⟩ := binary p prime.pos
  have len : Fintype.card σ ≤ w.length := by
    by_contra! h
    exact (upper w).not_ge ((Nat.pow_le_pow_right (by decide) h.le).trans (large.le.trans_eq hw.symm))
  obtain ⟨x, y, z, rfl, hxy, hy, pumps⟩ := cert M w ((correct _ hc).mpr (hw.symm ▸ prime)) len
  have small : 2 ^ y.length < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by rw [List.length_append] at hxy; omega)) large
  have hy' : 1 < 2 ^ y.length := one_lt_pow₀ (by decide) (List.length_pos_iff.mpr hy).ne'
  obtain ⟨hc', gt⟩ := longer x y z hy p prime.one_lt hc
  have div : p ∣ value (x ++ copies y p ++ z) := by
    rw [← ZMod.natCast_eq_zero_iff, join, Nat.cast_add, Nat.cast_mul, same x y p hy' small,
      ← Nat.cast_mul, ← Nat.cast_add, ← join, hw, ZMod.natCast_self]
  have prime' := (correct _ hc').mp (pumps p)
  exact (hw.symm.trans_lt gt).ne ((prime'.eq_one_or_self_of_dvd p div).resolve_left prime.ne_one)

end Arche.Lessons.Astra.ClaimsFiniteMemory1.NoPrimes
