import Arche.Lessons.Counting.Ballot
import Mathlib

namespace Arche.Lessons.Counting.Catalan
noncomputable section
open PowerSeries Finset DyckWord
abbrev W (n : ℕ) := {w : DyckWord // w.semilength = n}
abbrev Pieces (n : ℕ) := Σ p : ↥(antidiagonal n), W p.val.1 × W p.val.2

lemma nz {n : ℕ} (w : W (n+1)) : w.val ≠ 0 := by
  intro e
  have := w.property
  simp [e] at this

def pack {n : ℕ} (u v : DyckWord) (h : u.semilength + v.semilength = n) : Pieces n :=
  ⟨⟨(u.semilength,v.semilength),mem_antidiagonal.mpr h⟩,⟨u,rfl⟩,⟨v,rfl⟩⟩

def parts (n : ℕ) : W (n+1) ≃ Pieces n where
  toFun w := pack w.val.insidePart w.val.outsidePart (Nat.succ.inj
      ((semilength_insidePart_add_semilength_outsidePart_add_one (nz w)).trans w.property))
  invFun
    | ⟨⟨(i,j),h⟩, ⟨u,a⟩, ⟨v,b⟩⟩ => ⟨u.nest + v, by
        have eq : i+j = n := mem_antidiagonal.mp h
        simp only [semilength_add, semilength_nest, a, b]; omega⟩
  left_inv w := Subtype.ext (nest_insidePart_add_outsidePart (nz w))
  right_inv := by
    rintro ⟨⟨⟨i,j⟩,h⟩, ⟨u,a⟩, ⟨v,b⟩⟩
    change u.semilength = i at a
    change v.semilength = j at b
    subst i j
    simp [insidePart_add nest_ne_zero, outsidePart_add nest_ne_zero,
      insidePart_nest, outsidePart_nest]
    rfl

def series : ℚ⟦X⟧ := mk fun n => (Nat.card (W n) : ℚ)
def rootSeries : ℚ⟦X⟧ := mk fun n => Ring.choose (1/2 : ℚ) n * (-4)^n

lemma empty : Nat.card (W 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  have allzero (w : W 0) : w = ⟨0,rfl⟩ := by
    apply Subtype.ext
    apply DyckWord.toList_eq_nil.mp
    apply List.length_eq_zero_iff.mp
    rw [← two_mul_semilength_eq_length, w.property, mul_zero]
  exact ⟨⟨fun a b => (allzero a).trans (allzero b).symm⟩, ⟨⟨0,rfl⟩⟩⟩

lemma quadratic : series = 1 + X * (series * series) := by
  ext n
  cases n with
  | zero => simp [series, -Nat.card_eq_fintype_card, empty]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mul]
    simp only [series, coeff_mk, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [Nat.card_congr (parts n), Nat.card_sigma]
    simp
    exact sum_attach _ (fun x : ℕ × ℕ => (Fintype.card (W x.1) : ℚ) * Fintype.card (W x.2))

lemma rootSq : rootSeries * rootSeries = 1 - X * 4 := by
  ext n
  rw [coeff_mul]
  simp only [rootSeries, coeff_mk]
  calc
    _ = Ring.choose ((1/2 : ℚ)+1/2) n * (-4)^n := by
      rw [Ring.add_choose_eq n (Commute.all _ _), sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [← (mem_antidiagonal.mp hp : p.1+p.2 = n), pow_add]
      ring
    _ = _ := by
      rw [show (1/2 : ℚ)+1/2 = ↑(1:ℕ) by norm_num, Ring.choose_natCast]
      cases n with
      | zero => norm_num
      | succ n =>
        rw [map_sub, coeff_succ_X_mul, show (4 : ℚ⟦X⟧) = C 4 by exact (map_ofNat C 4).symm]
        cases n with
        | zero => norm_num
        | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k+1+1)]

lemma identify : 1 - X * (series + series) = rootSeries := by
  let L : ℚ⟦X⟧ := 1 - X * (series + series)
  have sqL : L*L = 1 - X*4 := by
    unfold L
    linear_combination -4 * X * quadratic
  have prod : (L-rootSeries)*(L+rootSeries) = 0 := by
    linear_combination sqL - rootSq
  rcases mul_eq_zero.mp prod with e|e
  · exact sub_eq_zero.mp e
  · have := congrArg (constantCoeff (R := ℚ)) e
    norm_num [L, rootSeries, constantCoeff_mk, Ring.choose_zero_right] at this

-- Cancel the odd factors against the even factors of (2n)! as they enter.
lemma factorials (n : ℕ) :
    (-1/2 : ℚ) * (Ring.choose (1/2 : ℚ) (n+1) * (-4)^(n+1)) *
      n.factorial * (n+1).factorial = (2*n).factorial := by
  induction n with
  | zero => norm_num [Ring.choose_one_right]
  | succ n ih =>
    have recu := Ring.choose_smul_choose (1/2 : ℚ) (Nat.le_succ (n+1))
    rw [Nat.choose_succ_self_right, show (n+1).succ - (n+1) = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul] at recu
    push_cast at recu
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ (n+1), pow_succ (-4 : ℚ) (n+1)]
    push_cast
    rw [← ih, Nat.factorial_succ n]
    push_cast
    linear_combination (-1/2 : ℚ) * (-4)^(n+1) * (-4) * (n+1)^2 * n.factorial^2 * recu

/-- comb.count.catalan.proof-by-generating-functions. First return, square root
by Vandermonde, then comparison in degree n+1. -/
theorem generating (n : ℕ) :
    Nat.card (W n) * (n+1) = (2*n).choose n := by
  have e := congrArg (coeff (n+1) (R := ℚ)) identify
  rw [map_sub, coeff_succ_X_mul, map_add] at e
  simp [series, rootSeries, -Nat.card_eq_fintype_card, -one_div] at e
  have c : (Nat.card (W n) : ℚ) =
      -1/2 * (Ring.choose (1/2 : ℚ) (n+1) * (-4)^(n+1)) := by linarith
  have f := factorials n
  rw [← c, Nat.factorial_succ n, ← Nat.choose_mul_factorial_mul_factorial
    (show n ≤ 2*n by omega), show 2*n-n = n by omega] at f
  push_cast at f
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  suffices (Nat.card (W n) : ℚ) * (n+1) = (↑((2*n).choose n) : ℚ) by exact_mod_cast this
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  linear_combination f
end
noncomputable section
open Finset Ballot Arche.Lessons.Counting.Cycle
open scoped Classical
abbrev lengthWithLeader (n : ℕ) := n+1+n
instance leaderNZ (n : ℕ) : NeZero (lengthWithLeader n) := ⟨by unfold lengthWithLeader; omega⟩

-- Positions 1 through 2n carry the word. Position zero is reserved
-- for the extra opening bracket, so there are n ordinary openings.
def padded (n : ℕ) :=
  univ.filter fun s : Orders (lengthWithLeader n) (n+1) =>
    vote s 0 = 1 ∧ ∀ k : ℕ, k ≤ 2*n → 0 ≤ ∑ i ∈ range k, vote s (i+1)

lemma prepend (n : ℕ) : padded n = winners (lengthWithLeader n) (n+1) := by
  ext s
  simp only [padded, winners, mem_filter, mem_univ, true_and, Good, zero_add]
  constructor
  · rintro ⟨a,b⟩ (_|k) hk hm
    · omega
    rw [sum_range_succ', Nat.cast_zero, a]
    simp only [Nat.cast_add, Nat.cast_one]
    have := b k (by unfold lengthWithLeader at hm; omega)
    omega
  · intro h
    have a := h 1 (by decide) (by unfold lengthWithLeader; omega)
    simp [vote] at a
    have first : vote s 0 = 1 := by unfold vote; split <;> simp_all
    refine ⟨first, fun k hk => ?_⟩
    specialize h (k+1) (by omega) (by unfold lengthWithLeader; omega)
    rw [sum_range_succ', Nat.cast_zero, first] at h
    simp only [Nat.cast_add, Nat.cast_one] at h
    omega

/-- comb.count.catalan.proof-by-rotation. Prepend the opening vote and use ballot. -/
theorem rotation (n : ℕ) :
    (#(padded n) : ℚ) = ((2*n).choose n : ℚ)/(n+1) := by
  rw [prepend]
  have e := ballot (n+1) n (by omega)
  unfold lengthWithLeader
  rw [e, show n+1+n = 2*n+1 by omega, ← Nat.choose_symm
    (show n+1 ≤ 2*n+1 by omega), show 2*n+1-(n+1) = n by omega]
  have b := Nat.choose_mul_succ_eq (2*n) n
  rw [show 2*n+1-n = n+1 by omega] at b
  have bq := congrArg (Nat.cast : ℕ → ℚ) b
  push_cast at bq ⊢
  field_simp
  linarith
end
-- Walks of length m from height h to zero, branching on the first bracket.
def Walk : ℕ → ℤ → Type
  | 0, h => if h = 0 then Unit else Empty
  | m+1, h => Walk m (h+1) ⊕ Walk m (h-1)

def Safe : ℕ → ℤ → Type
  | 0, h => Walk 0 h
  | m+1, h => if h < 0 then Empty else Safe m (h+1) ⊕ Safe m (h-1)

instance finiteWalk (m : ℕ) (h : ℤ) : Finite (Walk m h) := by
  induction m generalizing h with
  | zero => rw [Walk]; split <;> infer_instance
  | succ m ih => rw [Walk]; have := ih (h+1); have := ih (h-1); infer_instance

instance finiteSafe (m : ℕ) (h : ℤ) : Finite (Safe m h) := by
  induction m generalizing h with
  | zero => rw [Safe]; infer_instance
  | succ m ih =>
    rw [Safe]
    have := ih (h+1)
    have := ih (h-1)
    split <;> infer_instance

-- At height -1 the reflection stops and the remainder is unchanged.
-- Above it each step of the reflected summand exchanges left and right.
def reflect (m : ℕ) (h : ℤ) (hh : -1 ≤ h) :
    Walk m h ≃ Safe m h ⊕ Walk m (-h-2) := by
  induction m generalizing h with
  | zero =>
    have emp : Walk 0 (-h-2) = Empty := by rw [Walk, ite_eq_right (by omega)]
    rw [Safe, emp]
    exact (Equiv.sumEmpty _ _).symm
  | succ m ih =>
    by_cases neg : h < 0
    · rw [Safe, ite_eq_left neg, show -h-2 = h by omega]
      exact (Equiv.emptySum _ _).symm
    rw [Safe, ite_eq_right neg]
    simp only [Walk]
    refine (Equiv.sumCongr (ih (h+1) (by omega)) (ih (h-1) (by omega))).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (Equiv.refl _) ?_))
    rw [show -(h+1)-2 = -h-2-1 by omega, show -(h-1)-2 = -h-2+1 by omega]
    exact Equiv.sumComm _ _

lemma high (m : ℕ) (h : ℤ) (gt : m < h) : Nat.card (Walk m h) = 0 := by
  induction m generalizing h with
  | zero => simp [Walk, show h ≠ 0 by omega]
  | succ m ih =>
    rw [Walk, Nat.card_sum, ih _ (by omega), ih _ (by omega), add_zero]

lemma orders (m k : ℕ) :
    Nat.card (Walk m (m-2*(k : ℤ))) = m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [Walk]
    | succ k => simp [Walk, Nat.choose_zero_succ, show (2:ℤ)*(k+1) ≠ 0 by omega]
  | succ m ih =>
    rw [Walk, Nat.card_sum]
    cases k with
    | zero =>
      rw [high _ _ (by omega), show ((m+1 : ℕ) : ℤ)-2*(0:ℕ)-1 = m-2*(0:ℕ) by omega,
        ih, zero_add, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k =>
      rw [show ((m+1 : ℕ) : ℤ)-2*(↑(k+1 : ℕ) : ℤ)+1 = m-2*(k:ℤ) by omega,
        show ((m+1 : ℕ) : ℤ)-2*(↑(k+1 : ℕ) : ℤ)-1 = m-2*(↑(k+1 : ℕ) : ℤ) by omega,
        ih, ih, Nat.choose_succ_succ]

/-- comb.count.catalan.proof-by-reflection. Reflect up to the first deficit,
then subtract the words with one extra opening. -/
theorem reflection (n : ℕ) :
    Nat.card (Safe (2*n) 0) * (n+1) = (2*n).choose n := by
  have split := Nat.card_congr (reflect (2*n) 0 (by decide))
  rw [Nat.card_sum] at split
  have a := orders (2*n) n
  have b := orders (2*n) (n+1)
  rw [show (↑(2*n : ℕ) : ℤ)-2*n = 0 by omega] at a
  rw [show (↑(2*n : ℕ) : ℤ)-2*(↑(n+1 : ℕ) : ℤ) = -0-2 by omega] at b
  rw [a,b] at split
  have ratio := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n = n by omega] at ratio
  nlinarith [congrArg (· * (n+1)) split]
end Arche.Lessons.Counting.Catalan
