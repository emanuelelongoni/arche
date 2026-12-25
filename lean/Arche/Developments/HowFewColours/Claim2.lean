import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowFewColours.Claim2

/-!
Certificate for the claim `m2` of `dev.comb.graphs.colouring.how-few-colours`, the problem "Between
two and three".

The ring with `m` points is Mathlib's `cycleGraph m`, with the points `0, …, m - 1`. `ring_adj` says
that its neighbours are the ones that the reading describes.
-/

open SimpleGraph

/-- In the ring with `m ≥ 2` points, `x` and `y` are neighbours if they differ by `1`, or if they are
`0` and `m - 1`. -/
theorem ring_adj {m : ℕ} (hm : 2 ≤ m) (x y : Fin m) :
    (cycleGraph m).Adj x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
      (x.val = 0 ∧ y.val = m - 1) ∨ (y.val = 0 ∧ x.val = m - 1) := by
  have sub (a b : Fin m) : (a - b).val = if b.val ≤ a.val then a.val - b.val
      else m + a.val - b.val := by
    split_ifs with h
    · exact Fin.sub_val_of_le h
    · rw [Fin.sub_def]
      simp only
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [cycleGraph_adj', sub, sub]
  split_ifs <;> omega

/-- A homomorphism is a closed walk with `m` steps `+1` or `-1`. Their sum `s` is a multiple of `n`,
it is odd, and `|s| ≤ m`. So `n ≤ m`. -/
theorem le_of_hom {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (om : Odd m)
    (f : cycleGraph m →g cycleGraph n) : n ≤ m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- the values, up to multiples of `n`
  let F : Fin (m + 3) → ZMod (n + 3) := fun i => f i
  have one (i : Fin (m + 3)) : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ F (i + 1) = F i + (d : ZMod (n + 3)) := by
    have a : (cycleGraph (m + 3)).Adj i (i + 1) := by
      rw [cycleGraph_adj]
      exact Or.inr (by abel)
    rcases cycleGraph_adj.mp (f.map_adj a) with h | h
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h' : F i - F (i + 1) = 1 := h
      push_cast
      rw [← h']
      ring
    · refine ⟨1, Or.inl rfl, ?_⟩
      have h' : F (i + 1) - F i = 1 := h
      push_cast
      rw [← h']
      ring
  choose d hd step using one
  -- the walk is closed
  have closed : ((∑ i, d i : ℤ) : ZMod (n + 3)) = 0 := by
    have shift : ∑ i, F (i + 1) = ∑ i, F i :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin (m + 3))) _ _ fun _ => rfl
    simp only [step, Finset.sum_add_distrib] at shift
    push_cast
    exact add_eq_left.mp shift
  have dvd : ((n + 3 : ℕ) : ℤ) ∣ ∑ i, d i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp closed
  have odd : Odd (∑ i, d i) := by
    -- modulo 2 every step is 1
    rw [← ZMod.intCast_eq_one_iff_odd]
    have two (i : Fin (m + 3)) : ((d i : ℤ) : ZMod 2) = 1 := by
      rcases hd i with h | h <;> rw [h] <;> decide
    push_cast
    simp only [two, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ZMod.natCast_eq_one_iff_odd.mpr om
  have small : |∑ i, d i| ≤ ((m + 3 : ℕ) : ℤ) := by
    calc |∑ i, d i| ≤ ∑ i, |d i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin (m + 3), (1 : ℤ) :=
        Finset.sum_congr rfl fun i _ => by rcases hd i with h | h <;> rw [h] <;> rfl
      _ = _ := by simp
  have ne : ∑ i, d i ≠ 0 := fun h => by rw [h] at odd; exact absurd odd (by decide)
  have := (Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr dvd)).trans small
  exact_mod_cast this

/-- Walk around the ring with `n` points once, and then go back and forth between `0` and `1`. -/
theorem hom_of_le {m n : ℕ} (hn : 3 ≤ n) (om : Odd m) (on : Odd n) (h : n ≤ m) :
    Nonempty (cycleGraph m →g cycleGraph n) := by
  refine ⟨⟨fun i => ⟨if i.val < n then i.val else (i.val - n) % 2, by split_ifs <;> omega⟩, ?_⟩⟩
  intro x y a
  rw [ring_adj (by omega)] at a ⊢
  obtain ⟨p, rfl⟩ := om
  obtain ⟨q, rfl⟩ := on
  have := x.isLt
  have := y.isLt
  simp only
  split_ifs <;> omega

/-- The claim `m2`. -/
theorem certificate :
    ∀ m n : ℕ, 3 ≤ m → 3 ≤ n → Odd m → Odd n →
      (Nonempty (cycleGraph m →g cycleGraph n) ↔ m ≥ n) :=
  fun _ _ hm hn om on => ⟨fun ⟨f⟩ => le_of_hom hm hn om f, hom_of_le hn om on⟩

end Arche.Developments.HowFewColours.Claim2
