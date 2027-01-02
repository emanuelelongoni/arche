import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsEntropy1.Learning

open Finset

/-- The set of positions at which the row shows a head. -/
abbrev Row (n : ℕ) := Finset (Fin n)

def room (n k : ℕ) : ℝ := 1 / ((n + 1 : ℝ) * n.choose k)

def weight {n : ℕ} (s : Row n) := room n s.card

def tail {n : ℕ} (s : Row n) : Row (n+1) := s.map Fin.castSuccEmb

def head {n : ℕ} (s : Row n) : Row (n+1) := insert (Fin.last n) (tail s)

lemma total (n : ℕ) : ∑ s : Row n, weight s = 1 := by
  change (∑ s : Finset (Fin n), room n s.card) = 1
  rw [← powerset_univ, sum_powerset_apply_card, card_univ, Fintype.card_fin]
  calc
    _ = ∑ _k ∈ range (n+1), 1 / (n + 1 : ℝ) := by
      apply sum_congr rfl
      intro k hk
      have h : (0:ℝ) < n.choose k := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
      rw [nsmul_eq_mul, room]
      field_simp
    _ = 1 := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp

lemma domination (n k : ℕ) (hk : k ≤ n) (c : ℝ) (hc : 0 ≤ c) (hd : c ≤ 1) :
    c^k * (1-c)^(n-k) ≤ (n+1 : ℝ) * room n k := by
  have h : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hsum : c^k * (1-c)^(n-k) * n.choose k ≤ 1 := by
    calc
      _ ≤ ∑ j ∈ range (n+1), c^j * (1-c)^(n-j) * n.choose j := by
        have : 0 ≤ 1-c := sub_nonneg.mpr hd
        exact single_le_sum (f := fun j => c^j * (1-c)^(n-j) * n.choose j)
          (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]
  rw [room]
  field_simp
  exact hsum

lemma shares (n k : ℕ) (hk : k ≤ n) :
    room (n+1) (k+1) = room n k * ((k+1 : ℝ)/(n+2)) ∧
    room (n+1) k = room n k * (((n-k : ℕ)+1 : ℝ)/(n+2)) := by
  have h : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have h₁ : (0:ℝ) < (n+1).choose (k+1) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hk)
  have h₂ : (0:ℝ) < (n+1).choose k := by exact_mod_cast Nat.choose_pos (Nat.le_succ_of_le hk)
  have he : ((n:ℝ)+1) * n.choose k = ((n+1).choose (k+1) : ℝ) * (k+1 : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have ht : (n.choose k : ℝ) * (n+1 : ℝ) = ((n+1).choose k : ℝ) * ((n-k : ℕ)+1 : ℝ) := by
    exact_mod_cast (Nat.choose_mul_succ_eq n k).trans (by rw [Nat.succ_sub hk])
  simp only [room, Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring]
  constructor <;> field_simp <;> linarith

theorem certificate (n : ℕ) :
    (∑ s : Row n, weight s) = 1 ∧
    ∀ s : Row n,
      (∀ c : ℝ, 0 ≤ c → c ≤ 1 → c^s.card * (1-c)^(n-s.card) ≤ (n+1 : ℝ) * weight s) ∧
      weight (head s) + weight (tail s) = weight s ∧
      weight (head s) = weight s * ((s.card + 1 : ℝ)/(n+2)) ∧
      weight (tail s) = weight s * (((n-s.card : ℕ)+1 : ℝ)/(n+2)) := by
  refine ⟨total n, fun s => ?_⟩
  have hk : s.card ≤ n := by simpa using card_le_univ s
  have ht : (tail s).card = s.card := card_map _
  have hh : (head s).card = s.card + 1 := by
    rw [head, card_insert_of_notMem, ht]
    simp [tail]
  refine ⟨domination n s.card hk, ?_⟩
  simp only [weight, hh, ht]
  obtain ⟨h₁, h₂⟩ := shares n s.card hk
  refine ⟨?_, h₁, h₂⟩
  rw [h₁, h₂, Nat.cast_sub hk]
  field_simp
  ring

end Arche.Lessons.Astra.ClaimsEntropy1.Learning
