import Arche.Lessons.Next.N13QuantumA.Methods

/-! ana.quantum.search-classical.proof: ordinary search looks at one place after the other. -/

open Finset
open Arche.Lessons.Next.N13QuantumA.Methods

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.SearchClassical

variable {N T : ℕ}

/-- The table that has a 1 only at the place `x`. -/
def only (x : Fin N) : Fin N → Bool := fun i => decide (i = x)

/-- Step 1. Follow the answers 0: a marked place that is not asked for on this path does not change the
path. So the method is right for at most `T + 1` tables. -/
theorem step1 (t : Tree (Fin N) (Fin N)) (ht : t.depth ≤ T) :
    (univ.filter fun x => t.eval (only x) = x).card ≤ T + 1 := by
  let zero : Fin N → Bool := fun _ => false
  have h : (univ.filter fun x => t.eval (only x) = x) ⊆ insert (t.eval zero) (t.path zero) := by
    intro x hx
    by_contra hcon
    rw [Finset.mem_insert, not_or] at hcon
    have := (t.path_same zero (only x) fun i hi => by
      simpa [only, zero] using fun e : i = x => hcon.2 (e ▸ hi)).1
    exact hcon.1 ((Finset.mem_filter.1 hx).2.symm.trans this)
  exact (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((t.path_card zero).trans ht)))

/-- Step 2. The bound with coins: a mean of the numbers of the first step. -/
theorem step2 (M : Coins (Fin N) (Fin N) T) : ∑ x, M.prob (only x) x ≤ T + 1 := by
  simp only [Coins.prob]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine M.mean_le fun ω => ?_
  rw [Finset.sum_boole]
  exact_mod_cast step1 (M.tree ω) (M.depth ω)

/-- Ask for the places in the list one after the other. Name the first one that is marked, and `y` if
none is. -/
def scan (y : Fin N) : List (Fin N) → Tree (Fin N) (Fin N)
  | [] => .leaf y
  | i :: l => .node i (scan y l) (.leaf i)

theorem scan_depth (y : Fin N) (l : List (Fin N)) : (scan y l).depth = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [scan, Tree.depth, ih]

theorem scan_eval (y : Fin N) (l : List (Fin N)) (x : Fin N) :
    (scan y l).eval (only x) = if x ∈ l then x else y := by
  induction l with
  | nil => simp [scan, Tree.eval]
  | cons i l ih =>
    by_cases h : i = x
    · simp [scan, Tree.eval, only, h]
    · simp [scan, Tree.eval, only, h, Ne.symm h, ← ih]

/-- Step 3. Ask for the first `T` places and otherwise name the next one. -/
theorem step3 (hT : T < N) : ∃ t : Tree (Fin N) (Fin N), t.depth ≤ T ∧
    (univ.filter fun x => t.eval (only x) = x).card = T + 1 := by
  let l := (List.finRange N).take T
  have hl (x : Fin N) : x ∈ l ↔ (x : ℕ) < T := by
    simp only [l, List.mem_take_iff_getElem, List.getElem_finRange, List.length_finRange]
    exact ⟨fun ⟨i, hi, e⟩ => by rw [← e]; simp; omega, fun h => ⟨x, by omega, by ext; simp⟩⟩
  refine ⟨scan ⟨T, hT⟩ l, ?_, ?_⟩
  · rw [scan_depth]; simp [l]
  · have e : (univ.filter fun x => (scan ⟨T, hT⟩ l).eval (only x) = x) =
        univ.filter fun x : Fin N => (x : ℕ) < T + 1 := by
      ext x
      simp only [Finset.mem_filter, mem_univ, true_and, scan_eval, hl]
      split_ifs with h
      · simp; omega
      · rw [Fin.ext_iff]; simp only; omega
    rw [e, Fin.card_filter_val_lt]
    omega

/-- The method without coins as a method with one result of the coins. -/
def noCoins {P A : Type} {q : ℕ} (t : Tree P A) (h : t.depth ≤ q) : Coins P A q where
  Ω := Unit
  w _ := 1
  nonneg _ := zero_le_one
  sum := by simp
  tree _ := t
  depth _ := h

theorem noCoins_prob {P A : Type} [DecidableEq A] {q : ℕ} (t : Tree P A) (h : t.depth ≤ q)
    (x : P → Bool) (a : A) : (noCoins t h).prob x a = if t.eval x = a then 1 else 0 := by
  change ∑ _ : Unit, (1 : ℝ) * (if t.eval x = a then 1 else 0) = _
  simp

/-- ana.quantum.search-classical.proof. In the last part the method has no coins. -/
theorem search_classical (_hN : 1 ≤ N) :
    (∀ M : Coins (Fin N) (Fin N) T, ∑ x, M.prob (only x) x ≤ T + 1) ∧
    (T < N → ∃ (t : Tree (Fin N) (Fin N)) (h : t.depth ≤ T),
      ∑ x, (noCoins t h).prob (only x) x = T + 1) := by
  refine ⟨step2, fun hT => ?_⟩
  obtain ⟨t, h, hc⟩ := step3 hT
  refine ⟨t, h, ?_⟩
  simp only [noCoins_prob]
  rw [Finset.sum_boole, hc]
  push_cast; rfl

end Arche.Lessons.Next.N13QuantumA.SearchClassical
