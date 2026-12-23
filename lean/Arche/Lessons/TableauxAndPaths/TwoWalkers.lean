import Mathlib

namespace Arche.Lessons.TableauxAndPaths.TwoWalkers

open Finset Matrix
-- Index interior steps by their initial diagonal minus one.
-- Mark right steps on the first path and up steps on the second.
def routes (n k : ℕ) := (range (2*n-2)).powersetCard k

def marks (p : Finset ℕ) (s : ℕ) := (p ∩ range s).card

lemma jump (p : Finset ℕ) (s : ℕ) : marks p (s+1) ≤ marks p s + 1 := by
  unfold marks
  rw [range_add_one]
  refine le_trans (card_le_card ?_) (card_insert_le s (p ∩ range s))
  intro i hi
  simp at hi ⊢
  grind

-- The two x coordinates are marks p s and 1+s-marks q s.
def Apart (n : ℕ) (pq : Finset ℕ × Finset ℕ) :=
  ∀ s ≤ 2*n-2, marks pq.1 s + marks pq.2 s ≠ 1+s

lemma order (n : ℕ) (p q : Finset ℕ) (h : Apart n (p,q)) :
    ∀ s ≤ 2*n-2, marks p s + marks q s < 1+s := by
  intro s
  induction s with
  | zero => simp [marks]
  | succ s ih =>
    intro hs
    have prev := ih (by omega)
    have ne : marks p (s+1) + marks q (s+1) ≠ 1+(s+1) := h _ hs
    have := jump p s
    have := jump q s
    omega

lemma finish {n k : ℕ} {p : Finset ℕ} (h : p ∈ routes n k) :
    marks p (2*n-2) = k := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp h
  rw [marks, inter_eq_left.mpr sub, card]

open scoped Classical
noncomputable def pairs (n k : ℕ) :=
  ((routes n k) ×ˢ (routes n k)).filter (Apart n)

lemma crossed (n : ℕ) (hn : 2 ≤ n) : pairs n n = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨p,q⟩ h
  obtain ⟨hpq,ha⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have last := order n p q ha _ le_rfl
  rw [finish hp, finish hq] at last
  omega

-- The first walker starts up. Starting up as well would share that vertex.
-- For each walker there is exactly one possible final step if the number of
-- marked interior steps is n-1 or n, and no completion otherwise.
def completable (n : ℕ) := routes n (n-1) ∪ routes n n

noncomputable def walks (n : ℕ) :=
  ((completable n) ×ˢ (completable n)).filter (Apart n)

lemma strip (n : ℕ) (hn : 2 ≤ n) : walks n = pairs n (n-1) := by
  ext ⟨p,q⟩
  simp only [walks, pairs, completable, mem_filter, mem_product, mem_union]
  constructor
  · rintro ⟨⟨hp,hq⟩,ha⟩
    have last := order n p q ha _ le_rfl
    rcases hp with hp|hp <;> rcases hq with hq|hq
    · exact ⟨⟨hp,hq⟩,ha⟩
    all_goals rw [finish hp, finish hq] at last; omega
  · rintro ⟨⟨hp,hq⟩,ha⟩
    exact ⟨⟨Or.inl hp,Or.inl hq⟩,ha⟩

def matrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(routes n (n-1)).card, (routes n n).card;
     (routes n n).card, (routes n (n-1)).card]

/-- x.comb.tableaux.two-walkers.solution. Interior pairs with forced exterior steps, using the cited signed path lemma. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n)
    (lgv : (matrix n).det = (pairs n (n-1)).card - ((pairs n n).card : ℤ)) :
    ((walks n).card : ℤ) =
      ((2*n-2).choose (n-1) : ℤ)^2 - ((2*n-2).choose n : ℤ)^2 := by
  rw [strip n hn]
  have noSwap := crossed n hn
  rw [noSwap, card_empty, Nat.cast_zero, sub_zero] at lgv
  have count (k : ℕ) : (routes n k).card = (2*n-2).choose k := by
    rw [routes, card_powersetCard, card_range]
  rw [← lgv, matrix, det_fin_two]
  simp [count, sq]

end Arche.Lessons.TableauxAndPaths.TwoWalkers
