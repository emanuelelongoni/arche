import Mathlib

namespace Arche.Lessons.TableauxAndPaths.Schur

-- The two implications use the weak order of the adjacent row.
lemma boundLeft {t earlier later : ℕ} (strict : t < earlier)
    (weak : earlier ≤ later) (bound : later = t+1) : earlier = t+1 := by omega

lemma boundRight {t earlier later : ℕ} (strict : later < t+1)
    (weak : earlier ≤ later) (bound : earlier = t) : later = t := by omega

-- Missing neighbours may be represented by sentinels 0 and m+1.
def Free (t u x d : ℕ) :=
  u < x ∧ x < d ∧ (x = t ∨ x = t+1) ∧ u ≠ t ∧ d ≠ t+1

lemma freeInterval {t u x d : ℕ} (h : Free t u x d) :
    u < t ∧ t+1 < d := by unfold Free at h; omega

lemma remainsFree {t u x d y : ℕ} (h : Free t u x d) (hy : y = t ∨ y = t+1) :
    Free t u y d := by
  obtain ⟨hu,hd⟩ := freeInterval h
  unfold Free
  omega

def block (t a b : ℕ) := List.replicate a t ++ List.replicate b (t+1)
def flip (t : ℕ) (xs : List ℕ) :=
  block t (xs.count (t+1)) (xs.count t)

lemma counts (t a b : ℕ) :
    (block t a b).count t = a ∧ (block t a b).count (t+1) = b := by
  simp [block, List.count_replicate]

lemma exchange (t a b : ℕ) : flip t (block t a b) = block t b a := by
  rw [flip, (counts t a b).1, (counts t a b).2]

lemma sorted (t a b : ℕ) : (block t a b).Pairwise (· ≤ ·) := by
  rw [block, List.pairwise_append]
  simp [List.pairwise_replicate]

/-- comb.tableaux.schur.proof. Bender–Knuth exchange on a free block, with paired bound entries. -/
theorem certificate (t a b paired : ℕ) :
    let xs := block t a b
    flip t xs = block t b a ∧
    (flip t xs).Pairwise (· ≤ ·) ∧
    (∀ u d x y, Free t u x d → y ∈ flip t xs → Free t u y d) ∧
    flip t (flip t xs) = xs ∧
    (flip t xs).count t + paired = xs.count (t+1) + paired ∧
    (flip t xs).count (t+1) + paired = xs.count t + paired := by
  dsimp only
  rw [exchange, exchange, (counts t b a).1, (counts t b a).2,
      (counts t a b).1, (counts t a b).2]
  refine ⟨rfl, sorted _ _ _, ?_, rfl, rfl, rfl⟩
  intro u d x y hx hy
  apply remainsFree hx
  simp [block] at hy
  grind

end Arche.Lessons.TableauxAndPaths.Schur
