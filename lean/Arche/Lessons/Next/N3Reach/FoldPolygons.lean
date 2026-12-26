import Arche.Lessons.Next.N3Reach.FoldSufficient

/-! Which regular polygons can be drawn with ruler, compass and folds. -/

namespace Arche.Lessons.Next.N3Reach.FoldPolygons

open Arche.Lessons.Next.N3Reach.Fold

lemma not_eleven : ¬ ∃ a b : ℕ, Nat.totient 11 = 2^a * 3^b := by
  rintro ⟨a, b, h⟩
  have d : 5 ∣ 2^a * 3^b := h ▸ (by decide : 5 ∣ Nat.totient 11)
  obtain h | h := (Nat.Prime.dvd_mul Nat.prime_five).mp d
  · exact (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
  · exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h)

/-- fld.reach.fold-polygons.proof. The regular polygon with `n ≥ 3` sides can be drawn with ruler,
compass and folds if and only if `φ(n) = 2^a 3^b`. So those with 7, 9, 13 and 19 sides can be drawn,
and 11 is the smallest number of sides that cannot be reached. -/
theorem fold_polygons :
    (∀ n : ℕ, 3 ≤ n → (PolygonDrawn n ↔ ∃ a b : ℕ, n.totient = 2^a * 3^b)) ∧
    (PolygonDrawn 7 ∧ PolygonDrawn 9 ∧ PolygonDrawn 13 ∧ PolygonDrawn 19) ∧
    IsLeast {n : ℕ | 3 ≤ n ∧ ¬ PolygonDrawn n} 11 := by
  have main (n : ℕ) (hn : 3 ≤ n) : PolygonDrawn n ↔ ∃ a b : ℕ, n.totient = 2^a * 3^b :=
    ⟨FoldNecessary.necessary hn, FoldSufficient.sufficient hn⟩
  have yes {n : ℕ} (a b : ℕ) (hn : 3 ≤ n) (h : n.totient = 2^a * 3^b) : PolygonDrawn n :=
    (main n hn).mpr ⟨a, b, h⟩
  refine ⟨main, ⟨yes 1 1 (by decide) (by decide), yes 1 1 (by decide) (by decide),
    yes 2 1 (by decide) (by decide), yes 1 2 (by decide) (by decide)⟩,
    ⟨by decide, fun h => not_eleven ((main 11 (by decide)).mp h)⟩, ?_⟩
  rintro n ⟨hn, no⟩
  by_contra! lt
  apply no
  interval_cases n
  · exact yes 1 0 hn (by decide)
  · exact yes 1 0 hn (by decide)
  · exact yes 2 0 hn (by decide)
  · exact yes 1 0 hn (by decide)
  · exact yes 1 1 hn (by decide)
  · exact yes 2 0 hn (by decide)
  · exact yes 1 1 hn (by decide)
  · exact yes 2 0 hn (by decide)

end Arche.Lessons.Next.N3Reach.FoldPolygons
