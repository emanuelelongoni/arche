import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

/-! The Sylow counts of a simple group of order sixty, shared by the certificates of the reading. -/

namespace Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared

open Subgroup Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type*} [Group G]

lemma card5 [Finite G] (hG : Nat.card G = 60) (P : Sylow 5 G) : Nat.card P = 5 := by
  simpa using sylowCard (p := 5) (n := 1) (m := 12) (by rw [hG]; rfl) (by decide) P

lemma card3 [Finite G] (hG : Nat.card G = 60) (P : Sylow 3 G) : Nat.card P = 3 := by
  simpa using sylowCard (p := 3) (n := 1) (m := 20) (by rw [hG]; rfl) (by decide) P

lemma card2 [Finite G] (hG : Nat.card G = 60) (P : Sylow 2 G) : Nat.card P = 4 := by
  simpa using sylowCard (p := 2) (n := 2) (m := 15) (by rw [hG]; rfl) (by decide) P

/-- In any group of order `60` the number of Sylow `5`-subgroups is one or six. -/
lemma oneOrSix [Finite G] (hG : Nat.card G = 60) :
    Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
  have a := allowed (p := 5) (G := G)
  rw [hG] at a
  have key : ∀ k ∈ List.range 61, k ∣ 60 → k % 5 = 1 → k = 1 ∨ k = 6 := by decide
  exact key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) a.1; omega)) a.1 a.2

lemma six [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 60) : Nat.card (Sylow 5 G) = 6 := by
  have several := severalOfSimple (G := G) (p := 5) (hG ▸ by decide) fun P e => by
    rw [card5 hG P, hG] at e; omega
  exact (oneOrSix hG).resolve_left (by omega)

/-- Four Sylow `3`-subgroups are too few, since `60` does not divide `4!`. -/
lemma ten [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 60) : Nat.card (Sylow 3 G) = 10 := by
  have several := severalOfSimple (G := G) (p := 3) (hG ▸ by decide) fun P e => by
    rw [card3 hG P, hG] at e; omega
  have a := allowed (p := 3) (G := G)
  have f := sylowDvdFactorial several
  rw [hG] at a f
  have key : ∀ k ∈ List.range 61, k ∣ 60 → k % 3 = 1 → 1 < k → k = 4 ∨ k = 10 := by decide
  refine (key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) a.1; omega)) a.1 a.2
    several).resolve_left fun four => ?_
  rw [four] at f
  exact absurd f (by decide)

end Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared
