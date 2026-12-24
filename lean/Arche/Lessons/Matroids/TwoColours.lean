import Mathlib
import Arche.Lessons.Matroids.Intersection
import Arche.Lessons.Matroids.Incidence

namespace Arche.Lessons.Matroids.TwoColours
open Finset
open Rado (Rank)

variable {E : Type} [DecidableEq E]

variable (M : Rank E)

variable [Fintype E]

variable {K : Type} [DecidableEq K] (colour : E → K)

def colours : Rank E where
  r S := (S.image colour).card
  bound _ := card_image_le
  mono h := card_le_card (image_mono _ h)
  sub S T := by
    rw [image_union]
    have l := card_le_card (image_inter_subset colour S T)
    have := card_union_add_card_inter (S.image colour) (T.image colour)
    omega

omit [Fintype E] in
lemma exchange {A B : Finset E} (a : Set.InjOn colour A) (b : Set.InjOn colour B)
    (lt : A.card < B.card) : ∃ e ∈ B \ A, Set.InjOn colour (insert e A : Finset E) := by
  have n : ¬ B.image colour ⊆ A.image colour := by
    intro h
    have := card_le_card h
    rw [card_image_iff.mpr a,card_image_iff.mpr b] at this
    omega
  obtain ⟨k,hk,nk⟩ := not_subset.mp n
  obtain ⟨e,he,rfl⟩ := mem_image.mp hk
  refine ⟨e,mem_sdiff.mpr ⟨he,fun h => nk (mem_image_of_mem _ h)⟩,card_image_iff.mp ?_⟩
  rw [image_insert,card_insert_of_notMem nk,card_image_iff.mpr a,
    card_insert_of_notMem (fun h => nk (mem_image_of_mem _ h))]

def remaining (L : Finset K) := univ.filter fun e => colour e ∉ L

/-- x.comb.matroids.two-colours.solution, in the graphic rank presentation. -/
theorem byRank (n : ℕ) (c : Finset E → ℕ)
    (graphic : ∀ Y, M.r Y + c Y = n) (connected : c univ = 1) :
    (∃ T : Finset E, M.r T = T.card ∧ T.card = n - 1 ∧ Set.InjOn colour T) ↔
      ∀ L : Finset K, c (remaining colour L) ≤ L.card + 1 := by
  have full := graphic univ
  obtain ⟨C,Y,mc,fc,eq,maxi,mini⟩ := Intersection.certificate M (colours colour)
  have step : (∃ T : Finset E, M.r T = T.card ∧ T.card = n - 1 ∧ Set.InjOn colour T) ↔
      ∀ Z, c Z ≤ ((univ \ Z).image colour).card + 1 := by
    constructor
    · rintro ⟨T,mt,nt,it⟩ Z
      have l := maxi T mt (card_image_iff.mpr it)
      have u := mini Z
      simp only [colours] at u
      have := graphic Z
      omega
    intro h
    have := h Y
    have := graphic Y
    have := M.mono (subset_univ C)
    simp only [colours] at eq
    exact ⟨C,mc,by omega,card_image_iff.mp fc⟩
  rw [step]
  constructor
  · intro h L
    have sub : (univ \ remaining colour L).image colour ⊆ L := by
      intro k hk
      obtain ⟨e,he,rfl⟩ := mem_image.mp hk
      simpa [remaining] using he
    exact (h _).trans (Nat.add_le_add_right (card_le_card sub) _)
  intro h Z
  let L := (univ \ Z).image colour
  have s : remaining colour L ⊆ Z := by
    intro e he
    by_contra ne
    exact (mem_filter.mp he).2 (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,ne⟩))
  have := M.mono s
  have := graphic (remaining colour L)
  have := graphic Z
  exact le_trans (by omega : c Z ≤ c (remaining colour L)) (h L)

open Incidence

/-- x.comb.matroids.two-colours.solution -/
theorem certificate {V : Type} [Fintype V] [DecidableEq V] (a b : E → V)
    (connected : cc a b univ = 1) :
    (∃ T : Finset E, T.card + cc a b T = Fintype.card V ∧ T.card = Fintype.card V - 1 ∧
      Set.InjOn colour T) ↔ ∀ L : Finset K, cc a b (remaining colour L) ≤ L.card + 1 := by
  have eq (T : Finset E) : T.card + cc a b T = Fintype.card V ↔ (graphicRank a b).r T = T.card := by
    change _ ↔ dim a b T ℚ = _
    have := rankCount a b T ℚ
    omega
  simp only [eq]
  exact byRank (graphicRank a b) colour _ _ (fun Y => rankCount a b Y ℚ) connected

end Arche.Lessons.Matroids.TwoColours
