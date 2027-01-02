import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset

/-! A hand chooses one of its ordered rows. Count the incidences in both directions. -/
namespace Arche.Lessons.Astra.ClaimsMatchingC1.Cards
open Finset

abbrev Hand (N : ℕ) := {s : Finset (Fin N) // s.card = 5}
abbrev Row (N : ℕ) := Fin 4 ↪ Fin N

variable {N : ℕ}

/-- Every card shown has to come from this hand. Distinctness is built into the row. -/
def Allows (s : Hand N) (r : Row N) : Prop := ∀ i, r i ∈ s.val

instance (s : Hand N) (r : Row N) : Decidable (Allows s r) := by unfold Allows; infer_instance

theorem rows_per_hand (s : Hand N) : (univ.bipartiteAbove Allows s).card = 120 := by
  let put (f : Fin 4 ↪ ↥s.val) : Row N := f.trans (Function.Embedding.subtype _)
  have count : (univ : Finset (Fin 4 ↪ ↥s.val)).card = 120 := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, s.property, Fintype.card_fin]
    decide
  rw [← count]
  symm
  apply card_bij (fun f _ => put f)
  · exact fun f _ => (mem_bipartiteAbove _).mpr ⟨mem_univ _,fun i => (f i).property⟩
  · intro f _ g _ h
    exact Function.Embedding.ext fun i => Subtype.ext (DFunLike.congr_fun h i)
  · intro r hr
    have h := ((mem_bipartiteAbove _).mp hr).2
    let f : Fin 4 ↪ ↥s.val := ⟨fun i => ⟨r i,h i⟩,fun i j he => r.injective (congrArg Subtype.val he)⟩
    exact ⟨f,mem_univ _,rfl⟩

theorem hands_per_row (r : Row N) : (univ.bipartiteBelow Allows r).card = N - 4 := by
  let S := univ.map r
  have hs : S.card = 4 := by simp [S]
  have count : Sᶜ.card = N - 4 := by rw [card_compl, hs, Fintype.card_fin]
  have size (x) (hx : x ∈ Sᶜ) : (insert x S).card = 5 := by
    rw [card_insert_of_notMem (mem_compl.mp hx),hs]
  rw [← count]
  symm
  apply card_bij (fun x hx => (⟨insert x S, size x hx⟩ : Hand N))
  · intro x _
    exact (mem_bipartiteBelow _).mpr ⟨mem_univ _, fun i =>
      mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩)⟩
  · intro x hx y _ h
    have he : insert x S = insert y S := congrArg Subtype.val h
    exact (mem_insert.mp (he ▸ mem_insert_self x S : x ∈ insert y S)).resolve_right
      (mem_compl.mp hx)
  · intro s h
    have ha := ((mem_bipartiteBelow _).mp h).2
    have sub : S ⊆ s.val := by
      intro a h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact ha i
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < s.val.card by rw [hs,s.property]; decide)
    refine ⟨x,mem_compl.mpr hn, Subtype.ext ?_⟩
    exact eq_of_subset_of_card_le (insert_subset hx sub)
      (by rw [s.property, size x (mem_compl.mpr hn)])

/-- An injective choice of a legal ordered row for every hand exists exactly up to 124 cards. -/
theorem card_trick (N : ℕ) (hN : 5 ≤ N) :
    (∃ f : Hand N → Row N, Function.Injective f ∧ ∀ s, Allows s (f s)) ↔ N ≤ 124 := by
  classical
  constructor
  · rintro ⟨f,hf,_⟩
    have balance : Fintype.card (Hand N) * 120 = Fintype.card (Row N) * (N-4) := by
      simpa only [card_univ] using card_mul_eq_card_mul (Allows (N := N))
        (s := univ) (t := univ) (fun s _ => rows_per_hand s) (fun r _ => hands_per_row r)
    have le := Nat.mul_le_mul_right 120 (Fintype.card_le_of_injective f hf)
    rw [balance] at le
    have pos : 0 < Fintype.card (Row N) :=
      Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb (by omega : 4 ≤ N)⟩
    have := Nat.le_of_mul_le_mul_left le pos
    omega
  · intro h
    let rows (s : Hand N) := univ.bipartiteAbove Allows s
    have hall (A : Finset (Hand N)) : A.card ≤ (A.biUnion rows).card := by
      let B := A.biUnion rows
      have left (s) (hs : s ∈ A) : 120 ≤ (B.bipartiteAbove Allows s).card := by
        rw [← rows_per_hand s]
        apply card_le_card
        intro r hr
        exact (mem_bipartiteAbove _).mpr ⟨mem_biUnion.mpr ⟨s,hs,hr⟩,
          ((mem_bipartiteAbove _).mp hr).2⟩
      have right (r) (_ : r ∈ B) : (A.bipartiteBelow Allows r).card ≤ 120 := by
        calc
          _ ≤ (univ.bipartiteBelow Allows r).card := card_le_card
            (filter_subset_filter _ (subset_univ _))
          _ = N - 4 := hands_per_row r
          _ ≤ 120 := by omega
      exact Nat.le_of_mul_le_mul_right (card_mul_le_card_mul Allows left right) (by decide)
    obtain ⟨f,hf,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' rows).mp hall
    exact ⟨f,hf,fun s => ((mem_bipartiteAbove _).mp (hg s)).2⟩

end Arche.Lessons.Astra.ClaimsMatchingC1.Cards
