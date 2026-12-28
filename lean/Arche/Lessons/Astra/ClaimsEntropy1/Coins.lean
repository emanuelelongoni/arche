import Mathlib

namespace Arche.Lessons.Astra.ClaimsEntropy1.Coins

open Finset

abbrev Coin := Fin 13
/-- The Boolean is true for a heavy counterfeit and false for a light one. -/
abbrev State := Coin × Bool
abbrev Outcome := Fin 3

structure Weighing where
  left : Finset Coin
  right : Finset Coin
  separate : Disjoint left right
  equal : left.card = right.card

/-- Zero is level, one means the left pan goes down, two the right. -/
def weigh (w : Weighing) (s : State) : Outcome :=
  if s.1 ∈ w.left then (if s.2 then 1 else 2)
  else if s.1 ∈ w.right then (if s.2 then 2 else 1)
  else 0

structure Plan where
  first : Weighing
  second : Outcome → Weighing
  third : Outcome → Outcome → Weighing
  answer : Outcome → Outcome → Outcome → State

def rest (p : Plan) (o : Outcome) (s : State) : Outcome × Outcome :=
  let b := weigh (p.second o) s
  (b, weigh (p.third o b) s)

def run (p : Plan) (s : State) : State :=
  let a := weigh p.first s
  let bc := rest p a s
  p.answer a bc.1 bc.2

lemma capacity (p : Plan) (ok : ∀ s, run p s = s)
    (o : Outcome) (S : Finset State) (h : ∀ s ∈ S, weigh p.first s = o) :
    S.card ≤ 9 := by
  have b : S.card ≤ (univ : Finset (Outcome × Outcome)).card := by
    refine card_le_card_of_injOn (rest p o) (fun _ _ => mem_univ _) ?_
    intro s hs t ht eq
    change rest p o s = rest p o t at eq
    rw [← ok s, ← ok t]
    simp only [run, h s hs, h t ht, eq]
  simpa [Outcome] using b

theorem certificate : ¬ ∃ p : Plan, ∀ s, run p s = s := by
  rintro ⟨p, ok⟩
  let L := p.first.left
  let R := p.first.right
  have hd : Disjoint L R := p.first.separate
  have he : L.card = R.card := p.first.equal
  have down := capacity p ok 1 ((L ×ˢ {true}) ∪ (R ×ˢ {false})) (by
    rintro ⟨x,b⟩ hx
    simp only [mem_union, mem_product, mem_singleton] at hx
    rcases hx with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · simp [weigh, show x ∈ p.first.left from hx]
    · have hn : x ∉ L := fun hm => disjoint_left.mp hd hm hx
      simp [weigh, show x ∉ p.first.left from hn, show x ∈ p.first.right from hx])
  have dis : Disjoint (L ×ˢ ({true} : Finset Bool)) (R ×ˢ ({false} : Finset Bool)) := by
    exact disjoint_left.mpr fun _ h k =>
      disjoint_left.mp hd (mem_product.mp h).1 (mem_product.mp k).1
  rw [card_union_of_disjoint dis, card_product, card_product, card_singleton, card_singleton] at down
  have level := capacity p ok 0 ((univ \ (L ∪ R)) ×ˢ univ) (by
    rintro ⟨x,b⟩ hx
    have hn := (mem_sdiff.mp (mem_product.mp hx).1).2
    simp only [mem_union, not_or, L, R] at hn
    simp [weigh, hn.1, hn.2])
  rw [card_product, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hd,
    card_univ, card_univ, Fintype.card_bool, show Fintype.card Coin = 13 by simp [Coin]] at level
  omega

end Arche.Lessons.Astra.ClaimsEntropy1.Coins
