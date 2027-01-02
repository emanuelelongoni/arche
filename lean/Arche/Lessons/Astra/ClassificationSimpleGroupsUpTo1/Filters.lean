import Mathlib
import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
import Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd
import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty


namespace Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Filters

open Arche.Lessons.Catalogue.Sylow
open SimpleInAlternating Subgroup
variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [Finite G] in
theorem even (h : 2 < Nat.card G) (H : Subgroup G) (gt : 1 < H.index) :
    EvenAction G (G ⧸ H) H.index := by
  apply evenAction _ gt H.index_eq_card.symm (moves_cosets H gt)
  intro s g
  have t := (IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker).resolve_left (by
    intro e
    have d := Subgroup.card_dvd_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp e)
    rw [show Nat.card ℤˣ = 2 by simp] at d
    exact h.not_ge (Nat.le_of_dvd two_pos d))
  exact MonoidHom.mem_ker.mp (t ▸ mem_top g)

omit [Finite G] in
theorem embed (h : 2 < Nat.card G) (H : Subgroup G) (k : ℕ) (hk : H.index = k)
    (gt : 1 < k) : ∃ f : G →* alternatingGroup (Fin k), Function.Injective f := by
  subst k
  obtain ⟨_,⟨e⟩,a,_⟩ := even h H gt
  obtain ⟨f,hf,_⟩ := a e
  exact ⟨f,hf⟩

omit [Finite G] in
theorem divides (h : 2 < Nat.card G) (H : Subgroup G) (gt : 1 < H.index) :
    Nat.card G ∣ H.index.factorial / 2 := (even h H gt).2.2.2

omit [Finite G] in
theorem nonab (np : ¬ (Nat.card G).Prime) : ∃ a b : G, a*b ≠ b*a := by
  by_contra! h
  let : IsMulCommutative G := ⟨⟨h⟩⟩
  exact np (Group.is_simple_iff_prime_card.mp inferInstance)

theorem sylow (h : 2 < Nat.card G) (np : ¬ (Nat.card G).Prime) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card G) : 1 < Nat.card (Sylow p G) ∧
      Nat.card G ∣ (Nat.card (Sylow p G)).factorial / 2 := by
  have gt := several (nonab np) p hp
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  rw [P.card_eq_index_normalizer] at gt ⊢
  exact ⟨gt,divides h _ gt⟩

theorem certificate (na : ∃ a b : G, a*b ≠ b*a) :
    (∀ p a : ℕ, p.Prime → Nat.card G ≠ p ^ a) ∧
    (∀ m : ℕ, Odd m → Nat.card G ≠ 2*m) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → 1 < Nat.card (Sylow p G)) ∧
    (∀ H : Subgroup G, 1 < H.index → EvenAction G (G ⧸ H) H.index) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      Nat.card G ∣ (Nat.card (Sylow p G)).factorial / 2) := by
  obtain ⟨x,y,ne⟩ := na
  have h : 2 < Nat.card G := by
    by_contra! le
    have n : 1 < Nat.card G := Finite.one_lt_card
    exact ne ((NoSimpleGroupBelowSixty.conclude (by rw [show Nat.card G = 2 by omega];decide)).2.2 x y)
  have np : ¬ (Nat.card G).Prime := fun pr => ne ((NoSimpleGroupBelowSixty.conclude pr).2.2 x y)
  refine ⟨?_,?_,fun p hp hd => ?_,even h,fun p hp hd => ?_⟩
  · intro p a hp eq
    have := Fact.mk hp
    have z := (IsPGroup.of_card eq).center_nontrivial
    have t : center G = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
      ((nontrivial_iff_ne_bot _).mp z)
    exact ne ((mem_center_iff.mp (show y ∈ center G by rw [t]; exact mem_top _)) x)
  · intro m hm eq
    obtain ⟨_,_,_,_,bad⟩ := OrderTwiceOdd.by_parity eq hm
    exact bad (by omega) inferInstance
  · have := Fact.mk hp
    exact (sylow h np p hd).1
  · have := Fact.mk hp
    exact (sylow h np p hd).2

end Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Filters
