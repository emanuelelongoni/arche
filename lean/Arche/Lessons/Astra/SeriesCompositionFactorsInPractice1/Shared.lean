import Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shared

open Arche.Lessons.Catalogue.Sylow.SharedS06 Subgroup
open scoped SemidirectProduct
universe u

variable {G : Type*} [Group G] {p q : ℕ}

/-- The two nontrivial steps G > N > 1 with cyclic prime factors in either order. -/
def Two (G : Type*) [Group G] (p q : ℕ) : Prop :=
  ∃ N : Subgroup G, ∃ _ : N.Normal,
    (Nonempty (N ≃* C p) ∧ Nonempty (G ⧸ N ≃* C q)) ∨
    (Nonempty (N ≃* C q) ∧ Nonempty (G ⧸ N ≃* C p))

lemma bottom (h : Two G p q) :
    ∃ N : Subgroup G, N.Normal ∧
      ((Nat.card N = p ∧ N.index = q) ∨ (Nat.card N = q ∧ N.index = p)) := by
  obtain ⟨N,n,h⟩ := h
  refine ⟨N,n,?_⟩
  rw [index_eq_card]
  rcases h with ⟨⟨a⟩,⟨b⟩⟩|⟨⟨a⟩,⟨b⟩⟩
  · exact .inl ⟨(Nat.card_congr a.toEquiv).trans (cardC _),(Nat.card_congr b.toEquiv).trans (cardC _)⟩
  · exact .inr ⟨(Nat.card_congr a.toEquiv).trans (cardC _),(Nat.card_congr b.toEquiv).trans (cardC _)⟩

lemma order (h : Two G p q) : Nat.card G = p*q := by
  obtain ⟨N,_,h⟩ := bottom h
  rw [← N.card_mul_index]
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  exact mul_comm _ _

lemma fromNormal [Fact p.Prime] [Fact q.Prime] (h : Nat.card G = p*q)
    (N : Subgroup G) [N.Normal] (hn : Nat.card N = q) : Two G p q := by
  have hi : N.index = p := Nat.eq_of_mul_eq_mul_right (Fact.out : q.Prime).pos
    (by rw [← hn,N.index_mul_card,h,hn])
  exact ⟨N,inferInstance,.inr ⟨⟨mulEquivOfPrimeCardEq hn (cardC q)⟩,
    ⟨mulEquivOfPrimeCardEq hi (cardC p)⟩⟩⟩

def ListPQ.{v} (p q : ℕ) : Prop :=
  Two (C (p*q)) p q ∧
  (¬p ∣ q-1 → ∀ (G : Type v) [Group G], Two G p q → Nonempty (G ≃* C (p*q))) ∧
  (p ∣ q-1 → ∃ φ : C p →* MulAut (C q),
    NonAbelian (C q ⋊[φ] C p) ∧ Two (C q ⋊[φ] C p) p q ∧
    ∀ (G : Type v) [Group G], Two G p q →
      Nonempty (G ≃* C (p*q)) ∨ Nonempty (G ≃* C q ⋊[φ] C p))

lemma models [Fact p.Prime] [Fact q.Prime] :
    Two (C (p*q)) p q ∧ ∀ φ : C p →* MulAut (C q), Two (C q ⋊[φ] C p) p q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero (p*q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C (p*q))
  rw [cardC] at hg
  refine ⟨fromNormal (cardC _) (zpowers (g ^ p)) ?_,fun φ => ?_⟩
  · rw [Nat.card_zpowers]
    simpa [hg,Nat.mul_div_cancel _ hq.pos] using
      orderOf_pow_orderOf_div (x := g) (by rw [hg]; exact mul_ne_zero hp.ne_zero hq.ne_zero) (show q ∣ orderOf g by rw [hg]; exact dvd_mul_left _ _)
  · let f : C q ⋊[φ] C p →* C p := SemidirectProduct.rightHom
    have h : Nat.card (C q ⋊[φ] C p) = p*q := by rw [SemidirectProduct.card,cardC,cardC,mul_comm]
    have hi : f.ker.index = p := (Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective f (fun x => ⟨⟨1,x⟩,rfl⟩)).toEquiv).trans (cardC _)
    exact fromNormal h f.ker (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [hi,h] using f.ker.index_mul_card))

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Shared
