import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Rows
import Arche.Lessons.Catalogue.Sylow.OrderPQSemidirect
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Models

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.PrimeRows
open Shared Rows

theorem prime {p : ℕ} (hp : p.Prime) : gnu p = 1 := by
  let := Fact.mk hp
  let L : Unit → Model p := fun _ => ⟨C p, inferInstance, inferInstance, Nat.card_zmod p⟩
  rw [transfer L _ (fun _ _ _ => Subsingleton.elim _ _)]
  · simp
  · intro M
    let := isCyclic_of_prime_card M.size
    exact ⟨(), ⟨mulEquivOfCyclicCardEq (M.size.trans (L ()).size.symm)⟩⟩

theorem pair {n : ℕ} (hn : n ≠ 0) (A B : Type) [Group A] [Group B]
    (ha : Nat.card A = n) (hb : Nat.card B = n) (sep : ¬ Nonempty (A ≃* B))
    (all : ∀ M : Model n, Nonempty (M.carrier ≃* A) ∨ Nonempty (M.carrier ≃* B)) :
    gnu n = 2 := by
  let := Nat.finite_of_card_ne_zero (ha.symm ▸ hn : Nat.card A ≠ 0)
  let := Nat.finite_of_card_ne_zero (hb.symm ▸ hn : Nat.card B ≠ 0)
  let L : Bool → Model n
    | false => ⟨A, inferInstance, inferInstance, ha⟩
    | true => ⟨B, inferInstance, inferInstance, hb⟩
  rw [transfer L]
  · simp
  · intro M
    exact (all M).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  · rintro (_|_) (_|_) ⟨e⟩
    · rfl
    · exact (sep ⟨e⟩).elim
    · exact (sep ⟨e.symm⟩).elim
    · rfl

theorem pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) (hd : p ∣ q-1) :
    gnu (p*q) = 2 := by
  let := Fact.mk hq
  have h := Catalogue.Sylow.OrderPQSemidirect.classification.{0} hp lt
  obtain ⟨N,law,⟨hn,_,hne⟩,hall,_⟩ := h.2.2 hd
  exact pair (mul_ne_zero hp.ne_zero hq.ne_zero) (C (p*q)) N h.1.1 hn
    (fun ⟨e⟩ => hne.false e) (fun M => hall M.carrier M.size)

theorem square {p : ℕ} (hp : p.Prime) : gnu (p^2) = 2 := by
  let := Fact.mk hp
  have h := PgroupsOrderPSquared1.Models.largest (p := p) (G := C (p^2)) (Nat.card_zmod _)
  exact pair (pow_ne_zero _ hp.ne_zero) (C (p^2)) (C p × C p) h.1 h.2.1
    (fun e => h.2.2.2.1 ⟨⟨MulEquiv.refl _⟩,e⟩)
    (fun M => (PgroupsOrderPSquared1.Models.largest (p := p) M.size).2.2.1)

theorem counts :
    gnu 17 = 1 ∧ gnu 19 = 1 ∧ gnu 21 = 2 ∧ gnu 22 = 2 ∧ gnu 23 = 1 ∧
    gnu 25 = 2 ∧ gnu 26 = 2 ∧ gnu 29 = 1 ∧ gnu 31 = 1 :=
  ⟨prime (by decide), prime (by decide), pq (p := 3) (q := 7) (by decide) (by decide)
    (by decide) (by decide), pq (p := 2) (q := 11) (by decide) (by decide) (by decide)
    (by decide), prime (by decide), square (p := 5) (by decide), pq (p := 2) (q := 13)
    (by decide) (by decide) (by decide) (by decide), prime (by decide), prime (by decide)⟩

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.PrimeRows
