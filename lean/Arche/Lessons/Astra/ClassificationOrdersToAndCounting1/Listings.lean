import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Small
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.TableDistinct
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Distinct16
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Valid16

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Listings
open Shared Tables

theorem small {G : Type} [Group G] (n : ℕ) (h : n=8 ∨ n=12) (sz : Nat.card G = n) :
    ∃ i : ℕ, i < 5 ∧ ∃ e : G ≃ Fin n,
      ∀ a b, (e (a*b)).val = op n (table n i) (e a).val (e b).val := by
  have count : Nat.card (Classes n) = 5 := by
    rcases h with rfl | rfl
    · exact Small.counts.1
    · exact Small.counts.2.1
  choose L e he using fun i : Fin 5 => Tables.valid n i.val (by omega)
  let q : Fin 5 → Classes n := fun i => Quotient.mk (iso n) (L i)
  have hinj : Function.Injective q := by
    intro i j hij
    obtain ⟨u⟩ := (show Nonempty ((L i).carrier ≃* (L j).carrier) from Quotient.exact hij)
    exact Fin.ext (TableDistinct.distinct n i j (by omega) (by omega) _ _ _ _ (he i) (he j) u)
  have surj := hinj.surjective_of_finite (Finite.equivFinOfCardEq count).symm
  let M : Model n := ⟨G,inferInstance,Nat.finite_of_card_ne_zero (by omega),sz⟩
  obtain ⟨i,hi⟩ := surj (Quotient.mk (iso n) M)
  obtain ⟨u⟩ := (show Nonempty (M.carrier ≃* (L i).carrier) from Quotient.exact hi.symm)
  refine ⟨i,i.isLt,u.toEquiv.trans (e i),?_⟩
  intro a b
  exact (congrArg (fun z => (e i z).val) (u.map_mul a b)).trans (he i _ _)

theorem big (n : ℕ) (h : n=16 ∨ n=24)
    (cover : ∀ M : Model n, ∃ i : ℕ, i < (if n=16 then 14 else 15) ∧
      ∃ e : M.carrier ≃ Fin n,
      ∀ a b, (e (a*b)).val = op n (if n=16 then Sixteen.table i else table n i)
        (e a).val (e b).val) :
    gnu n = (if n=16 then 14 else 15) := by
  let k := if n=16 then 14 else 15
  let t (i : ℕ) := if n=16 then Sixteen.table i else table n i
  have valid (i : Fin k) : ∃ M : Model n, ∃ e : M.carrier ≃ Fin n,
      ∀ a b, (e (a*b)).val = op n (t i) (e a).val (e b).val := by
    rcases h with rfl | rfl
    · exact Sixteen.valid i i.isLt
    · exact Tables.valid 24 i (.inr (.inr ⟨rfl,i.isLt⟩))
  choose L e he using valid
  suffices gnu n = Nat.card (Fin k) from this.trans (Nat.card_fin k)
  apply Rows.transfer L
  · intro M
    obtain ⟨j,hj,f,hf⟩ := cover M
    let i : Fin k := ⟨j,hj⟩
    refine ⟨i,⟨{ f.trans (e i).symm with map_mul' := ?_ }⟩⟩
    intro a b
    apply (e i).injective
    apply Fin.ext
    change ((e i) ((e i).symm (f (a*b)))).val =
      ((e i) ((e i).symm (f a) * (e i).symm (f b))).val
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hf a b
  · rintro i j ⟨u⟩
    apply Fin.ext
    rcases h with rfl | rfl
    · exact Distinct16.distinct i j i.isLt j.isLt _ _ _ _ (he i) (he j) u
    · exact TableDistinct.distinct 24 i j (.inr (.inr ⟨rfl,i.isLt⟩))
        (.inr (.inr ⟨rfl,j.isLt⟩)) _ _ _ _ (he i) (he j) u

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Listings
