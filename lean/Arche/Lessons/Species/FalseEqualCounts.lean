import Arche.Lessons.Species.Operations
import Mathlib.Order.Fin.Finset
import Mathlib.Data.Fintype.Perm

/-!
Linear orders and permutations: equal numbers of structures, but no isomorphism of species.
-/

namespace Arche.Lessons.Species.FalseEqualCounts
open Shared Shared.Joyal Operations

/-- A numbering of `U` gives a linear order of `U`. -/
def ofNumbering {U : Type} [Finite U] {n : ℕ} (σ : U ≃ Fin n) : orders.Str U :=
  ⟨fun x y => σ x < σ y, (RelEmbedding.preimage σ.toEmbedding (· < ·)).isStrictTotalOrder⟩

/-- Each linear order of a set with `n` elements comes from exactly one numbering. -/
lemma ofNumbering_bijective {U : Type} [Fintype U] {n : ℕ} (h : Fintype.card U = n) :
    Function.Bijective (ofNumbering : (U ≃ Fin n) → orders.Str U) := by
  classical
  constructor
  · intro σ τ e
    have e' (x y : U) : σ x < σ y ↔ τ x < τ y :=
      iff_of_eq (congrFun (congrFun (congrArg Subtype.val e) x) y)
    let f : Fin n ≃o Fin n := StrictMono.orderIsoOfSurjective (σ.symm.trans τ)
      (fun a b hab => (e' _ _).mp (by simpa using hab)) (Equiv.surjective _)
    have hf : f = OrderIso.refl _ := Subsingleton.elim _ _
    ext x
    have := congrArg (fun g : Fin n ≃o Fin n => g (σ x)) hf
    simp only [OrderIso.refl_apply] at this
    rw [← this]
    simp [f]
  · rintro ⟨r, hr⟩
    let := linearOrderOfSTO r
    refine ⟨(Fintype.orderIsoFinOfCardEq U h).symm.toEquiv, Subtype.ext (funext₂ fun x y => ?_)⟩
    exact propext (Fintype.orderIsoFinOfCardEq U h).symm.lt_iff_lt

lemma count_orders (n : ℕ) : orders.count n = n.factorial := by
  rw [count, ← Nat.card_congr (Equiv.ofBijective _ (ofNumbering_bijective (Fintype.card_fin n))),
    Nat.card_eq_fintype_card, Fintype.card_equiv (Equiv.refl _), Fintype.card_fin]

lemma count_perms (n : ℕ) : perms.count n = n.factorial := by
  refine (Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n))).trans ?_
  rw [Fintype.card_perm, Fintype.card_fin]

/-- The exchange of the two elements of a set with two elements. -/
def exchange : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

/-- `S[σ]` fixes both permutations. -/
lemma perms_fixed (π : perms.Str (Fin 2)) : perms.map exchange π = π := by
  have h : ∀ π : Equiv.Perm (Fin 2), (exchange.symm.trans π).trans exchange = π := by decide
  exact h π

/-- `L[σ]` exchanges the orders `1 < 2` and `2 < 1`. -/
lemma orders_moved : orders.map exchange (ofNumbering (Equiv.refl (Fin 2))) =
      ofNumbering exchange ∧
    orders.map exchange (ofNumbering exchange) = ofNumbering (Equiv.refl (Fin 2)) ∧
    ofNumbering exchange ≠ ofNumbering (Equiv.refl (Fin 2)) := by
  refine ⟨rfl, Subtype.ext (funext₂ fun x y => ?_), fun h => ?_⟩
  · change (exchange (exchange x) < exchange (exchange y)) = (x < y)
    simp [exchange]
  · have h' := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    have : ¬ ((exchange 0 : Fin 2) < exchange 1) := by decide
    exact this (h'.mpr (by decide : (0 : Fin 2) < 1))

/-- `comb.species.false-equal-counts.witness`: the species of linear orders and of permutations
have the same exponential series, with `n!` structures on `n` points, and are not isomorphic. -/
theorem witness : (∀ n, orders.count n = n.factorial ∧ perms.count n = n.factorial) ∧
    egf orders = egf perms ∧ IsEmpty (Iso orders perms) := by
  refine ⟨fun n => ⟨count_orders n, count_perms n⟩, ?_, ⟨fun α => ?_⟩⟩
  · ext n
    simp [egf, count_orders, count_perms]
  · have h (a : orders.Str (Fin 2)) : orders.map exchange a = a := by
      apply (α.app (Fin 2)).injective
      rw [α.nat, perms_fixed]
    exact orders_moved.2.2 (orders_moved.1.symm.trans (h _))

end Arche.Lessons.Species.FalseEqualCounts
