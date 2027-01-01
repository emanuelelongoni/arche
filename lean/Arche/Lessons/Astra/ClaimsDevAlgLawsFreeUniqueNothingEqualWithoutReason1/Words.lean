import Arche.Lessons.Astra.ClaimsDevAlgLawsFreeUniqueNothingEqualWithoutReason1.Meet
namespace Arche.Lessons.Astra.ClaimsDevAlgLawsFreeUniqueNothingEqualWithoutReason1.Words

variable {α : Type}

def law (u v : List α) := ∀ (M : Type) [Monoid M] (f : α → M),
  (u.map f).prod = (v.map f).prod

def commLaw (u v : List α) := ∀ (M : Type) [CommMonoid M] (f : α → M),
  (u.map f).prod = (v.map f).prod

open Arche.Developments.NothingEqual.Claim1

variable [DecidableEq α]

def weight (a x : α) : ℕ := if x = a then 1 else 0

lemma counts (a : α) (l : List α) :
    (l.map (weight a)).sum = l.count a ∧
    (l.map (fun x => Multiplicative.ofAdd (weight a x))).prod =
      Multiplicative.ofAdd (l.count a) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ih.1, ih.2]
    have eq : weight a x + l.count a = (x::l).count a := by
      simp [weight, List.count_cons, add_comm]
    exact ⟨eq, congrArg Multiplicative.ofAdd eq⟩

theorem commute (u v : List α) : commLaw u v ↔ ∀ a, u.count a = v.count a := by
  constructor
  · intro h a
    have eq := h (Multiplicative ℕ) (fun x => Multiplicative.ofAdd (weight a x))
    rw [(counts a u).2, (counts a v).2] at eq
    exact Multiplicative.ofAdd.injective eq
  · intro h M inst f
    exact ((List.perm_iff_count.mpr h).map f).prod_eq

theorem certificate (u v : List α) (hu : u ≠ []) (hv : v ≠ []) :
    (law u v ↔ u = v) ∧
    (commLaw u v ↔ ∀ a, u.count a = v.count a) ∧
    (∀ a, u.count a ≠ v.count a →
      (u.map (weight a)).sum = u.count a ∧
      (v.map (weight a)).sum = v.count a ∧
      (u.map (weight a)).sum ≠ (v.map (weight a)).sum) ∧
    Meet.claim α u v hu hv := by
  refine ⟨(eq_iff_monoids u v).symm, commute u v, ?_, Meet.verified α u v hu hv⟩
  intro a ne
  exact ⟨(counts a u).1, (counts a v).1, by rwa [(counts a u).1, (counts a v).1]⟩

end Arche.Lessons.Astra.ClaimsDevAlgLawsFreeUniqueNothingEqualWithoutReason1.Words
