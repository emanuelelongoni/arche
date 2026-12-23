import Arche.Lessons.RealClosed.Conditions

/-! # Homomorphisms between ordered fields and conditions on signs -/

namespace Arche.Lessons.RealClosed.Embeddings
open Conditions Closed

universe u
variable {β : Type u} {R S : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S]

/-- The order of `S` extends the one of `R`, as the elements `≥ 0` of `R` are squares. -/
lemma strictMono [IsRealClosed R] (i : R →+* S) : StrictMono i := by
  refine Monotone.strictMono_of_injective (fun x y h => ?_) i.injective
  obtain ⟨z, hz⟩ := exists_sq_eq_sub h
  exact le_of_sq_eq_sub (z := i z) (by rw [← map_pow, hz, map_sub])

omit [IsStrictOrderedRing S] in
/-- The signs of the `pⱼ(c)` do not depend on the field. -/
lemma holds_comp {A : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A] (i : A →+* S)
    (hi : StrictMono i) (v : β → A) (c : Comb β) : c.Holds (fun b => i (v b)) ↔ c.Holds v := by
  induction c with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | zero p => rw [Comb.Holds, Comb.Holds, ← Poly.map_eval, map_eq_zero_iff i hi.injective]
  | pos p => rw [Comb.Holds, Comb.Holds, ← Poly.map_eval, ← map_zero i, hi.lt_iff_lt]
  | and c d hc hd => rw [Comb.Holds, Comb.Holds, hc, hd]
  | or c d hc hd => rw [Comb.Holds, Comb.Holds, hc, hd]

end Arche.Lessons.RealClosed.Embeddings
