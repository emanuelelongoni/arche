import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Rings

open SimpleGraph

/-- The cycle on the residues modulo n. -/
def ringGraph (n : ℕ) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ (x+1 = y ∨ y+1 = x)
  symm := ⟨by rintro x y ⟨ne,h⟩; exact ⟨ne.symm,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Both coordinates must move, so the first coordinate changes rows. -/
def tensor (n : ℕ) : SimpleGraph (ZMod 2 × ZMod n) where
  Adj x y := x.1 ≠ y.1 ∧ (ringGraph n).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- No edges between the two rows. -/
def copies (n : ℕ) : SimpleGraph (ZMod 2 × ZMod n) where
  Adj x y := x.1 = y.1 ∧ (ringGraph n).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

private theorem flip : ∀ a b : ZMod 2, a ≠ b ↔ a+1 = b := by decide

private theorem oddRing {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    Nonempty (ringGraph (2*n) ≃g tensor n) := by
  let _ : Fact (1 < n) := ⟨by omega⟩
  let e := ZMod.chineseRemainder (Nat.coprime_two_left.mpr ho)
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro x y
  change ((e x).1 ≠ (e y).1 ∧ (ringGraph n).Adj (e x).2 (e y).2) ↔
    (x ≠ y ∧ (x+1 = y ∨ y+1 = x))
  constructor
  · rintro ⟨ne,_,h⟩
    refine ⟨fun xy => ne (by rw [xy]),?_⟩
    rcases h with f | f
    · left
      apply e.injective
      rw [map_add,map_one]
      exact Prod.ext ((flip _ _).mp ne) f
    · right
      apply e.injective
      rw [map_add,map_one]
      exact Prod.ext ((flip _ _).mp ne.symm) f
  · have step (a b : ZMod (2*n)) (h : a+1 = b) : (tensor n).Adj (e a) (e b) := by
      subst b
      rw [map_add,map_one]
      exact ⟨(flip _ _).mpr rfl, by change (e a).2 ≠ (e a).2 + 1; simp, Or.inl rfl⟩
    rintro ⟨_,h|h⟩
    · exact step x y h
    · exact (step y x h).symm

private theorem evenRing {n : ℕ} (he : Even n) : Nonempty (copies n ≃g tensor n) := by
  let p := ZMod.castHom (even_iff_two_dvd.mp he) (ZMod 2)
  let e : (ZMod 2 × ZMod n) ≃ (ZMod 2 × ZMod n) :=
    ⟨fun x => (x.1 + p x.2,x.2), fun x => (x.1 - p x.2,x.2),
      by intro x; simp, by intro x; simp⟩
  refine ⟨⟨e,?_⟩⟩
  rintro ⟨a,x⟩ ⟨b,y⟩
  change (a+p x ≠ b+p y ∧ (ringGraph n).Adj x y) ↔ (a=b ∧ (ringGraph n).Adj x y)
  apply and_congr_left
  rintro ⟨_,h|h⟩
  · rw [← h,map_add,map_one,flip,← add_assoc,add_left_inj,add_left_inj]
  · rw [← h,map_add,map_one,ne_comm,flip,← add_assoc,add_left_inj,add_left_inj,eq_comm]

theorem certificate (n : ℕ) (hn : 3 ≤ n) :
    (Odd n → Nonempty (tensor n ≃g ringGraph (2*n))) ∧
    (Even n → Nonempty (tensor n ≃g copies n)) :=
  ⟨fun ho => (oddRing hn ho).map (fun f => f.symm),
    fun he => (evenRing he).map (fun f => f.symm)⟩

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Rings

