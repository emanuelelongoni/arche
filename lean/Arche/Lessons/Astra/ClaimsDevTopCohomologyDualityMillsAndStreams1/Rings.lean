import Mathlib

set_option autoImplicit false
open Finset
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Rings

/-- Seven vertices with cyclic addition. -/
abbrev Town := Fin 7

def triangle (i : Town) (a : Bool) : Finset Town :=
  {i, i + (if a then 1 else 2), i+3}

/-- The link of zero read in cyclic order. -/
def spoke : Fin 6 → Town := ![1,3,2,6,4,5]

def sector (v : Town) (j : Fin 6) : Finset Town :=
  {v, v + spoke j, v + spoke (j+1)}

def label : Fin 6 → Town × Bool :=
  ![(0,true),(0,false),(6,true),(4,false),(4,true),(5,false)]

lemma base (j : Fin 6) : sector 0 j = triangle (label j).1 (label j).2 := by
  revert j
  decide

lemma translate (v i : Town) (a : Bool) :
    triangle (v+i) a = (triangle i a).image (v + ·) := by
  simp [triangle, add_assoc]

lemma shift (v : Town) (j : Fin 6) : sector v j = (sector 0 j).image (v + ·) := by
  simp [sector]

lemma unique : ∀ i j : Fin 6, sector 0 i = sector 0 j → i = j := by decide

lemma exhaustive : ∀ i : Town, ∀ a : Bool, 0 ∈ triangle i a → ∃ j, label j = (i,a) := by
  decide

/-- The six distinct triangles at each vertex are exhausted by the six successive
pairs of spokes. Successive triangles, including the last and first, share a road. -/
theorem seven (v : Town) :
    Function.Injective (sector v) ∧
    (∀ j, sector v j = triangle (v+(label j).1) (label j).2) ∧
    (∀ i a, v ∈ triangle i a → ∃ j, sector v j = triangle i a) ∧
    (∀ j, sector v j ∩ sector v (j+1) = {v, v + spoke (j+1)} ∧ v ≠ v + spoke (j+1)) ∧
    (Finset.univ.image (sector v)).card = 6 := by
  have inj : Function.Injective (sector v) := by
    intro i j he
    rw [shift v i,shift v j] at he
    exact unique i j (Finset.image_injective (add_right_injective v) he)
  have eq (j) : sector v j = triangle (v+(label j).1) (label j).2 := by
    rw [shift, base, translate]
  refine ⟨inj, eq, ?_, ?_, by rw [card_image_of_injective _ inj]; simp⟩
  · intro i a hv
    have hi : v+(i-v) = i := by abel
    have h : 0 ∈ triangle (i-v) a := by
      have h' : v ∈ (triangle (i-v) a).image (v + ·) := by rw [← translate, hi]; exact hv
      simpa [Finset.mem_image] using h'
    obtain ⟨j,hj⟩ := exhaustive _ _ h
    exact ⟨j,by rw [eq,hj]; simp [hi]⟩
  · intro j
    have h : ∀ i : Fin 6, sector 0 i ∩ sector 0 (i+1) = {0,spoke (i+1)} ∧
        0 ≠ spoke (i+1) := by decide
    rw [shift v j,shift v (j+1),← image_inter _ _ (add_right_injective v), (h j).1]
    simp [Ne.symm (h j).2]

section General

variable {V F : Type*} [DecidableEq V] [DecidableEq F] {n : ℕ} [NeZero n]

/-- Count the actual ordered pairs of successive faces. The left face of the
reversed edge is the right face of the original edge. -/
def crossings (L : V → V → F) (walk : Fin n → F) (x y : V) : ℤ :=
  ∑ i, if walk i = L y x ∧ walk (i+1) = L x y then 1 else 0

def clock (v x : V) : ℤ := if x = v then 1 else 0

/-- The ring is recorded by listing the spokes from v once in clockwise order.
An oriented shared edge is uniquely specified by its left and right triangles,
as two distinct triangles of a simplicial surface share at most one edge. -/
theorem ring (E : V → V → Prop) (rev : ∀ x y, E x y → E y x)
    (L : V → V → F)
    (uniqueEdge : ∀ x y a b, E x y → E a b → L x y = L a b → L y x = L b a →
      x = a ∧ y = b)
    (v : V) (spokes : Fin n → V) (walk : Fin n → F)
    (once : Function.Injective spokes) (allSpokes : ∀ x, E v x ↔ ∃ i, spokes i = x)
    (order : ∀ i, walk i = L v (spokes i) ∧ walk (i+1) = L (spokes i) v) :
    ∀ x y, E x y → crossings L walk x y - crossings L walk y x = clock v y - clock v x := by
  have count (x y : V) (e : E x y) : crossings L walk x y = clock v y := by
    have iff' (i : Fin n) :
        walk i = L y x ∧ walk (i+1) = L x y ↔ v = y ∧ spokes i = x := by
      rw [(order i).1,(order i).2]
      constructor
      · exact fun h => uniqueEdge _ _ _ _ ((allSpokes _).mpr ⟨i,rfl⟩) (rev _ _ e) h.1 h.2
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,rfl⟩
    unfold crossings clock
    simp_rw [iff']
    by_cases hv : v = y
    · subst y
      obtain ⟨j,rfl⟩ := (allSpokes x).mp (rev _ _ e)
      simp [once.eq_iff]
    · simp [hv,Ne.symm hv]
  exact fun x y e => by rw [count _ _ e, count _ _ (rev _ _ e)]

end General
end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Rings
