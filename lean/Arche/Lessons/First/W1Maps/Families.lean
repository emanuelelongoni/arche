import Mathlib.Data.Set.Image
import Mathlib.Tactic

/-! Certificates for `set.maps.by-parts.proof` and `set.maps.families-are-maps.proof`.

The product of a family is the type of its choice functions, `∀ i, X i`, and the disjoint union is
the type of pairs `(i, x)`, `Σ i, X i`. -/

namespace Arche.Lessons.First.W1Maps.Families

open Function

universe u v w
variable {I : Type u}

/-! ### Maps into a product and maps out of a disjoint union -/

section ByParts
variable (X : I → Type v) (S : Type w)

/-- The projection of the product to the factor `i`. -/
def proj (i : I) : (∀ j, X j) → X i := fun x => x i

/-- The inclusion of `X i` into the disjoint union. -/
def incl (i : I) : X i → Σ j, X j := fun x => ⟨i, x⟩

variable {X S}

/-- set.maps.by-parts.proof, step 1. -/
theorem into_product (a : ∀ i, S → X i) : ∃! m : S → ∀ i, X i, ∀ i, proj X i ∘ m = a i := by
  -- The condition says that the entry of `m s` at `i` is `a i s`.
  have cond : ∀ m : S → ∀ i, X i, (∀ i, proj X i ∘ m = a i) ↔ ∀ s i, m s i = a i s := fun m =>
    ⟨fun h s i => congrFun (h i) s, fun h i => funext fun s => h s i⟩
  refine ⟨fun s i => a i s, (cond _).2 fun _ _ => rfl, fun m hm => ?_⟩
  funext s i
  exact (cond m).1 hm s i

/-- set.maps.by-parts.proof, step 2. -/
theorem out_of_union (b : ∀ i, X i → S) : ∃! m : (Σ i, X i) → S, ∀ i, m ∘ incl X i = b i := by
  -- The condition says that `m (i, x) = b i x`.
  have cond : ∀ m : (Σ i, X i) → S, (∀ i, m ∘ incl X i = b i) ↔ ∀ i x, m ⟨i, x⟩ = b i x :=
    fun m => ⟨fun h i x => congrFun (h i) x, fun h i => funext fun x => h i x⟩
  refine ⟨fun z => b z.1 z.2, (cond _).2 fun _ _ => rfl, fun m hm => ?_⟩
  funext z
  obtain ⟨i, x⟩ := z
  exact (cond m).1 hm i x

/-- The case `I = ∅`: the product has exactly one element, the disjoint union has none, and there
is exactly one map from `S` to the first and exactly one from the second to `S`. -/
theorem empty_index [IsEmpty I] (X : I → Type v) (S : Type w) :
    (∃! _x : ∀ i, X i, True) ∧ IsEmpty (Σ i, X i) ∧
      (∃! _m : S → ∀ i, X i, True) ∧ ∃! _m : (Σ i, X i) → S, True := by
  refine ⟨⟨fun i => isEmptyElim i, trivial, fun x _ => funext fun i => isEmptyElim i⟩,
    ⟨fun z => isEmptyElim z.1⟩, ?_, ?_⟩
  · -- both maps come from the two parts, whose conditions are empty
    obtain ⟨m, _, hm⟩ := into_product (X := X) (S := S) fun i => isEmptyElim i
    exact ⟨m, trivial, fun m' _ => hm m' fun i => isEmptyElim i⟩
  · obtain ⟨m, _, hm⟩ := out_of_union (X := X) (S := S) fun i => isEmptyElim i
    exact ⟨m, trivial, fun m' _ => hm m' fun i => isEmptyElim i⟩

/-- **set.maps.by-parts.proof.** Parts (a) and (b), and the case of an empty index set. -/
theorem by_parts (X : I → Type v) (S : Type w) :
    (∀ a : ∀ i, S → X i, ∃! m : S → ∀ i, X i, ∀ i, proj X i ∘ m = a i) ∧
    (∀ b : ∀ i, X i → S, ∃! m : (Σ i, X i) → S, ∀ i, m ∘ incl X i = b i) ∧
    (IsEmpty I → (∃! _x : ∀ i, X i, True) ∧ IsEmpty (Σ i, X i) ∧
      (∃! _m : S → ∀ i, X i, True) ∧ ∃! _m : (Σ i, X i) → S, True) :=
  ⟨into_product, out_of_union, fun _ => empty_index X S⟩

end ByParts

/-! ### A family of sets is a map, read backwards -/

section Fibres
variable {E : Type v}

/-- The fibre of `p` over `i`. -/
def fibre {E : Type v} (p : E → I) (i : I) : Set E := p ⁻¹' {i}

/-- The map `(i, x) ↦ x` from the disjoint union of the fibres. -/
def q (p : E → I) : (Σ i, fibre p i) → E := fun z => z.2

/-- set.maps.families-are-maps.proof, step 1, the second claim. -/
theorem p_q (p : E → I) (z : Σ i, fibre p i) : p (q p z) = z.1 := z.2.2

/-- set.maps.families-are-maps.proof, step 1. -/
theorem q_bijective (p : E → I) : Bijective (q p) := by
  constructor
  · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ (h : x = y)
    subst h
    have hij : i = j := by
      calc i = p x := (p_q p ⟨i, x, hx⟩).symm
        _ = j := p_q p ⟨j, x, hy⟩
    subst hij
    rfl
  · intro x
    exact ⟨⟨p x, x, rfl⟩, rfl⟩

/-- The elements with the index `i` go exactly to the elements over `i`. -/
theorem q_image (p : E → I) (i : I) : q p '' {z | z.1 = i} = fibre p i := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (p_q p z).trans hz
  · intro hx
    exact ⟨⟨i, x, hx⟩, rfl, rfl⟩

/-- set.maps.families-are-maps.proof, step 2: the map `x ↦ (i, x)` into the fibre over `i` of the
map `(i, x) ↦ i`. -/
def toFibre (X : I → Type w) (i : I) (x : X i) :
    fibre (fun z : Σ j, X j => z.1) i := ⟨⟨i, x⟩, rfl⟩

/-- set.maps.families-are-maps.proof, step 2. -/
theorem toFibre_bijective (X : I → Type w) (i : I) : Bijective (toFibre X i) := by
  constructor
  · intro x y h
    have h1 : (⟨i, x⟩ : Σ j, X j) = ⟨i, y⟩ := congrArg Subtype.val h
    exact eq_of_heq (Sigma.mk.inj h1).2
  · rintro ⟨⟨j, x⟩, hj⟩
    have hj' : j = i := hj
    subst hj'
    exact ⟨x, rfl⟩

/-- A section of `p`. -/
def IsSection (p : E → I) (s : I → E) : Prop := p ∘ s = id

/-- set.maps.families-are-maps.proof, step 3: to be a section is to have all values in the fibres. -/
theorem isSection_iff (p : E → I) (s : I → E) : IsSection p s ↔ ∀ i, s i ∈ fibre p i :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- A section, sent to the family of its values. -/
def values (p : E → I) (s : {s : I → E // IsSection p s}) : ∀ i, fibre p i :=
  fun i => ⟨s.1 i, (isSection_iff p s.1).1 s.2 i⟩

/-- set.maps.families-are-maps.proof, step 3. -/
theorem values_bijective (p : E → I) : Bijective (values p) := by
  constructor
  · intro s t h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  · intro e
    exact ⟨⟨fun i => e i, (isSection_iff p _).2 fun i => (e i).2⟩, rfl⟩

/-- The last remark of the statement: sections and choice functions exist together, and then `p`
is surjective. -/
theorem section_iff_choice (p : E → I) :
    ((∃ s, IsSection p s) ↔ Nonempty (∀ i, fibre p i)) ∧
      ((∃ s, IsSection p s) → Surjective p) := by
  refine ⟨⟨fun ⟨s, hs⟩ => ⟨values p ⟨s, hs⟩⟩, fun ⟨e⟩ => ?_⟩, fun ⟨s, hs⟩ i => ?_⟩
  · obtain ⟨s, _⟩ := (values_bijective p).2 e
    exact ⟨s.1, s.2⟩
  · exact ⟨s i, (isSection_iff p s).1 hs i⟩

/-- **set.maps.families-are-maps.proof.** Parts (a), (b), (c) and the closing remark. -/
theorem families_are_maps (p : E → I) :
    -- (a)
    (Bijective (fun z : Σ i, fibre p i => (z.2 : E)) ∧
      (∀ z : Σ i, fibre p i, p z.2 = z.1) ∧
      ∀ i, (fun z : Σ i, fibre p i => (z.2 : E)) '' {z | z.1 = i} = fibre p i) ∧
    -- (b)
    (∀ (X : I → Type w) (i : I),
      Bijective (fun x : X i => (⟨⟨i, x⟩, rfl⟩ : fibre (fun z : Σ j, X j => z.1) i))) ∧
    -- (c)
    (∃ Φ : {s : I → E // p ∘ s = id} → ∀ i, fibre p i,
      (∀ s i, (Φ s i : E) = s.1 i) ∧ Bijective Φ) ∧
    -- the closing remark
    ((∃ s : I → E, p ∘ s = id) ↔ Nonempty (∀ i, fibre p i)) ∧
    ((∃ s : I → E, p ∘ s = id) → Surjective p) :=
  ⟨⟨q_bijective p, p_q p, q_image p⟩, toFibre_bijective,
    ⟨values p, fun _ _ => rfl, values_bijective p⟩, section_iff_choice p⟩

end Fibres

end Arche.Lessons.First.W1Maps.Families
