import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.set.maps.by-parts.known-in-pieces.yaml`.

`Nat.card` is the number of elements of a finite set. It is `0` for an infinite set too, so wherever the
answer is `0` the theorem also says that the set is empty. The disjoint union of two sets is `X₁ ⊕ X₂`,
and `Sum.inl`, `Sum.inr` are the maps into it.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.KnownInPieces

open Function

/-! ### Seen piece by piece -/

/-- The map `f` is constant on the set `A`: any two points of `A` have the same value. -/
def ConstantOn {X Y : Type*} (f : X → Y) (A : Set X) : Prop := ∀ x ∈ A, ∀ y ∈ A, f x = f y

/-- On a set `X` that is cut into two non-empty parts, some map is `1` on one part and `2` on the other. It
is constant on each part, and not constant. -/
theorem two_values {X : Type*} (A : Set X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) : ∃ f : X → ℤ,
    (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ Aᶜ, f x = 2) ∧
    ConstantOn f A ∧ ConstantOn f Aᶜ ∧ ¬ ConstantOn f Set.univ := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h1 : ∀ x ∈ A, (if x ∈ A then (1 : ℤ) else 2) = 1 := fun x hx => ite_eq_left hx
  have h2 : ∀ x ∈ Aᶜ, (if x ∈ A then (1 : ℤ) else 2) = 2 := fun x hx => ite_eq_right hx
  refine ⟨fun x => if x ∈ A then 1 else 2, h1, h2, fun x hx y hy => (h1 x hx).trans (h1 y hy).symm,
    fun x hx y hy => (h2 x hx).trans (h2 y hy).symm, fun H => ?_⟩
  have := ((h1 a ha).symm.trans (H a trivial b trivial)).trans (h2 b hb)
  exact absurd this (by decide)

/-- Drill `dev.set.maps.by-parts.known-in-pieces/checked-on-pieces`. Let the pieces `P i` cover `X`, with
any set of indices. If `f` is positive on each piece, it is positive, and if `f = g` on each piece, then
`f = g`. "Constant" and "only finitely many values" do not pass from the pieces to the whole. For the
first, let `f` be `1` on a set `A` and `2` on the rest, where neither is empty. For the second, let the
pieces be the sets `{n}` and `f n = n`: there is one value on each piece, and infinitely many in all.
With finitely many pieces, "only finitely many values" does pass to the whole. -/
theorem checked_on_pieces :
    (∀ (X I : Type*) (P : I → Set X), ⋃ i, P i = Set.univ → ∀ f g : X → ℤ,
      ((∀ i, ∀ x ∈ P i, 0 < f x) → ∀ x, 0 < f x) ∧
      ((∀ i, ∀ x ∈ P i, f x = g x) → f = g)) ∧
    (¬ ∀ (X I : Type) (P : I → Set X), ⋃ i, P i = Set.univ → ∀ f : X → ℤ,
      (∀ i, ConstantOn f (P i)) → ConstantOn f Set.univ) ∧
    (¬ ∀ (X I : Type) (P : I → Set X), ⋃ i, P i = Set.univ → ∀ f : X → ℤ,
      (∀ i, (f '' P i).Finite) → (Set.range f).Finite) ∧
    (∀ (X : Type*) (A : Set X), A.Nonempty → Aᶜ.Nonempty → ∃ f : X → ℤ,
      (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ Aᶜ, f x = 2) ∧
      ConstantOn f A ∧ ConstantOn f Aᶜ ∧ ¬ ConstantOn f Set.univ) ∧
    (⋃ n : ℕ, ({n} : Set ℕ) = Set.univ ∧ (∀ n : ℕ, (fun k : ℕ => (k : ℤ)) '' {n} = {(n : ℤ)}) ∧
      (Set.range fun k : ℕ => (k : ℤ)).Infinite) ∧
    (∀ (X I : Type*) [Finite I] (P : I → Set X), ⋃ i, P i = Set.univ → ∀ f : X → ℤ,
      (∀ i, (f '' P i).Finite) → (Set.range f).Finite) := by
  have cov : ⋃ n : ℕ, ({n} : Set ℕ) = Set.univ := Set.iUnion_of_singleton ℕ
  have inf : (Set.range fun k : ℕ => (k : ℤ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  refine ⟨fun X I P hP f g => ⟨fun h x => ?_, fun h => funext fun x => ?_⟩, fun H => ?_, fun H => ?_,
    fun X A => two_values A, ⟨cov, fun n => Set.image_singleton, inf⟩, fun X I _ P hP f h => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP ▸ Set.mem_univ x)
    exact h i x hi
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP ▸ Set.mem_univ x)
    exact h i x hi
  · obtain ⟨f, -, -, h1, h2, h3⟩ := two_values ({true} : Set Bool) ⟨true, rfl⟩ ⟨false, by simp⟩
    refine h3 (H Bool Bool (fun b => if b then {true} else {true}ᶜ) ?_ f fun b => ?_)
    · refine Set.eq_univ_of_forall fun b => Set.mem_iUnion.mpr ⟨b, ?_⟩
      cases b <;> simp
    · cases b
      · simpa using h2
      · simpa using h1
  · exact inf (H ℕ ℕ (fun n => {n}) cov _ fun n => (Set.finite_singleton n).image _)
  · rw [← Set.image_univ, ← hP, Set.image_iUnion]
    exact Set.finite_iUnion h

/-- The set `X = {1, 2, 3, 4, 5, 6}`. -/
abbrev Six := {n : ℕ // n ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ)}

/-- The piece `{1, 2, 3}` of `X`. -/
abbrev Low := {x : Six // x.1 ∈ ({1, 2, 3} : Finset ℕ)}

/-- The piece `{3, 4, 5, 6}` of `X`. -/
abbrev High := {x : Six // x.1 ∈ ({3, 4, 5, 6} : Finset ℕ)}

/-- The two restrictions of a map on `X` to the pieces. -/
def restrictions (h : Six → Fin 2) : (Low → Fin 2) × (High → Fin 2) := (fun x => h x, fun x => h x)

/-- Drill `dev.set.maps.by-parts.known-in-pieces/how-many-fit`. There are `8 · 16 = 128` pairs of maps on
the two pieces, and `64` of them are the two restrictions of one map on `X`. A pair is so exactly if the
two maps agree at `3`, and then the map on `X` is unique. There are `64` maps on `X`. -/
theorem how_many_fit :
    Nat.card ((Low → Fin 2) × (High → Fin 2)) = 128 ∧
    Nat.card {p : (Low → Fin 2) × (High → Fin 2) // ∃ h, restrictions h = p} = 64 ∧
    (Nat.card (Low → Fin 2) = 8 ∧ Nat.card (High → Fin 2) = 16) ∧
    (∀ p : (Low → Fin 2) × (High → Fin 2), (∃ h, restrictions h = p) ↔
      p.1 ⟨⟨3, by decide⟩, by decide⟩ = p.2 ⟨⟨3, by decide⟩, by decide⟩) ∧
    (∀ p, (∃ h, restrictions h = p) → ∃! h, restrictions h = p) ∧
    Nat.card (Six → Fin 2) = 64 := by
  have cover : ∀ x : Six, x.1 ∈ ({1, 2, 3} : Finset ℕ) ∨ x.1 ∈ ({3, 4, 5, 6} : Finset ℕ) := by
    decide
  have meet : ∀ x : Six, x.1 ∈ ({1, 2, 3} : Finset ℕ) → x.1 ∈ ({3, 4, 5, 6} : Finset ℕ) →
      x = ⟨3, by decide⟩ := by decide
  have inj : Injective restrictions := fun h k e => funext fun x => by
    rcases cover x with hx | hx
    · exact congrFun (congrArg Prod.fst e) ⟨x, hx⟩
    · exact congrFun (congrArg Prod.snd e) ⟨x, hx⟩
  have six : Nat.card (Six → Fin 2) = 64 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, show Fintype.card Six = 6 by decide]
    rfl
  have low : Nat.card (Low → Fin 2) = 8 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, show Fintype.card Low = 3 by decide]
    rfl
  have high : Nat.card (High → Fin 2) = 16 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, show Fintype.card High = 4 by decide]
    rfl
  refine ⟨by rw [Nat.card_prod, low, high], ?_, ⟨low, high⟩, fun p => ⟨?_, fun h => ?_⟩, ?_, six⟩
  · rw [← six]
    exact (Nat.card_congr (Equiv.ofInjective _ inj)).symm
  · rintro ⟨h, rfl⟩
    rfl
  · refine ⟨fun x => if hx : x.1 ∈ ({1, 2, 3} : Finset ℕ) then p.1 ⟨x, hx⟩ else
      p.2 ⟨x, (cover x).resolve_left hx⟩, Prod.ext (funext fun x => dite_eq_left x.2) (funext fun x => ?_)⟩
    obtain ⟨x, hx⟩ := x
    by_cases k : x.1 ∈ ({1, 2, 3} : Finset ℕ)
    · obtain rfl := meet x k hx
      exact h
    · exact dite_eq_right k
  · rintro p ⟨h, rfl⟩
    exact ⟨h, rfl, fun k e => inj e⟩

/-! ### Side by side, or one of each -/

/-- Drill `dev.set.maps.by-parts.known-in-pieces/sum-and-product`. For four different elements `a`, `b`,
`c`, `d` of any set, let `X₁ = {a, b}` and `X₂ = {b, c, d}`. The union has `4` elements, the disjoint
union `5`, the product `6`; there are `32` maps from the disjoint union to `{0, 1}` and `36` maps from
`{0, 1}` to the product. The union is `{a, b, c, d}`, and exactly two elements of the disjoint union stand
for `b`, one from each set. A map from the disjoint union is a pair of maps, one on each set, and a map to
the product is a pair of maps, one to each factor: `4 · 8 = 32` and `4 · 9 = 36`. -/
theorem sum_and_product {U : Type*} (a b c d : U) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (X₁ X₂ : Set U) (h₁ : X₁ = {a, b})
    (h₂ : X₂ = {b, c, d}) :
    (X₁ ∪ X₂).ncard = 4 ∧
    Nat.card (X₁ ⊕ X₂) = 5 ∧
    Nat.card (X₁ × X₂) = 6 ∧
    Nat.card (X₁ ⊕ X₂ → Fin 2) = 32 ∧
    Nat.card (Fin 2 → X₁ × X₂) = 36 ∧
    X₁ ∪ X₂ = {a, b, c, d} ∧
    (∃ (k₁ : b ∈ X₁) (k₂ : b ∈ X₂), ∀ z : X₁ ⊕ X₂,
      Sum.elim Subtype.val Subtype.val z = b ↔ z = Sum.inl ⟨b, k₁⟩ ∨ z = Sum.inr ⟨b, k₂⟩) ∧
    (Nat.card X₁ = 2 ∧ Nat.card X₂ = 3) ∧
    Bijective (fun h : X₁ ⊕ X₂ → Fin 2 => (h ∘ Sum.inl, h ∘ Sum.inr)) ∧
    Bijective (fun h : Fin 2 → X₁ × X₂ => (Prod.fst ∘ h, Prod.snd ∘ h)) ∧
    (Nat.card (X₁ → Fin 2) = 4 ∧ Nat.card (X₂ → Fin 2) = 8) ∧
    (Nat.card (Fin 2 → X₁) = 4 ∧ Nat.card (Fin 2 → X₂) = 9) := by
  have c₁ : Nat.card X₁ = 2 := by rw [Nat.card_coe_set_eq, h₁, Set.ncard_pair hab]
  have c₂ : Nat.card X₂ = 3 := by
    rw [Nat.card_coe_set_eq, h₂]
    exact Set.ncard_eq_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl⟩
  have : Finite X₁ := Nat.finite_of_card_ne_zero (by omega)
  have : Finite X₂ := Nat.finite_of_card_ne_zero (by omega)
  have un : X₁ ∪ X₂ = {a, b, c, d} := by
    rw [h₁, h₂]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨?_, by rw [Nat.card_sum, c₁, c₂], by rw [Nat.card_prod, c₁, c₂],
    by rw [Nat.card_fun, Nat.card_sum, c₁, c₂, Nat.card_fin]; rfl,
    by rw [Nat.card_fun, Nat.card_prod, c₁, c₂, Nat.card_fin]; rfl, un,
    ⟨by simp [h₁], by simp [h₂], ?_⟩, ⟨c₁, c₂⟩,
    (Equiv.sumArrowEquivProdArrow X₁ X₂ (Fin 2)).bijective,
    (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => X₁) (fun _ => X₂)).bijective,
    ⟨by rw [Nat.card_fun, c₁, Nat.card_fin]; rfl, by rw [Nat.card_fun, c₂, Nat.card_fin]; rfl⟩,
    ⟨by rw [Nat.card_fun, c₁, Nat.card_fin]; rfl, by rw [Nat.card_fun, c₂, Nat.card_fin]; rfl⟩⟩
  · rw [un, Set.ncard_insert_of_notMem (by simp [hab, hac, had])]
    rw [Set.ncard_eq_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl⟩]
  · rintro (z | z) <;> simp [Subtype.ext_iff]

/-- Drill `dev.set.maps.by-parts.known-in-pieces/with-nothing`. Let `X` have `5` elements and let `E` be
empty. There is one map `E → X`, no map `X → E`, one map `E → E`, and `X × E × X` has no element. From an
empty set there is exactly one map to every set, and to an empty set there is no map from a set that has
an element. -/
theorem with_nothing (X E : Type*) (hX : Nat.card X = 5) [IsEmpty E] :
    Nat.card (E → X) = 1 ∧
    (Nat.card (X → E) = 0 ∧ IsEmpty (X → E)) ∧
    Nat.card (E → E) = 1 ∧
    (Nat.card (X × E × X) = 0 ∧ IsEmpty (X × E × X)) ∧
    (∀ Y : Type*, ∃ f : E → Y, ∀ g : E → Y, g = f) ∧
    (∀ Y : Type*, Nonempty Y → IsEmpty (Y → E)) := by
  have : Nonempty X := (Nat.card_ne_zero.mp (by omega : Nat.card X ≠ 0)).1
  have : IsEmpty (X → E) := ⟨fun f => isEmptyElim (f (Classical.arbitrary X))⟩
  exact ⟨Nat.card_unique, ⟨Nat.card_of_isEmpty, this⟩, Nat.card_unique,
    ⟨Nat.card_of_isEmpty, inferInstance⟩, fun Y => ⟨isEmptyElim, fun g => Subsingleton.elim _ _⟩,
    fun Y ⟨y⟩ => ⟨fun f => isEmptyElim (f y)⟩⟩

/-! ### Columns and choices -/

/-- The set `{1, 2, …, 10}`. -/
abbrev Ten := {n : ℕ // n ∈ Finset.Icc 1 10}

/-- The remainder on division by `3`, as a map from `{1, …, 10}` to `{0, 1, 2}`. -/
def remainder (n : Ten) : Fin 3 := ⟨n.1 % 3, Nat.mod_lt _ (by decide)⟩

/-- Drill `dev.set.maps.by-parts.known-in-pieces/sections-of-remainder`. Four numbers lie over `1`; there
are `36` sections, and `12` of them send `0` to `3`. Over `0` lie `3, 6, 9`, over `1` lie `1, 4, 7, 10`,
and over `2` lie `2, 5, 8`. -/
theorem sections_of_remainder :
    Nat.card {n : Ten // remainder n = 1} = 4 ∧
    Nat.card {s : Fin 3 → Ten // ∀ i, remainder (s i) = i} = 36 ∧
    Nat.card {s : Fin 3 → Ten // (∀ i, remainder (s i) = i) ∧ s 0 = ⟨3, by decide⟩} = 12 ∧
    (∀ n, remainder n = 0 ↔ n.1 ∈ ({3, 6, 9} : Finset ℕ)) ∧
    (∀ n, remainder n = 1 ↔ n.1 ∈ ({1, 4, 7, 10} : Finset ℕ)) ∧
    (∀ n, remainder n = 2 ↔ n.1 ∈ ({2, 5, 8} : Finset ℕ)) ∧
    (3 * 4 * 3 = 36 ∧ 4 * 3 = 12) := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i (n : Ten) => remainder n = i)),
      Nat.card_eq_fintype_card, Fintype.card_pi]
    decide +kernel
  · have e : ∀ s : Fin 3 → Ten, ((∀ i, remainder (s i) = i) ∧ s 0 = ⟨3, by decide⟩) ↔
        ∀ i, remainder (s i) = i ∧ (i = 0 → s i = ⟨3, by decide⟩) := fun s =>
      ⟨fun h i => ⟨h.1 i, fun k => k ▸ h.2⟩, fun h => ⟨fun i => (h i).1, (h 0).2 rfl⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_congr (Equiv.subtypePiEquivPi
      (p := fun i (n : Ten) => remainder n = i ∧ (i = 0 → n = ⟨3, by decide⟩))),
      Nat.card_eq_fintype_card, Fintype.card_pi]
    decide +kernel

/-- If `s` is a section of `p` and another element `e` lies over `i`, then changing the value of `s` at `i`
to `e` gives a second section. -/
theorem second_section {E I : Type*} [DecidableEq I] (p : E → I) (s : I → E) (hs : ∀ i, p (s i) = i)
    (i : I) (e : E) (he : p e = i) (ne : e ≠ s i) :
    (∀ j, p (update s i e j) = j) ∧ update s i e ≠ s := by
  refine ⟨fun j => ?_, fun h => ne (by simpa using congrFun h i)⟩
  by_cases k : j = i
  · subst k; simpa using he
  · simpa [k] using hs j

/-- Drill `dev.set.maps.by-parts.known-in-pieces/one-in-each`. For every map `p`, "over every `i` lies
exactly one `e`" says the same as "`p` is a bijection", and the same as "`p` has exactly one section". It
does not say the same as "`p` has a section": take two elements over one. It does not say the same as "`p`
is injective": take the map from the empty set to a set with one element. If `s` is a section and another
element `e` lies over `i`, then changing the value of `s` at `i` to `e` gives a second section. -/
theorem one_in_each :
    (∀ (E I : Type*) (p : E → I),
      (Bijective p ↔ ∀ i, ∃! e, p e = i) ∧
      ((∃! s : I → E, ∀ i, p (s i) = i) ↔ ∀ i, ∃! e, p e = i)) ∧
    (¬ ∀ (E I : Type) (p : E → I), (∃ s : I → E, ∀ i, p (s i) = i) ↔ ∀ i, ∃! e, p e = i) ∧
    (¬ ∀ (E I : Type) (p : E → I), Injective p ↔ ∀ i, ∃! e, p e = i) ∧
    (∀ p : Fin 2 → Fin 1, (∃ s : Fin 1 → Fin 2, ∀ i, p (s i) = i) ∧ ¬ ∀ i, ∃! e, p e = i) ∧
    (∀ p : Empty → Fin 1, Injective p ∧ ¬ ∀ i, ∃! e, p e = i) ∧
    (∀ (E I : Type*) [DecidableEq I] (p : E → I) (s : I → E), (∀ i, p (s i) = i) →
      ∀ i e, p e = i → e ≠ s i → (∀ j, p (update s i e j) = j) ∧ update s i e ≠ s) := by
  classical
  have two : ∀ p : Fin 2 → Fin 1, (∃ s : Fin 1 → Fin 2, ∀ i, p (s i) = i) ∧
      ¬ ∀ i, ∃! e, p e = i := fun p =>
    ⟨⟨fun _ => 0, fun _ => Subsingleton.elim _ _⟩, fun H =>
      absurd ((H 0).unique (Subsingleton.elim (p 0) 0) (Subsingleton.elim (p 1) 0)) (by decide)⟩
  have zero : ∀ p : Empty → Fin 1, Injective p ∧ ¬ ∀ i, ∃! e, p e = i := fun p =>
    ⟨fun x => x.elim, fun H => (H 0).exists.choose.elim⟩
  refine ⟨fun E I p => ⟨bijective_iff_existsUnique p, ?_, fun h => ?_⟩, fun H => ?_, fun H => ?_,
    two, zero, fun E I _ => second_section⟩
  · rintro ⟨s, hs, us⟩ i
    refine ⟨s i, hs i, fun e he => ?_⟩
    by_contra ne
    obtain ⟨h, k⟩ := second_section p s hs i e he ne
    exact k (us _ h)
  · choose s hs us using h
    exact ⟨s, hs, fun t ht => funext fun i => us i _ (ht i)⟩
  · exact (two fun _ => 0).2 ((H _ _ _).mp (two fun _ => 0).1)
  · exact (zero fun _ => 0).2 ((H _ _ _).mp (zero fun _ => 0).1)

/-! ### Row by row -/

/-- The map `g` that sends an integer `a` to the map `b ↦ a * b`. -/
def times (a : ℤ) : ℤ → ℤ := fun b => a * b

/-- Drill `dev.set.maps.by-parts.known-in-pieces/times-table`. The map `g 2` is doubling, and `g` is
injective, since `g a` has the value `a` at `1`. Not every `g a` is injective: `g 0` has the value `0`
everywhere. Not every map from the integers to the integers is some `g a`: every `g a` sends `0` to `0`,
and `b ↦ b + 1` does not. -/
theorem times_table :
    (∀ b, times 2 b = b + b) ∧
    (¬ ∀ a, Injective (times a)) ∧
    Injective times ∧
    (¬ ∀ h : ℤ → ℤ, ∃ a, times a = h) ∧
    (∀ a, times a 1 = a) ∧
    ((∀ b, times 0 b = 0) ∧ ¬ Injective (times 0)) ∧
    (∀ a, times a 0 = 0) ∧
    (¬ ∃ a, times a = fun b => b + 1) := by
  have one : ∀ a, times a 1 = a := mul_one
  have zero : ∀ b, times 0 b = 0 := zero_mul
  have at0 : ∀ a, times a 0 = 0 := mul_zero
  have ni : ¬ Injective (times 0) := fun h =>
    absurd (h ((zero 0).trans (zero 1).symm)) (by decide)
  have ns : ¬ ∃ a, times a = fun b => b + 1 := fun ⟨a, h⟩ =>
    absurd ((at0 a).symm.trans (congrFun h 0)) (by decide)
  exact ⟨two_mul, fun h => ni (h 0), fun a b h => (one a).symm.trans ((congrFun h 1).trans (one b)),
    fun h => ns (h _), one, ⟨zero, ni⟩, at0, ns⟩

/-- Drill `dev.set.maps.by-parts.known-in-pieces/count-tables`. For all sets `A`, `B`, `C` with `2`, `3`,
`2` elements there are `64` maps `A × B → C`, `8` maps `B → C`, `64` maps from `A` to the set of maps
`B → C`, and `256` maps from that set to `A`. The first and the third correspond, by
`g a b = f (a, b)`. There are `6` pairs. -/
theorem count_tables (A B C : Type*) (hA : Nat.card A = 2) (hB : Nat.card B = 3)
    (hC : Nat.card C = 2) :
    Nat.card (A × B → C) = 64 ∧
    Nat.card (B → C) = 8 ∧
    Nat.card (A → (B → C)) = 64 ∧
    Nat.card ((B → C) → A) = 256 ∧
    Nat.card (A × B) = 6 ∧
    Bijective (fun (f : A × B → C) (a : A) (b : B) => f (a, b)) ∧
    (2 ^ 6 = 64 ∧ 2 ^ 3 = 8 ∧ 8 ^ 2 = 64 ∧ 2 ^ 8 = 256) := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have BC : Nat.card (B → C) = 8 := by rw [Nat.card_fun, hB, hC]; rfl
  have AB : Nat.card (A × B) = 6 := by rw [Nat.card_prod, hA, hB]
  exact ⟨by rw [Nat.card_fun, AB, hC]; rfl, BC, by rw [Nat.card_fun, BC, hA]; rfl,
    by rw [Nat.card_fun, BC, hA]; rfl, AB, (Equiv.curry A B C).bijective, by decide⟩

end Arche.Drills.Items.KnownInPieces
