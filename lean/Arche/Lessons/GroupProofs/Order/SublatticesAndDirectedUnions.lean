import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# Sublattices, uniqueness of suprema, well-founded induction and directed unions of subgroups

Four short arguments with posets: the order of a lattice is encoded by its meet; two least upper
bounds lie below each other; a minimal counterexample contradicts the induction hypothesis; and two
elements of a directed union of subgroups lie in one member.
-/

namespace Arche.Lessons.GroupProofs.Order.SublatticesAndDirectedUnions

/-! ### Sublattices and lattice homomorphisms -/

section Lattices

variable {L M : Type*} [Lattice L] [Lattice M]

/-- A subset closed under the meet and the join of `L`. -/
def SublatticeSet (K : Set L) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ⊓ y ∈ K ∧ x ⊔ y ∈ K

/-- A map that preserves meets and joins. -/
def LatticeHomomorphism (f : L → M) : Prop :=
  (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ ∀ x y, f (x ⊔ y) = f x ⊔ f y

/-- A bijective lattice homomorphism. -/
def LatticeIsomorphism (f : L → M) : Prop := Function.Bijective f ∧ LatticeHomomorphism f

/-- A bijection that preserves and reflects the order. -/
def OrderIsomorphism (f : L → M) : Prop :=
  Function.Bijective f ∧ ∀ x y, x ≤ y ↔ f x ≤ f y

/-- An infimum in `L` that lies in `K` is the infimum in `K`. -/
theorem isGLB_in_subset (K : Set L) (x y m : K) (h : IsGLB {(x : L), (y : L)} (m : L)) :
    IsGLB {x, y} m := by
  constructor
  · rintro z (rfl | rfl)
    · exact h.1 (Or.inl rfl)
    · exact h.1 (Or.inr rfl)
  · intro l hl
    refine h.2 (show (l : L) ∈ lowerBounds {(x : L), (y : L)} from ?_)
    rintro z (rfl | rfl)
    · exact hl (Or.inl rfl)
    · exact hl (Or.inr rfl)

/-- The dual: a supremum in `L` that lies in `K` is the supremum in `K`. -/
theorem isLUB_in_subset (K : Set L) (x y m : K) (h : IsLUB {(x : L), (y : L)} (m : L)) :
    IsLUB {x, y} m := by
  constructor
  · rintro z (rfl | rfl)
    · exact h.1 (Or.inl rfl)
    · exact h.1 (Or.inr rfl)
  · intro l hl
    refine h.2 (show (l : L) ∈ upperBounds {(x : L), (y : L)} from ?_)
    rintro z (rfl | rfl)
    · exact hl (Or.inl rfl)
    · exact hl (Or.inr rfl)

/-- A map that preserves meets preserves the equation `x ⊓ y = x`, hence the order. -/
theorem monotone_of_inf {f : L → M} (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) : Monotone f := by
  intro x y hxy
  have h : f x = f x ⊓ f y := by
    rw [← hf, inf_eq_left.mpr hxy]
  exact inf_eq_left.mp h.symm

/-- A map that preserves joins preserves the equation `x ⊔ y = y`, hence the order. -/
theorem monotone_of_sup {f : L → M} (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : Monotone f := by
  intro x y hxy
  have h : f x ⊔ f y = f y := by
    rw [← hf, sup_eq_right.mpr hxy]
  exact sup_eq_right.mp h

/-- The inverse of a lattice isomorphism preserves meets and joins: apply `g` to
`f (g u ⊓ g v) = u ⊓ v`. -/
theorem inverse_homomorphism {f : L → M} (hf : LatticeHomomorphism f) {g : M → L}
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ u, f (g u) = u) : LatticeHomomorphism g := by
  constructor
  · intro u v
    have h : f (g u ⊓ g v) = u ⊓ v := by rw [hf.1, hfg, hfg]
    rw [← h, hgf]
  · intro u v
    have h : f (g u ⊔ g v) = u ⊔ v := by rw [hf.2, hfg, hfg]
    rw [← h, hgf]

/-- An order isomorphism carries the infimum of a pair to the infimum of the images. -/
theorem map_isGLB {f : L → M} (hf : OrderIsomorphism f) {x y m : L} (h : IsGLB {x, y} m) :
    IsGLB {f x, f y} (f m) := by
  constructor
  · rintro z (rfl | rfl)
    · exact (hf.2 _ _).mp (h.1 (Or.inl rfl))
    · exact (hf.2 _ _).mp (h.1 (Or.inr rfl))
  · intro l hl
    obtain ⟨k, rfl⟩ := hf.1.2 l
    refine (hf.2 _ _).mp (h.2 ?_)
    rintro z (rfl | rfl)
    · exact (hf.2 _ _).mpr (hl (Or.inl rfl))
    · exact (hf.2 _ _).mpr (hl (Or.inr rfl))

/-- An order isomorphism carries the supremum of a pair to the supremum of the images. -/
theorem map_isLUB {f : L → M} (hf : OrderIsomorphism f) {x y m : L} (h : IsLUB {x, y} m) :
    IsLUB {f x, f y} (f m) := by
  constructor
  · rintro z (rfl | rfl)
    · exact (hf.2 _ _).mp (h.1 (Or.inl rfl))
    · exact (hf.2 _ _).mp (h.1 (Or.inr rfl))
  · intro l hl
    obtain ⟨k, rfl⟩ := hf.1.2 l
    refine (hf.2 _ _).mp (h.2 ?_)
    rintro z (rfl | rfl)
    · exact (hf.2 _ _).mpr (hl (Or.inl rfl))
    · exact (hf.2 _ _).mpr (hl (Or.inr rfl))

variable (L M) in
/-- Atom `grp.order.sublattice-and-homomorphism.proof-order-is-encoded-by-meet`. The four
statements. For 1, an infimum that lies in the subset is the infimum there. For 2, `x ≤ y` is the
equation `x ⊓ y = x`. For 3, apply the inverse to `f (g u ⊓ g v) = u ⊓ v`. For 4, use 2 for the map
and its inverse, and conversely that order isomorphisms preserve infima and suprema. -/
theorem sublattices_and_homomorphisms :
    (∀ K : Set L, ∀ hK : SublatticeSet K, ∀ x y : K,
      IsGLB {x, y} (⟨(x : L) ⊓ y, (hK x x.2 y y.2).1⟩ : K) ∧
      IsLUB {x, y} (⟨(x : L) ⊔ y, (hK x x.2 y y.2).2⟩ : K)) ∧
    (∀ f : L → M, ((∀ x y, f (x ⊓ y) = f x ⊓ f y) → Monotone f) ∧
      ((∀ x y, f (x ⊔ y) = f x ⊔ f y) → Monotone f)) ∧
    (∀ f : L → M, LatticeIsomorphism f → ∀ g : M → L, (∀ x, g (f x) = x) → (∀ u, f (g u) = u) →
      LatticeHomomorphism g) ∧
    (∀ f : L → M, Function.Bijective f → (LatticeIsomorphism f ↔ OrderIsomorphism f)) := by
  refine ⟨fun K hK x y => ⟨isGLB_in_subset K _ _ _ isGLB_pair, isLUB_in_subset K _ _ _ isLUB_pair⟩,
    fun f => ⟨monotone_of_inf, monotone_of_sup⟩,
    fun f hf g hgf hfg => inverse_homomorphism hf.2 hgf hfg, fun f hb => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · obtain ⟨g, hgf, hfg⟩ := Function.bijective_iff_has_inverse.mp hb
    have hf' : Monotone f := monotone_of_inf hf.2.1
    have hg' : Monotone g := monotone_of_inf (inverse_homomorphism hf.2 hgf hfg).1
    refine ⟨hb, fun x y => ⟨fun h => hf' h, fun h => ?_⟩⟩
    have := hg' h
    rwa [hgf, hgf] at this
  · exact ⟨hb, fun x y => (map_isGLB hf isGLB_pair).unique isGLB_pair,
      fun x y => (map_isLUB hf isLUB_pair).unique isLUB_pair⟩

end Lattices

/-! ### A supremum is unique -/

/-- Two suprema of one subset agree: each is an upper bound, so the other lies below it. -/
theorem sup_unique {P : Type*} [PartialOrder P] (S : Set P) (u u' : P) (hu : IsLUB S u)
    (hu' : IsLUB S u') : u = u' :=
  le_antisymm (hu.2 hu'.1) (hu'.2 hu.1)

/-- Atom `grp.order.supremum.proof-two-least-upper-bounds-agree`. Suprema are unique by
antisymmetry, and infima are suprema in the dual poset. -/
theorem supremum_unique {P : Type*} [PartialOrder P] (S : Set P) :
    (∀ u u' : P, IsLUB S u → IsLUB S u' → u = u') ∧
      ∀ l l' : P, IsGLB S l → IsGLB S l' → l = l' :=
  ⟨sup_unique S, fun l l' hl hl' => sup_unique (P := Pᵒᵈ) S l l' hl hl'⟩

/-! ### Well-founded induction -/

/-- The minimal condition: every nonempty subset has a minimal element. -/
def MinimalCondition (P : Type*) [PartialOrder P] : Prop :=
  ∀ S : Set P, S.Nonempty → ∃ m ∈ S, ∀ y ∈ S, ¬ y < m

/-- Induction holds in `P`: a property that passes from all `y < x` to `x` holds everywhere. -/
def InductionHolds (P : Type*) [PartialOrder P] : Prop :=
  ∀ Φ : P → Prop, (∀ x, (∀ y, y < x → Φ y) → Φ x) → ∀ x, Φ x

/-- Atom `grp.order.well-founded-induction.proof-minimal-counterexample`. A minimal element of the
set of counterexamples has the property everywhere below it, so it has the property. Conversely a
set without minimal element is empty, by induction for the property `x ∉ S`. The last conjunct says
that the integers `0, 1, 2, …` are an instance. -/
theorem well_founded_induction :
    (∀ (P : Type*) [PartialOrder P], MinimalCondition P → InductionHolds P) ∧
    (∀ (P : Type*) [PartialOrder P], InductionHolds P → MinimalCondition P) ∧
    MinimalCondition ℕ := by
  refine ⟨?_, ?_, ?_⟩
  · intro P _ hmin Φ hΦ x
    by_contra hx
    obtain ⟨m, hm, hmm⟩ := hmin {x | ¬ Φ x} ⟨x, hx⟩
    refine hm (hΦ m fun y hy => ?_)
    by_contra hy'
    exact hmm y hy' hy
  · intro P _ hind S hS
    by_contra hno
    have hall : ∀ x, x ∉ S := hind (fun x => x ∉ S) fun x hx hxS =>
      hno ⟨x, hxS, fun y hy hyx => hx y hyx hy⟩
    obtain ⟨x, hx⟩ := hS
    exact hall x hx
  · intro S hS
    exact ⟨sInf S, Nat.sInf_mem hS, fun y hy h => absurd (Nat.sInf_le hy) (by omega)⟩

/-! ### Directed unions of subgroups -/

section Unions

variable {G : Type*} [Group G]

/-- Any two members of `C` lie in a common member. -/
def DirectedFamily (C : Set (Subgroup G)) : Prop := ∀ A ∈ C, ∀ B ∈ C, ∃ D ∈ C, A ≤ D ∧ B ≤ D

/-- The union of the members of `C`. -/
def unionOf (C : Set (Subgroup G)) : Set G := {x | ∃ A ∈ C, x ∈ A}

/-- Two elements of the union lie in one member. -/
theorem two_in_one {C : Set (Subgroup G)} (hd : DirectedFamily C) {x y : G} (hx : x ∈ unionOf C)
    (hy : y ∈ unionOf C) : ∃ D ∈ C, x ∈ D ∧ y ∈ D := by
  obtain ⟨A, hA, hxA⟩ := hx
  obtain ⟨B, hB, hyB⟩ := hy
  obtain ⟨D, hD, hAD, hBD⟩ := hd A hA B hB
  exact ⟨D, hD, hAD hxA, hBD hyB⟩

/-- Atom `grp.order.union-of-chain-of-subgroups.proof-two-elements-in-one-member`. A chain is
directed. For a nonempty directed family, `x y⁻¹` is formed in one member that contains `x` and `y`,
which is the subgroup test; normality, commuting and the orders of elements are also seen inside one
member. The last conjunct is the example in the Klein four-group. -/
theorem union_of_directed_family :
    (∀ C : Set (Subgroup G), (∀ A ∈ C, ∀ B ∈ C, A ≤ B ∨ B ≤ A) → DirectedFamily C) ∧
    (∀ C : Set (Subgroup G), C.Nonempty → DirectedFamily C →
      ∃ U : Subgroup G, (U : Set G) = unionOf C ∧
        ((∀ A ∈ C, A.Normal) → U.Normal) ∧
        ((∀ A ∈ C, ∀ x y : A, x * y = y * x) → ∀ x y : U, x * y = y * x) ∧
        ∀ p : ℕ, p.Prime → (∀ A ∈ C, ∀ x : A, ∃ k : ℕ, orderOf x = p ^ k) →
          ∀ x : U, ∃ k : ℕ, orderOf x = p ^ k) ∧
    (∀ (V : Type*) [Group V] [IsKleinFour V] (a b : V), a ≠ 1 → b ≠ 1 → a ≠ b →
      a * b ∉ (Subgroup.zpowers a : Set V) ∪ Subgroup.zpowers b ∧
      ∀ S : Subgroup V, (S : Set V) ≠ (Subgroup.zpowers a : Set V) ∪ Subgroup.zpowers b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C h A hA B hB
    rcases h A hA B hB with hAB | hBA
    · exact ⟨B, hB, hAB, le_rfl⟩
    · exact ⟨A, hA, le_rfl, hBA⟩
  · intro C hne hd
    obtain ⟨A₀, hA₀⟩ := hne
    obtain ⟨U, hU⟩ : ∃ U : Subgroup G, (U : Set G) = unionOf C := by
      refine ⟨Subgroup.ofDiv (unionOf C) ⟨1, A₀, hA₀, A₀.one_mem⟩ fun x hx y hy => ?_, rfl⟩
      obtain ⟨D, hD, hxD, hyD⟩ := two_in_one hd hx hy
      exact ⟨D, hD, D.mul_mem hxD (D.inv_mem hyD)⟩
    have hmem : ∀ x, x ∈ U ↔ x ∈ unionOf C := fun x => by rw [← hU, SetLike.mem_coe]
    refine ⟨U, hU, ?_, ?_, ?_⟩
    · intro hN
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨A, hA, hxA⟩ := (hmem x).mp hx
      exact (hmem _).mpr ⟨A, hA, (hN A hA).conj_mem x hxA g⟩
    · rintro hab ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨D, hD, hxD, hyD⟩ := two_in_one hd ((hmem x).mp hx) ((hmem y).mp hy)
      have h : x * y = y * x := congrArg Subtype.val (hab D hD ⟨x, hxD⟩ ⟨y, hyD⟩)
      exact Subtype.ext h
    · rintro p - hp ⟨x, hx⟩
      obtain ⟨A, hA, hxA⟩ := (hmem x).mp hx
      obtain ⟨k, hk⟩ := hp A hA ⟨x, hxA⟩
      refine ⟨k, ?_⟩
      rw [Subgroup.orderOf_mk] at hk ⊢
      exact hk
  · intro V _ _ a b ha hb hab
    have sq : ∀ x : V, x * x = 1 := fun x => IsKleinFour.mul_self x
    -- the powers of `x` are `1` and `x`
    have pow : ∀ x y : V, y ∈ Subgroup.zpowers x → y = 1 ∨ y = x := by
      rintro x _ ⟨k, rfl⟩
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · left
        simp [zpow_mul, zpow_ofNat, pow_two, sq]
      · right
        simp [zpow_add, zpow_mul, zpow_ofNat, pow_two, sq]
    have hmiss : a * b ∉ (Subgroup.zpowers a : Set V) ∪ Subgroup.zpowers b := by
      have h1 : a * b ≠ 1 := fun h => hab (mul_right_cancel (h.trans (sq b).symm))
      rintro (h | h)
      · rcases pow a _ h with h | h
        · exact h1 h
        · exact hb (mul_eq_left.mp h)
      · rcases pow b _ h with h | h
        · exact h1 h
        · exact ha (mul_eq_right.mp h)
    refine ⟨hmiss, fun S hS => hmiss ?_⟩
    rw [← hS]
    refine S.mul_mem ?_ ?_
    · rw [← SetLike.mem_coe, hS]; exact Or.inl (Subgroup.mem_zpowers a)
    · rw [← SetLike.mem_coe, hS]; exact Or.inr (Subgroup.mem_zpowers b)

end Unions

end Arche.Lessons.GroupProofs.Order.SublatticesAndDirectedUnions
