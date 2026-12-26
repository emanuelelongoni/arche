import Arche.Lessons.TruthInStructures.Stone
import Mathlib.Topology.Sets.Closeds
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Tactic

/-!
# From the space to the algebra and back

`Point B` is the space of the ultrafilters of `B` and `basic a` the set `S_a`, both from the
certificate of `logic.models.stone`.
-/

namespace Arche.Lessons.Next.N9Points.Stone

open Arche.Lessons.TruthInStructures.Stone TopologicalSpace

universe u v

section General

variable {B : Type u} [BooleanAlgebra B]

/-- Two ultrafilters, one of which contains the other, are equal. -/
lemma ultra_eq {s t : Set B} (hs : Ultra s) (ht : Ultra t) (i : s ⊆ t) : s = t := by
  refine i.antisymm fun a ha => ?_
  exact (hs.either a).resolve_right fun n => exclusive ht.toProper ha (i n)

/-- Finitely many members of a filter have their infimum in it. -/
lemma inf_mem {s : Set B} (hs : Proper s) {ι : Type*} (t : Finset ι) (f : ι → B)
    (h : ∀ i ∈ t, f i ∈ s) : t.inf f ∈ s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact hs.one
  | insert i t _ ih =>
    rw [Finset.inf_insert]
    exact hs.meet (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end General

/-! ### Step 1: the points of a space -/

section Space

variable {X : Type u} [TopologicalSpace X]

/-- `h(x) = {C ∈ B : x ∈ C}`, an ultrafilter in the algebra of the open and closed sets. -/
def at' (x : X) : Point (Clopens X) :=
  ⟨{C | x ∈ C}, ⟨⟨trivial, id, fun ha hb => ⟨ha, hb⟩, fun ha l => l ha⟩,
    fun C => Classical.em (x ∈ C)⟩⟩

lemma at_injective (sep : ∀ x y : X, x ≠ y → ∃ C, IsClopen C ∧ ¬ (x ∈ C ↔ y ∈ C)) :
    Function.Injective (at' (X := X)) := by
  intro x y e
  by_contra ne
  obtain ⟨C, hC, n⟩ := sep x y ne
  exact n (Set.ext_iff.mp (congrArg Subtype.val e) (⟨C, hC⟩ : Clopens X))

lemma at_surjective [CompactSpace X] : Function.Surjective (at' (X := X)) := by
  intro G
  have ne (t : Finset G.val) : (⋂ C ∈ t, (C.val : Set X)).Nonempty := by
    have m : t.inf (fun C => C.val) ∈ G.val := inf_mem G.property.toProper t _ fun C _ => C.property
    by_contra h
    apply G.property.zero
    convert m
    refine le_antisymm bot_le fun x hx => h ⟨x, Set.mem_iInter₂.mpr fun C hC => ?_⟩
    exact (Finset.inf_le hC : t.inf (fun C => C.val) ≤ C.val) hx
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty (fun C : G.val => C.val.isClopen.isClosed) ne
  refine ⟨x, Subtype.ext (ultra_eq G.property (at' x).property fun C hC => ?_).symm⟩
  exact Set.mem_iInter.mp hx ⟨C, hC⟩

lemma at_continuous : Continuous (at' (X := X)) := by
  refine ⟨fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_⟩
  obtain ⟨C, hC, i⟩ := hU _ hx
  exact ⟨C, fun y hy => i (show C ∈ (at' y).val from hy), C.isClopen.isOpen, hC⟩

end Space

/-! ### Steps 2 and 3: homomorphisms and continuous maps -/

section Maps

variable {B : Type u} {B' : Type v} [BooleanAlgebra B] [BooleanAlgebra B']

/-- `φ*(F) = φ⁻¹(F)`. -/
def pull (φ : BoundedLatticeHom B B') (G : Point B') : Point B :=
  ⟨φ ⁻¹' G.val,
    ⟨⟨by rw [Set.mem_preimage, map_top]; exact G.property.one,
      by rw [Set.mem_preimage, map_bot]; exact G.property.zero,
      fun ha hb => by rw [Set.mem_preimage, map_inf]; exact G.property.meet ha hb,
      fun ha l => G.property.up ha (OrderHomClass.mono φ l)⟩,
    fun a => by
      rw [Set.mem_preimage, Set.mem_preimage, map_compl']
      exact G.property.either _⟩⟩

/-- The inverse image of `S_a` is `S_{φ(a)}`. -/
lemma pull_basic (φ : BoundedLatticeHom B B') (a : B) : pull φ ⁻¹' basic a = basic (φ a) := rfl

lemma pull_continuous (φ : BoundedLatticeHom B B') : Continuous (pull φ) := by
  refine ⟨fun U hU => isOpen_iff_forall_mem_open.mpr fun G hG => ?_⟩
  obtain ⟨a, ha, i⟩ := hU _ hG
  exact ⟨basic (φ a), fun H hH => i (show pull φ H ∈ basic a from hH), opened _, ha⟩

/-- `φ ↦ φ*`. -/
def star (φ : BoundedLatticeHom B B') : C(Point B', Point B) := ⟨pull φ, pull_continuous φ⟩

lemma star_injective : Function.Injective (star (B := B) (B' := B')) := by
  intro φ ψ h
  refine DFunLike.ext _ _ fun a => inj ?_
  rw [← pull_basic, ← pull_basic, show pull φ = pull ψ from congrArg DFunLike.coe h]

lemma star_surjective : Function.Surjective (star (B := B) (B' := B')) := by
  intro g
  have clop (a : B) : IsClopen (g ⁻¹' basic a) :=
    ((clopens _).mpr ⟨a, rfl⟩).preimage g.continuous
  choose φ hφ using fun a => (clopens _).mp (clop a)
  let ψ : BoundedLatticeHom B B' :=
    { toFun := φ
      map_sup' := fun a b => inj (by rw [joinB, hφ, hφ, hφ, joinB, Set.preimage_union])
      map_inf' := fun a b => inj (by rw [meet, hφ, hφ, hφ, meet, Set.preimage_inter])
      map_top' := inj (by
        rw [hφ]
        exact Set.ext fun G => ⟨fun _ => G.property.one, fun _ => (g G).property.one⟩)
      map_bot' := inj (by
        rw [hφ]
        exact Set.ext fun G => ⟨fun m => ((g G).property.zero m).elim,
          fun m => (G.property.zero m).elim⟩) }
  refine ⟨ψ, ContinuousMap.ext fun G => Subtype.ext (Set.ext fun a => ?_)⟩
  exact Set.ext_iff.mp (hφ a) G

end Maps

/-- `alg.points.stone-round.proof`.
(a) For a compact space in which two different points are told apart by an open and closed set, the
map `x ↦ {C : x ∈ C}` is a homeomorphism to the space of the ultrafilters.
(b) `φ ↦ φ*`, with `φ*(F) = φ⁻¹(F)`, is a bijection from the homomorphisms `B → B'` to the
continuous maps `S(B') → S(B)`. -/
theorem stone_round :
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [Nonempty X],
      (∀ x y : X, x ≠ y → ∃ C, IsClopen C ∧ ¬ (x ∈ C ↔ y ∈ C)) →
      ∃ h : X ≃ₜ Point (Clopens X), ∀ x, (h x).val = {C | x ∈ C}) ∧
    (∀ (B : Type u) (B' : Type v) [BooleanAlgebra B] [BooleanAlgebra B'] [Nontrivial B]
      [Nontrivial B'], ∃ s : BoundedLatticeHom B B' → C(Point B', Point B),
      (∀ φ G, (s φ G).val = φ ⁻¹' G.val) ∧ Function.Bijective s) := by
  refine ⟨fun X _ _ _ sep => ?_, fun B B' _ _ _ _ =>
    ⟨star, fun _ _ => rfl, star_injective, star_surjective⟩⟩
  have : T2Space (Point (Clopens X)) := haus
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective at' ⟨at_injective sep, at_surjective⟩) at_continuous, fun _ => rfl⟩

/-! ### `x.alg.points.boolean` -/

/-- The sets of natural numbers that are finite or have a finite complement. -/
def FC : BooleanSubalgebra (Set ℕ) where
  carrier := {U | U.Finite ∨ Uᶜ.Finite}
  supClosed' := by
    rintro U hU V hV
    change (U ∪ V).Finite ∨ (U ∪ V)ᶜ.Finite
    rw [Set.compl_union]
    rcases hU with hU | hU
    · rcases hV with hV | hV
      · exact Or.inl (hU.union hV)
      · exact Or.inr (hV.subset Set.inter_subset_right)
    · exact Or.inr (hU.subset Set.inter_subset_left)
  infClosed' := by
    rintro U hU V hV
    change (U ∩ V).Finite ∨ (U ∩ V)ᶜ.Finite
    rw [Set.compl_inter]
    rcases hU with hU | hU
    · exact Or.inl (hU.subset Set.inter_subset_left)
    · rcases hV with hV | hV
      · exact Or.inl (hV.subset Set.inter_subset_right)
      · exact Or.inr (hU.union hV)
  compl_mem' := by
    rintro U (hU | hU)
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl hU
  bot_mem' := Or.inl Set.finite_empty

/-- `F_n`: the members that contain `n`. -/
def near (n : ℕ) : Set FC := {U | n ∈ U.val}

/-- `F_∞`: the members with a finite complement. -/
def far : Set FC := {U | U.valᶜ.Finite}

lemma near_ultra (n : ℕ) : Ultra (near n) :=
  ⟨⟨trivial, id, fun ha hb => ⟨ha, hb⟩, fun ha l => l ha⟩, fun U => Classical.em (n ∈ U.val)⟩

lemma far_ultra : Ultra far := by
  refine ⟨⟨?_, ?_, fun {U V} hU hV => ?_, fun {U V} hU l => ?_⟩, fun U => ?_⟩
  · change (Set.univ : Set ℕ)ᶜ.Finite
    simp
  · change ¬ (∅ : Set ℕ)ᶜ.Finite
    simpa using Set.infinite_univ (α := ℕ)
  · change (U.val ∩ V.val)ᶜ.Finite
    rw [Set.compl_inter]
    exact Set.Finite.union hU hV
  · exact Set.Finite.subset hU (Set.compl_subset_compl.mpr l)
  · rcases U.property with h | h
    · exact Or.inr (show U.valᶜᶜ.Finite by rwa [compl_compl])
    · exact Or.inl h

/-- The member `{m}`. -/
def single (m : ℕ) : FC := ⟨{m}, Or.inl (Set.finite_singleton m)⟩

/-- Step 1: there are no other ultrafilters. -/
lemma all_ultra {s : Set FC} (hs : Ultra s) : (∃ n, s = near n) ∨ s = far := by
  by_cases h : ∃ U ∈ s, U.val.Finite
  · left
    -- a finite member with the smallest number of elements
    obtain ⟨U, ⟨hU, fU⟩, least⟩ := (measure fun U : FC => U.val.ncard).wf.has_min
      {U | U ∈ s ∧ U.val.Finite} h
    have ne : U.val.Nonempty := by
      by_contra e
      have : U = ⊥ := Subtype.ext (Set.not_nonempty_iff_eq_empty.mp e)
      exact hs.zero (this ▸ hU)
    obtain ⟨n, hn⟩ := ne
    have one : ∀ m ∈ U.val, m = n := by
      by_contra! two
      obtain ⟨m, hm, mn⟩ := two
      rcases hs.either (single m) with k | k
      · refine least (single m) ⟨k, Set.finite_singleton m⟩ ?_
        change ({m} : Set ℕ).ncard < U.val.ncard
        rw [Set.ncard_singleton]
        exact (Set.one_lt_ncard fU).mpr ⟨m, hm, n, hn, mn⟩
      · refine least (U ⊓ (single m)ᶜ) ⟨hs.meet hU k, fU.subset Set.inter_subset_left⟩ ?_
        change (U.val ∩ {m}ᶜ).ncard < U.val.ncard
        refine Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun i => ?_⟩ fU
        exact (i hm).2 rfl
    refine ⟨n, (ultra_eq (near_ultra n) hs fun V hV => hs.up hU fun m hm => ?_).symm⟩
    rw [one m hm]
    exact hV
  · right
    push Not at h
    refine (ultra_eq far_ultra hs fun U hU => ?_).symm
    refine (hs.either U).resolve_right fun k => h _ k hU

/-- Step 2: `B` is countable and infinite, and no algebra of all subsets is. -/
lemma not_all_subsets (X : Type v) : IsEmpty (FC ≃o Set X) := by
  refine ⟨fun i => ?_⟩
  have count : Countable FC := by
    have i : {U : Set ℕ | U.Finite} ⊆ Set.range fun t : Finset ℕ => (t : Set ℕ) := fun U hU =>
      ⟨Set.Finite.toFinset hU, Set.Finite.coe_toFinset hU⟩
    have h1 : {U : Set ℕ | U.Finite}.Countable := (Set.countable_range _).mono i
    have h2 : {U : Set ℕ | Uᶜ.Finite}.Countable :=
      (h1.image compl).mono fun U hU => (Set.mem_image _ _ _).mpr ⟨Uᶜ, hU, compl_compl U⟩
    exact (h1.union h2).to_subtype
  have inf : Infinite FC := Infinite.of_injective single fun m n h =>
    Set.singleton_injective (congrArg Subtype.val h)
  rcases finite_or_infinite X with hX | hX
  · exact not_finite_iff_infinite.mpr inf (Finite.of_equiv _ i.symm.toEquiv)
  · have : Countable (Set X) := Countable.of_equiv _ i.toEquiv
    have f : ℕ ↪ X := Infinite.natEmbedding X
    have : Countable (Set ℕ) := (Set.image_injective.mpr f.injective).countable
    obtain ⟨F, hF⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective F hF

/-- Step 3: the homomorphism `U ↦ g⁻¹(U)`. -/
def inverse (g : ℕ → ℕ) (hg : ∀ T : Set ℕ, T.Finite → (g ⁻¹' T).Finite) :
    BoundedLatticeHom FC FC where
  toFun U := ⟨g ⁻¹' U.val, U.property.imp (hg _) fun h => by
    rw [← Set.preimage_compl]; exact hg _ h⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

lemma pull_near (g : ℕ → ℕ) (hg) (n : ℕ) :
    pull (inverse g hg) ⟨near n, near_ultra n⟩ = ⟨near (g n), near_ultra (g n)⟩ := rfl

lemma pull_far (g : ℕ → ℕ) (hg) :
    pull (inverse g hg) ⟨far, far_ultra⟩ = ⟨far, far_ultra⟩ := by
  refine Subtype.ext (ultra_eq far_ultra (pull _ _).property fun U hU => ?_).symm
  change (g ⁻¹' U.val)ᶜ.Finite
  rw [← Set.preimage_compl]
  exact hg _ hU

/-- `x.alg.points.boolean.solution`. (a) The ultrafilters of `B` are the `F_n` and `F_∞`, and these
are different from each other. (b) `B` is not isomorphic to the algebra of all subsets of a set.
(c) `U ↦ g⁻¹(U)` is a homomorphism, and the map `F ↦ φ⁻¹(F)` that belongs to it sends `F_n` to
`F_{g(n)}` and `F_∞` to `F_∞`. -/
theorem boolean_solution :
    ((∀ s : Set FC, Ultra s ↔ (∃ n, s = near n) ∨ s = far) ∧ Function.Injective near ∧
      ∀ n, near n ≠ far) ∧
    (∀ X : Type v, IsEmpty (FC ≃o Set X)) ∧
    ∀ g : ℕ → ℕ, (∀ T : Set ℕ, T.Finite → (g ⁻¹' T).Finite) →
      ∃ φ : BoundedLatticeHom FC FC, (∀ U, (φ U).val = g ⁻¹' U.val) ∧
        (∀ n, φ ⁻¹' near n = near (g n)) ∧ φ ⁻¹' far = far := by
  refine ⟨⟨fun s => ⟨all_ultra, ?_⟩, fun m n h => ?_, fun n h => ?_⟩, not_all_subsets,
    fun g hg => ⟨inverse g hg, fun _ => rfl, fun _ => rfl, congrArg Subtype.val (pull_far g hg)⟩⟩
  · rintro (⟨n, rfl⟩ | rfl)
    exacts [near_ultra n, far_ultra]
  · exact ((Set.ext_iff.mp h (single m)).mp rfl).symm
  · have : single n ∈ far := h ▸ (rfl : n ∈ ({n} : Set ℕ))
    exact Set.infinite_univ ((Set.union_compl_self {n}) ▸ (Set.finite_singleton n).union this)

end Arche.Lessons.Next.N9Points.Stone
