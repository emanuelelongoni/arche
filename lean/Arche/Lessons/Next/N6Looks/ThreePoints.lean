import Arche.Lessons.Next.N6Looks.Spaces
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset

/-!
Two spaces with three points whose maps into the two test spaces correspond, without a homeomorphism.
The test spaces `S` and `I` are those of `cat.looks.spaces`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.ThreePoints

open Set Arche.Lessons.Next.N6Looks.Spaces

/-! ### The two spaces -/

/-- The set `{1, 2, 3}`. -/
inductive Pt
  | one
  | two
  | three
  deriving DecidableEq, Fintype

/-- The topology on `{1, 2, 3}` whose open sets are `∅`, `A` and the whole set. -/
abbrev oneOpen (A : Set Pt) : TopologicalSpace Pt where
  IsOpen U := U = ∅ ∨ U = A ∨ U = univ
  isOpen_univ := .inr (.inr rfl)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl <;> simp
  isOpen_sUnion C hC := by
    by_cases h0 : univ ∈ C
    · exact .inr (.inr (univ_subset_iff.1 (subset_sUnion_of_mem h0)))
    by_cases h1 : A ∈ C
    · refine .inr (.inl (subset_antisymm (sUnion_subset fun U hU => ?_) (subset_sUnion_of_mem h1)))
      rcases hC U hU with rfl | rfl | rfl
      · exact empty_subset _
      · exact subset_rfl
      · exact absurd hU h0
    · refine .inl (sUnion_eq_empty.2 fun U hU => ?_)
      rcases hC U hU with rfl | rfl | rfl
      · rfl
      · exact absurd hU h1
      · exact absurd hU h0

/-- The space `X`. -/
def X : Type := Pt

/-- The space `Y`. -/
def Y : Type := Pt

/-- The open sets of `X` are `∅`, `{1}` and `X`. -/
instance : TopologicalSpace X := oneOpen {Pt.one}

/-- The open sets of `Y` are `∅`, `{1, 2}` and `Y`. -/
instance : TopologicalSpace Y := oneOpen {Pt.one, Pt.two}

theorem isOpen_X {U : Set X} : IsOpen U ↔ U = ∅ ∨ U = ({Pt.one} : Set Pt) ∨ U = univ := Iff.rfl

theorem isOpen_Y {U : Set Y} :
    IsOpen U ↔ U = ∅ ∨ U = ({Pt.one, Pt.two} : Set Pt) ∨ U = univ := Iff.rfl

/-! ### Step 1 -/

/-- Step 1. No open set of `Y` has exactly one element. -/
theorem no_open_point (y : Y) : ¬ IsOpen ({y} : Set Y) := by
  intro h
  have key : ∀ y : Pt, ¬ (({y} : Set Pt) = ∅ ∨ ({y} : Set Pt) = {Pt.one, Pt.two} ∨
      ({y} : Set Pt) = univ) := by
    intro y
    simp only [Set.ext_iff, mem_singleton_iff, mem_empty_iff_false, mem_insert_iff, mem_univ]
    revert y
    decide
  exact key y (isOpen_Y.1 h)

/-- Step 1. The spaces are not homeomorphic: the open set `{1}` would go to an open set with one
element. -/
theorem not_homeomorphic : IsEmpty (X ≃ₜ Y) := by
  refine ⟨fun e => no_open_point (e Pt.one) ?_⟩
  have h : IsOpen (e '' ({Pt.one} : Set Pt)) := e.isOpenMap _ (isOpen_X.2 (.inr (.inl rfl)))
  exact (image_singleton (f := e) (a := Pt.one)) ▸ h

/-! ### Step 2 -/

/-- The exchange on finite sets: `{1}` with `{1, 2}` and `{2, 3}` with `{3}`. -/
def exchange : Finset Pt ≃ Finset Pt :=
  (Equiv.swap {Pt.one} {Pt.one, Pt.two}).trans (Equiv.swap {Pt.two, Pt.three} {Pt.three})

/-- Step 2. The bijection `σ` from the subsets of `X` to the subsets of `Y`. -/
noncomputable def σ : Set X ≃ Set Y :=
  ((Fintype.finsetEquivSet (α := Pt)).symm.trans exchange).trans (Fintype.finsetEquivSet (α := Pt))

theorem σ_coe (U : Finset Pt) : σ (U : Set Pt) = ((exchange U : Finset Pt) : Set Pt) := by
  change Fintype.finsetEquivSet (exchange (Fintype.finsetEquivSet.symm (U : Set Pt))) = _
  rw [Fintype.finsetEquivSet_symm_apply, Finset.toFinset_coe]
  rfl

/-- Every subset is one of finitely many. -/
theorem all_finite (U : Set Pt) : ∃ F : Finset Pt, U = F :=
  ⟨Fintype.finsetEquivSet.symm U, (Fintype.finsetEquivSet.apply_symm_apply U).symm⟩

/-- Step 2. The values of `σ`. -/
theorem σ_values :
    σ ({Pt.one} : Set Pt) = ({Pt.one, Pt.two} : Set Pt) ∧
    σ ({Pt.one, Pt.two} : Set Pt) = ({Pt.one} : Set Pt) ∧
    σ ({Pt.two, Pt.three} : Set Pt) = ({Pt.three} : Set Pt) ∧
    σ ({Pt.three} : Set Pt) = ({Pt.two, Pt.three} : Set Pt) ∧
    σ (∅ : Set Pt) = (∅ : Set Pt) ∧ σ (univ : Set Pt) = (univ : Set Pt) ∧
    σ ({Pt.two} : Set Pt) = ({Pt.two} : Set Pt) ∧
    σ ({Pt.one, Pt.three} : Set Pt) = ({Pt.one, Pt.three} : Set Pt) := by
  have val : ∀ (F G : Finset Pt), exchange F = G → σ (F : Set Pt) = (G : Set Pt) :=
    fun F G h => (σ_coe F).trans (congrArg _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using val {Pt.one} {Pt.one, Pt.two} (by decide)
  · simpa using val {Pt.one, Pt.two} {Pt.one} (by decide)
  · simpa using val {Pt.two, Pt.three} {Pt.three} (by decide)
  · simpa using val {Pt.three} {Pt.two, Pt.three} (by decide)
  · simpa using val ∅ ∅ (by decide)
  · simpa using val Finset.univ Finset.univ (by decide)
  · simpa using val {Pt.two} {Pt.two} (by decide)
  · simpa using val {Pt.one, Pt.three} {Pt.one, Pt.three} (by decide)

/-- Step 2. `σ` sends the open sets of `X` exactly to the open sets of `Y`. -/
theorem σ_open (U : Set X) : IsOpen (σ U) ↔ IsOpen U := by
  obtain ⟨h1, -, -, -, h0, hu, -, -⟩ := σ_values
  rw [isOpen_X, isOpen_Y]
  refine or_congr ?_ (or_congr ?_ ?_)
  · exact ⟨fun h => σ.injective (h.trans h0.symm), fun h => h ▸ h0⟩
  · exact ⟨fun h => σ.injective (h.trans h1.symm), fun h => h ▸ h1⟩
  · exact ⟨fun h => σ.injective (h.trans hu.symm), fun h => h ▸ hu⟩

/-- Step 2. `σ` sends complements to complements. -/
theorem σ_compl (U : Set X) : σ Uᶜ = (σ U)ᶜ := by
  obtain ⟨F, rfl⟩ := all_finite U
  have h : ∀ F : Finset Pt, exchange Fᶜ = (exchange F)ᶜ := by decide
  have hF : σ ((Fᶜ : Finset Pt) : Set Pt) = (((exchange F)ᶜ : Finset Pt) : Set Pt) := by
    rw [σ_coe, h]
  rw [Finset.coe_compl, Finset.coe_compl, ← σ_coe] at hF
  exact hF

/-! ### Step 3 -/

/-- The names of the two test spaces. -/
inductive Test
  | S
  | I

/-- The test space with a given name. -/
def Test.Space : Test → Type
  | .S => Spaces.S.{0}
  | .I => Spaces.I.{0}

instance : ∀ T : Test, TopologicalSpace T.Space
  | .S => inferInstanceAs (TopologicalSpace Spaces.S.{0})
  | .I => inferInstanceAs (TopologicalSpace Spaces.I.{0})

/-- The point `0`. -/
def Test.zero : ∀ T : Test, T.Space
  | .S => Spaces.S.zero
  | .I => Spaces.I.zero

/-- The point `1`. -/
def Test.one : ∀ T : Test, T.Space
  | .S => Spaces.S.one
  | .I => Spaces.I.one

theorem zero_or_one (T : Test) (t : T.Space) : t = T.zero ∨ t = T.one := by
  cases T <;> cases t <;> first | exact .inl rfl | exact .inr rfl

theorem zero_ne_one (T : Test) : T.zero ≠ T.one := by
  cases T <;> exact fun h => by cases h

/-- The subset that belongs to a map into a test space: the points that go to `1`. -/
def subsetOf {Z : Type} {T : Test} (g : Z → T.Space) : Set Z := g ⁻¹' {T.one}

/-- A map into a test space is determined by its subset. -/
theorem subsetOf_injective {Z : Type} {T : Test} {g h : Z → T.Space}
    (same : subsetOf g = subsetOf h) : g = h := by
  funext z
  have hz : g z = T.one ↔ h z = T.one := Set.ext_iff.1 same z
  rcases zero_or_one T (g z) with a | a <;> rcases zero_or_one T (h z) with b | b
  · rw [a, b]
  · exact absurd (a.symm.trans (hz.2 b)) (zero_ne_one T)
  · exact absurd (b.symm.trans (hz.1 a)) (zero_ne_one T)
  · rw [a, b]

/-- The subsets that belong to continuous maps: the open ones for `S`, and all for `I`. -/
def Allowed {Z : Type} [TopologicalSpace Z] : Test → Set Z → Prop
  | .S, B => IsOpen B
  | .I, _ => True

/-- The continuous maps to `S` are given by the open subsets and those to `I` by all subsets. -/
theorem continuous_iff {Z : Type} [TopologicalSpace Z] {T : Test} (g : Z → T.Space) :
    Continuous g ↔ Allowed T (subsetOf g) := by
  cases T
  · exact continuous_to_S (k := g)
  · refine iff_of_true (continuous_def.2 fun U hU => ?_) trivial
    rcases isOpen_I.1 hU with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ

open Classical in
/-- Every allowed subset belongs to exactly one continuous map. -/
theorem exists_map {Z : Type} [TopologicalSpace Z] {T : Test} {B : Set Z} (hB : Allowed T B) :
    ∃! g : C(Z, T.Space), subsetOf g = B := by
  let g : Z → T.Space := fun z => if z ∈ B then T.one else T.zero
  have hg : subsetOf g = B := by
    ext z
    change (if z ∈ B then T.one else T.zero) = T.one ↔ z ∈ B
    by_cases h : z ∈ B <;> simp [h, zero_ne_one]
  exact ⟨⟨g, (continuous_iff g).2 (hg.symm ▸ hB)⟩, hg,
    fun h hh => DFunLike.coe_injective (subsetOf_injective (hh.trans hg.symm))⟩

theorem σ_allowed {T : Test} {B : Set X} : Allowed T (σ B) ↔ Allowed T B := by
  cases T
  · exact σ_open B
  · exact Iff.rfl

/-- `σ_T` sends a continuous map `X → T` to the map `Y → T` that belongs to the image of its subset
under `σ`. -/
noncomputable def σT (T : Test) (g : C(X, T.Space)) : C(Y, T.Space) :=
  (exists_map (σ_allowed.2 ((continuous_iff g).1 g.continuous))).choose

theorem subsetOf_σT (T : Test) (g : C(X, T.Space)) : subsetOf (σT T g) = σ (subsetOf g) :=
  (exists_map (σ_allowed.2 ((continuous_iff g).1 g.continuous))).choose_spec.1

theorem σT_bijective (T : Test) : Function.Bijective (σT T) := by
  constructor
  · intro g h e
    refine DFunLike.coe_injective (subsetOf_injective (σ.injective ?_))
    rw [← subsetOf_σT, ← subsetOf_σT, e]
  · intro h
    have hB : Allowed T (σ.symm (subsetOf h)) := by
      rw [← σ_allowed, σ.apply_symm_apply]
      exact (continuous_iff h).1 h.continuous
    obtain ⟨g, hg, -⟩ := exists_map hB
    refine ⟨g, DFunLike.coe_injective (subsetOf_injective ?_)⟩
    rw [subsetOf_σT, hg, σ.apply_symm_apply]

/-- Step 3. The four maps `k` from `{0, 1}` to itself. If `g` belongs to `B`, then `k ∘ g` belongs to
`B`, to the complement of `B`, to `∅` or to the whole set, and the case depends only on `k`. -/
theorem four_maps {T T' : Test} (k : T.Space → T'.Space) :
    (∀ (Z : Type) (g : Z → T.Space), subsetOf (k ∘ g) = subsetOf g) ∨
    (∀ (Z : Type) (g : Z → T.Space), subsetOf (k ∘ g) = (subsetOf g)ᶜ) ∨
    (∀ (Z : Type) (g : Z → T.Space), subsetOf (k ∘ g) = ∅) ∨
    (∀ (Z : Type) (g : Z → T.Space), subsetOf (k ∘ g) = univ) := by
  have n := zero_ne_one T
  have n' := zero_ne_one T'
  rcases zero_or_one T' (k T.zero) with h0 | h0 <;>
    rcases zero_or_one T' (k T.one) with h1 | h1
  · refine .inr (.inr (.inl fun Z g => Set.ext fun z => ?_))
    change k (g z) = T'.one ↔ False
    rcases zero_or_one T (g z) with a | a <;> simp [a, h0, h1, n']
  · refine .inl fun Z g => Set.ext fun z => ?_
    change k (g z) = T'.one ↔ g z = T.one
    rcases zero_or_one T (g z) with a | a <;> simp [a, h0, h1, n, n']
  · refine .inr (.inl fun Z g => Set.ext fun z => ?_)
    change k (g z) = T'.one ↔ ¬ g z = T.one
    rcases zero_or_one T (g z) with a | a <;> simp [a, h0, h1, n, n']
  · refine .inr (.inr (.inr fun Z g => Set.ext fun z => ?_))
    change k (g z) = T'.one ↔ True
    rcases zero_or_one T (g z) with a | a <;> simp [a, h0, h1]

/-- Step 3. `σ_{T'}(k ∘ g) = k ∘ σ_T(g)`. -/
theorem notice_nothing (T T' : Test) (k : C(T.Space, T'.Space)) (g : C(X, T.Space)) :
    σT T' (k.comp g) = k.comp (σT T g) := by
  refine DFunLike.coe_injective (subsetOf_injective ?_)
  rw [subsetOf_σT, ContinuousMap.coe_comp, ContinuousMap.coe_comp]
  obtain ⟨-, -, -, -, h0, hu, -, -⟩ := σ_values
  rcases four_maps k with h | h | h | h
  · rw [h, h, subsetOf_σT]
  · rw [h, h, subsetOf_σT, σ_compl]
  · rw [h, h]
    exact h0
  · rw [h, h]
    exact hu

/-! ### Step 4 -/

/-- Step 4. A bijection of the points sends subsets to subsets with the same number of elements, and
`σ` does not. -/
theorem not_from_points (e : X ≃ Y) : ¬ ∀ U : Set X, σ U = e '' U := by
  intro h
  have h1 := (σ_values.1).symm.trans (h ({Pt.one} : Set Pt))
  have two : ({Pt.one, Pt.two} : Set Pt).ncard = 2 := ncard_pair (by decide)
  have one : (e '' ({Pt.one} : Set Pt)).ncard = 1 :=
    (ncard_image_of_injective _ e.injective).trans (ncard_singleton Pt.one)
  have := congrArg Set.ncard h1
  exact absurd (two.symm.trans (this.trans one)) (by decide)

/-- Step 4. No continuous map `f : X → Y` has `σ_T(g) ∘ f = g` for all `T` and `g`. Such a map would
be bijective by step 3 of `cat.looks.spaces`, and `σ` would be the map `U ↦ f(U)`. -/
theorem not_from_map (f : C(X, Y)) : ¬ ∀ (T : Test) (g : C(X, T.Space)), (σT T g).comp f = g := by
  intro h
  have sees : Sees f Spaces.I.{0} := fun k => by
    refine ⟨σT .I k, h .I k, fun l hl => ?_⟩
    obtain ⟨g, rfl⟩ := (σT_bijective .I).2 l
    exact congrArg (σT .I) ((h .I g).symm.trans hl)
  have bij := Spaces.bijective sees
  refine not_from_points (Equiv.ofBijective f bij) fun U => ?_
  obtain ⟨g, hg, -⟩ := exists_map (T := .I) (B := U) trivial
  have pre : f ⁻¹' (σ U) = U := by
    calc f ⁻¹' (σ U) = f ⁻¹' subsetOf (σT .I g) := by rw [subsetOf_σT, hg]
      _ = subsetOf ((σT .I g).comp f) := rfl
      _ = U := by rw [h, hg]
  calc σ U = f '' (f ⁻¹' σ U) := (image_preimage_eq _ bij.2).symm
    _ = f '' U := by rw [pre]

/-- Step 4, the other direction: no continuous map `f : Y → X` has `σ_T(g) = g ∘ f` for all `T` and
`g`. -/
theorem not_from_map_back (f : C(Y, X)) : ¬ ∀ (T : Test) (g : C(X, T.Space)), σT T g = g.comp f := by
  intro h
  have sees : Sees f Spaces.I.{0} := fun k => by
    obtain ⟨g, hg⟩ := (σT_bijective .I).2 k
    refine ⟨g, (h .I g).symm.trans hg, fun l hl => (σT_bijective .I).1 ?_⟩
    exact ((h .I l).trans hl).trans hg.symm
  have bij := Spaces.bijective sees
  refine not_from_points (Equiv.ofBijective f bij).symm fun U => ?_
  obtain ⟨g, hg, -⟩ := exists_map (T := .I) (B := U) trivial
  have pre : σ U = f ⁻¹' U := by
    calc σ U = subsetOf (σT .I g) := by rw [subsetOf_σT, hg]
      _ = subsetOf (g.comp f) := by rw [h]
      _ = f ⁻¹' subsetOf g := rfl
      _ = f ⁻¹' U := by rw [hg]
  rw [pre, Equiv.image_symm_eq_preimage]
  rfl

/-- **`x.cat.looks.three-points.solution`.** (a) `X` and `Y` are not homeomorphic. (b) The bijection
`σ` exchanges `{1}` with `{1, 2}` and `{2, 3}` with `{3}` and fixes the other four subsets; it sends
the open sets of `X` exactly to those of `Y`, and complements to complements. (c) There is exactly
one family of maps `σ_T` that sends each continuous `g : X → T` to the continuous map `Y → T` that
belongs to the image of the subset of `g`; it is bijective, and `σ_{T'}(k ∘ g) = k ∘ σ_T(g)`.
(d) No bijection of the points induces `σ`, and no continuous map between the spaces, in either
direction, induces the maps `σ_T`. -/
theorem solution :
    IsEmpty (X ≃ₜ Y) ∧
    ∃ σ : Set X ≃ Set Y,
      ((σ ({Pt.one} : Set Pt) = ({Pt.one, Pt.two} : Set Pt) ∧
        σ ({Pt.one, Pt.two} : Set Pt) = ({Pt.one} : Set Pt) ∧
        σ ({Pt.two, Pt.three} : Set Pt) = ({Pt.three} : Set Pt) ∧
        σ ({Pt.three} : Set Pt) = ({Pt.two, Pt.three} : Set Pt) ∧
        σ (∅ : Set Pt) = (∅ : Set Pt) ∧ σ (univ : Set Pt) = (univ : Set Pt) ∧
        σ ({Pt.two} : Set Pt) = ({Pt.two} : Set Pt) ∧
        σ ({Pt.one, Pt.three} : Set Pt) = ({Pt.one, Pt.three} : Set Pt)) ∧
      (∀ U, IsOpen (σ U) ↔ IsOpen U) ∧ ∀ U, σ Uᶜ = (σ U)ᶜ) ∧
      ∃ σT : ∀ T : Test, C(X, T.Space) → C(Y, T.Space),
        (∀ T g h, h = σT T g ↔ h ⁻¹' {T.one} = σ (g ⁻¹' {T.one})) ∧
        (∀ T, Function.Bijective (σT T)) ∧
        (∀ (T T' : Test) (k : C(T.Space, T'.Space)) (g : C(X, T.Space)),
          σT T' (k.comp g) = k.comp (σT T g)) ∧
        (∀ e : X ≃ Y, ¬ ∀ U, σ U = e '' U) ∧
        (∀ f : C(X, Y), ¬ ∀ (T : Test) (g : C(X, T.Space)), (σT T g).comp f = g) ∧
        ∀ f : C(Y, X), ¬ ∀ (T : Test) (g : C(X, T.Space)), σT T g = g.comp f :=
  ⟨not_homeomorphic, σ, ⟨σ_values, σ_open, σ_compl⟩, σT,
    fun T g _ => ⟨fun e => e ▸ subsetOf_σT T g, fun e =>
      DFunLike.coe_injective (subsetOf_injective (e.trans (subsetOf_σT T g).symm))⟩,
    σT_bijective, notice_nothing, not_from_points, not_from_map, not_from_map_back⟩

end Arche.Lessons.Next.N6Looks.ThreePoints
