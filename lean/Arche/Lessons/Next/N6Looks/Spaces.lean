import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! No set of spaces sees every topology, but two spaces do from outside (`cat.looks.spaces`).
The set of test spaces is a family `P : ι → Type u` with `ι : Type u`. -/

namespace Arche.Lessons.Next.N6Looks.Spaces

open Set
open Cardinal hiding univ

universe u v w

/-! ### Part (a) -/

/-- The set `Y = M ∪ {∞}`, where `none` is `∞`. -/
def Pointed (M : Type u) : Type u := Option M

/-- The point `∞`. -/
def Pointed.infty {M : Type u} : Pointed M := (none : Option M)

/-- Step 1. The topology of `Y`: a set `U` is open exactly if `∞ ∉ U` or the complement of `U` is
smaller than `M`. The proof for intersections uses that `M` is infinite. -/
instance {M : Type u} [Infinite M] : TopologicalSpace (Pointed M) where
  IsOpen U := Pointed.infty ∉ U ∨ #(Uᶜ : Set (Pointed M)) < #M
  isOpen_univ := .inr (by
    rw [compl_univ, mk_eq_zero]
    exact aleph0_pos.trans_le (aleph0_le_mk M))
  isOpen_inter U V hU hV := by
    rcases hU with hU | hU
    · exact .inl fun h => hU h.1
    rcases hV with hV | hV
    · exact .inl fun h => hV h.2
    · right
      rw [compl_inter]
      exact (mk_union_le _ _).trans_lt (add_lt_of_lt (aleph0_le_mk M) hU hV)
  isOpen_sUnion C hC := by
    by_cases h : Pointed.infty ∈ ⋃₀ C
    · obtain ⟨U, hU, hin⟩ := h
      have hs := (hC U hU).resolve_left (not_not.2 hin)
      exact .inr ((mk_le_mk_of_subset (compl_subset_compl.2 (subset_sUnion_of_mem hU))).trans_lt hs)
    · exact .inl h

theorem isOpen_pointed {M : Type u} [Infinite M] {U : Set (Pointed M)} :
    IsOpen U ↔ Pointed.infty ∉ U ∨ #(Uᶜ : Set (Pointed M)) < #M := Iff.rfl

/-- The space `X`: the set `Y` with the discrete topology. -/
def Discrete (M : Type u) : Type u := Pointed M

instance {M : Type u} : TopologicalSpace (Discrete M) := ⊥

instance {M : Type u} : DiscreteTopology (Discrete M) := ⟨rfl⟩

/-- The map `f : X → Y`, the identity on the points. -/
def relax (M : Type u) [Infinite M] : C(Discrete M, Pointed M) := ⟨fun x => x, continuous_bot⟩

/-- Step 1. The point `∞` alone is not open in `Y`: its complement is as large as `M`. -/
theorem infty_not_open {M : Type u} [Infinite M] :
    ¬ IsOpen ({Pointed.infty} : Set (Pointed M)) := by
  rintro (h | h)
  · exact h rfl
  · refine h.not_ge (mk_le_of_injective (f := fun m : M => ⟨(some m : Option M), ?_⟩) ?_)
    · exact fun h => Option.some_ne_none m h
    · exact fun a b hab => Option.some_injective _ (congrArg Subtype.val hab)

/-- Step 1. The map `f` is not a homeomorphism. -/
theorem relax_not_homeo (M : Type u) [Infinite M] : ¬ IsHomeomorph (relax M) := fun h =>
  infty_not_open (M := M) <| by
    have := h.isOpenMap ({(Pointed.infty : Pointed M)} : Set (Pointed M))
      (isOpen_discrete (α := Discrete M) _)
    exact (image_singleton (f := relax M)) ▸ this

/-- Step 1. An infinite set that is larger than every space of the family: the subsets of the
disjoint union of `ℕ` and of all the spaces. -/
abbrev Large {ι : Type u} (P : ι → Type u) : Type u := Set (ℕ ⊕ Σ i, P i)

instance {ι : Type u} (P : ι → Type u) : Infinite (Large P) :=
  Infinite.of_injective (fun n : ℕ => ({Sum.inl n} : Set (ℕ ⊕ Σ i, P i)))
    fun _ _ h => Sum.inl_injective (singleton_injective h)

theorem lt_large {ι : Type u} (P : ι → Type u) (i : ι) : #(P i) < #(Large P) := by
  have h1 : #(P i) ≤ #(ℕ ⊕ Σ i, P i) :=
    mk_le_of_injective (f := fun p => Sum.inr ⟨i, p⟩)
      fun _ _ h => sigma_mk_injective (Sum.inr_injective h)
  exact h1.trans_lt (by rw [mk_set]; exact cantor _)

/-- Step 2. A continuous map from a space smaller than `M` to `Y` is continuous for the discrete
topology too. -/
theorem continuous_discrete {M P : Type u} [Infinite M] [TopologicalSpace P] (hP : #P < #M)
    {g : P → Pointed M} (hg : Continuous g) : Continuous (Y := Discrete M) g := by
  -- `∞` has a neighbourhood that contains no other point of the image
  have hinf : IsOpen (g ⁻¹' {Pointed.infty}) := by
    let A : Set (Pointed M) := range g \ {Pointed.infty}
    have hA : #A < #M := (mk_le_mk_of_subset sdiff_subset).trans_lt (mk_range_le.trans_lt hP)
    have hV : IsOpen Aᶜ := isOpen_pointed.2 (.inr (by rwa [compl_compl]))
    have : g ⁻¹' {Pointed.infty} = g ⁻¹' Aᶜ := by
      ext p
      simp [A]
    rw [this]
    exact hV.preimage hg
  -- the sets without `∞` are open in `Y`
  have hB : ∀ B : Set (Pointed M), Pointed.infty ∉ B → IsOpen (g ⁻¹' B) := fun B h =>
    (isOpen_pointed.2 (.inl h)).preimage hg
  refine continuous_def.2 fun (B : Set (Pointed M)) _ => ?_
  change IsOpen ((g : P → Pointed M) ⁻¹' B)
  by_cases h : Pointed.infty ∈ B
  · have hs : g ⁻¹' B = g ⁻¹' (B \ {Pointed.infty}) ∪ g ⁻¹' {Pointed.infty} := by
      rw [← preimage_union, sdiff_union_of_subset (singleton_subset_iff.2 h)]
    rw [hs]
    exact (hB _ (by simp)).union hinf
  · exact hB B h

/-- Part (a) for the spaces of steps 1 and 2. -/
theorem lift_unique {M P : Type u} [Infinite M] [TopologicalSpace P] (hP : #P < #M)
    (g : C(P, Pointed M)) : ∃! h : C(P, Discrete M), (relax M).comp h = g :=
  ⟨⟨g, continuous_discrete hP g.continuous⟩, rfl, fun _ hh =>
    ContinuousMap.ext fun p => DFunLike.congr_fun hh p⟩

/-! ### Part (b) -/

/-- The set `{0, 1}` that carries the topology of `S`. -/
inductive S : Type w
  | zero
  | one

/-- The open sets of `S` are `∅`, `{1}` and `S`. -/
instance : TopologicalSpace S.{w} where
  IsOpen U := U = ∅ ∨ U = {S.one} ∨ U = univ
  isOpen_univ := .inr (.inr rfl)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl <;> simp
  isOpen_sUnion C hC := by
    by_cases h0 : univ ∈ C
    · exact .inr (.inr (univ_subset_iff.1 (subset_sUnion_of_mem h0)))
    by_cases h1 : {S.one} ∈ C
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

theorem isOpen_S {U : Set S.{w}} : IsOpen U ↔ U = ∅ ∨ U = {S.one} ∨ U = univ := Iff.rfl

/-- The set `{0, 1}` that carries the topology of `I`. -/
inductive I : Type w
  | zero
  | one

/-- The open sets of `I` are `∅` and `I`. -/
instance : TopologicalSpace I.{w} where
  IsOpen U := U = ∅ ∨ U = univ
  isOpen_univ := .inr rfl
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> simp
  isOpen_sUnion C hC := by
    by_cases h0 : univ ∈ C
    · exact .inr (univ_subset_iff.1 (subset_sUnion_of_mem h0))
    · exact .inl (sUnion_eq_empty.2 fun U hU => (hC U hU).resolve_right fun h => h0 (h ▸ hU))

theorem isOpen_I {U : Set I.{w}} : IsOpen U ↔ U = ∅ ∨ U = univ := Iff.rfl

/-- The condition of (b) for a space `T`: every continuous `k : X → T` is `h ∘ f` for exactly one
continuous `h : Y → T`. -/
def Sees {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (T : Type w) [TopologicalSpace T] : Prop :=
  ∀ k : C(X, T), ∃! h : C(Y, T), h.comp f = k

section
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
/-- Step 3. The map to `I` that is given by the set `B` of the points that go to `1`. -/
noncomputable def toI (B : Set X) : C(X, I.{w}) where
  toFun x := if x ∈ B then .one else .zero
  continuous_toFun := continuous_def.2 fun U hU => by
    rcases isOpen_I.1 hU with rfl | rfl <;> simp

theorem toI_eq_one {B : Set X} {x : X} : toI.{u, w} B x = I.one ↔ x ∈ B := by
  by_cases h : x ∈ B <;> simp [toI, h]

/-- Step 3. For `T = I` the condition says that `B ↦ f⁻¹(B)` is a bijection from the subsets of
`Y` to the subsets of `X`. -/
theorem preimage_bijective {f : C(X, Y)} (hI : Sees f I.{w}) :
    Function.Bijective (fun B : Set Y => f ⁻¹' B) := by
  constructor
  · intro B C (h : f ⁻¹' B = f ⁻¹' C)
    obtain ⟨_, _, huniq⟩ := hI (toI (f ⁻¹' B))
    have hBC : toI.{v, w} B = toI C := by
      refine (huniq _ (ContinuousMap.ext fun _ => rfl)).trans (huniq _ ?_).symm
      exact h ▸ ContinuousMap.ext fun _ => rfl
    ext y
    rw [← toI_eq_one.{v, w}, hBC, toI_eq_one]
  · intro A
    obtain ⟨h, hh, _⟩ := hI (toI A)
    refine ⟨h ⁻¹' {I.one}, ?_⟩
    ext x
    rw [← toI_eq_one.{u, w} (B := A), ← hh]
    rfl

/-- Step 3. If the condition holds for `T = I`, then `f` is bijective. -/
theorem bijective {f : C(X, Y)} (hI : Sees f I.{w}) : Function.Bijective f := by
  obtain ⟨hinj, hsurj⟩ := preimage_bijective hI
  constructor
  · intro x x' hx
    obtain ⟨B, hB⟩ := hsurj {x}
    have hB' : f ⁻¹' B = {x} := hB
    have h1 : x ∈ f ⁻¹' B := hB' ▸ rfl
    have h2 : x' ∈ f ⁻¹' B := by
      change f x' ∈ B
      rw [← hx]
      exact h1
    rw [hB'] at h2
    exact h2.symm
  · have : univ = range f := hinj (a₁ := univ) (a₂ := range f) (by simp)
    exact range_eq_univ.1 this.symm

open Classical in
/-- Step 4. A map to `S` is continuous exactly if the points that go to `1` form an open set. -/
theorem continuous_to_S {k : X → S.{w}} : Continuous k ↔ IsOpen (k ⁻¹' {S.one}) := by
  refine ⟨fun h => (isOpen_S.2 (.inr (.inl rfl))).preimage h, fun h => continuous_def.2 ?_⟩
  intro U hU
  rcases isOpen_S.1 hU with rfl | rfl | rfl
  · simp
  · exact h
  · simp

open Classical in
/-- Step 4. For `T = S` the condition gives for each open `U ⊆ X` an open `V ⊆ Y` with
`f⁻¹(V) = U`. -/
theorem open_from_target {f : C(X, Y)} (hS : Sees f S.{w}) {U : Set X} (hU : IsOpen U) :
    ∃ V : Set Y, IsOpen V ∧ f ⁻¹' V = U := by
  have hk : (fun x => if x ∈ U then S.one.{w} else S.zero) ⁻¹' {S.one} = U := by
    ext x
    by_cases h : x ∈ U <;> simp [h]
  obtain ⟨h, hh, _⟩ := hS ⟨_, continuous_to_S.2 (hk.symm ▸ hU)⟩
  refine ⟨h ⁻¹' {S.one}, continuous_to_S.1 h.continuous, ?_⟩
  rw [← preimage_comp, ← ContinuousMap.coe_comp, hh]
  exact hk

/-- Step 4. If the condition holds for `T = I` and for `T = S`, then `f` is a homeomorphism. -/
theorem homeo_of_sees {f : C(X, Y)} (hS : Sees f S.{w}) (hI : Sees f I.{w}) :
    IsHomeomorph f := by
  have hb := bijective hI
  refine ⟨f.continuous, fun U hU => ?_, hb⟩
  obtain ⟨V, hV, rfl⟩ := open_from_target hS hU
  rwa [image_preimage_eq V hb.2]

/-- Step 4, the converse: if `f` is a homeomorphism, then `k ∘ f⁻¹` is the only map whose
composition with `f` is `k`, for every space `T`. -/
theorem sees_of_homeo {f : C(X, Y)} (hf : IsHomeomorph f) (T : Type w) [TopologicalSpace T] :
    Sees f T := by
  intro k
  let e : X ≃ₜ Y := hf.homeomorph
  have he : ∀ x, e x = f x := fun _ => rfl
  refine ⟨⟨k ∘ e.symm, k.continuous.comp e.symm.continuous⟩, ?_, fun h hh => ?_⟩
  · ext x
    change k (e.symm (f x)) = k x
    rw [← he, e.symm_apply_apply]
  · ext y
    change h y = k (e.symm y)
    rw [← hh]
    change h y = h (f (e.symm y))
    rw [← he, e.apply_symm_apply]

end

/-- `cat.looks.spaces.proof`. (a) For every set of test spaces there is a continuous bijection
`f : X → Y`, not a homeomorphism, such that each continuous map from a test space to `Y` is `f ∘ h`
for exactly one continuous `h`. (b) A continuous map is a homeomorphism if and only if the maps to
`S` and to `I` correspond by composition with it. -/
theorem spaces :
    (∀ (ι : Type u) (P : ι → Type u) [∀ i, TopologicalSpace (P i)],
      ∃ (X Y : Type u) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : C(X, Y)),
        Function.Bijective f ∧ ¬ IsHomeomorph f ∧
          ∀ (i : ι) (g : C(P i, Y)), ∃! h : C(P i, X), f.comp h = g) ∧
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)),
      IsHomeomorph f ↔
        (∀ k : C(X, S.{w}), ∃! h : C(Y, S.{w}), h.comp f = k) ∧
          ∀ k : C(X, I.{w}), ∃! h : C(Y, I.{w}), h.comp f = k) :=
  ⟨fun _ P _ => ⟨Discrete (Large P), Pointed (Large P), inferInstance, inferInstance,
      relax (Large P), Function.bijective_id, relax_not_homeo _,
      fun i g => lift_unique (lt_large P i) g⟩,
    fun _ _ _ _ _ => ⟨fun hf => ⟨sees_of_homeo hf _, sees_of_homeo hf _⟩,
      fun h => homeo_of_sees h.1 h.2⟩⟩

end Arche.Lessons.Next.N6Looks.Spaces
