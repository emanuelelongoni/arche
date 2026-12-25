import Arche.Lessons.First.W4Topology.Uniformities

set_option autoImplicit false

/-!
Filters and sequences in a uniform space, in the words of `top.filters.complete`: small sets, Cauchy
filters, Cauchy sequences, completeness and the uniformity of a subset. Uniformities, their topology
and its neighbourhoods are those of `Uniformities.lean`. Mathlib's `UniformSpace` is not used.
-/

namespace Arche.Lessons.First.W4Topology.Entourages

open Set Topology Neighbourhoods Uniformities

variable {X : Type*}

/-- The uniformity that a filter base on `X × X` generates. It is enough to check the three rules on
the base. -/
def ofBase (𝓑 : Set (Set (X × X))) (hb : IsFilterBase 𝓑) (h1 : ∀ B ∈ 𝓑, ∀ x, (x, x) ∈ B)
    (h2 : ∀ B ∈ 𝓑, ∃ C ∈ 𝓑, C ⊆ inv B) (h3 : ∀ B ∈ 𝓑, ∃ C ∈ 𝓑, comp C C ⊆ B) : Uniformity X where
  ent := generated 𝓑 hb
  refl := by
    rintro E ⟨B, hB, h⟩ x
    exact h (h1 B hB x)
  symm := by
    rintro E ⟨B, hB, h⟩
    obtain ⟨C, hC, hCB⟩ := h2 B hB
    exact ⟨C, hC, fun p hp => h (hCB hp)⟩
  half := by
    rintro E ⟨B, hB, h⟩
    obtain ⟨C, hC, hCB⟩ := h3 B hB
    exact ⟨C, ⟨C, hC, Subset.rfl⟩, hCB.trans h⟩

/-- `x n → x` for the topology `T`. -/
def SeqTo (T : TopologicalSpace X) (a : ℕ → X) (x : X) : Prop :=
  ∀ U, IsOpen[T] U → x ∈ U → ∃ N, ∀ n ≥ N, a n ∈ U

/-- The filter `𝓕` converges to `x` for the topology `T`. -/
def FilterTo (T : TopologicalSpace X) (𝓕 : Filter X) (x : X) : Prop :=
  ∀ U, IsOpen[T] U → x ∈ U → U ∈ 𝓕

/-- A Cauchy sequence. -/
def CauchySequence (𝒰 : Uniformity X) (a : ℕ → X) : Prop :=
  ∀ E ∈ 𝒰.ent, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (a m, a n) ∈ E

/-- `A` is `E`-small: `A × A ⊆ E`. -/
def Small (E : Set (X × X)) (A : Set X) : Prop := A ×ˢ A ⊆ E

/-- A Cauchy filter: proper, with an `E`-small member for every entourage `E`. -/
def CauchyFilter (𝒰 : Uniformity X) (𝓕 : Filter X) : Prop :=
  ∅ ∉ 𝓕 ∧ ∀ E ∈ 𝒰.ent, ∃ A ∈ 𝓕, Small E A

/-- Every Cauchy filter converges. -/
def Complete (𝒰 : Uniformity X) : Prop :=
  ∀ 𝓕, CauchyFilter 𝒰 𝓕 → ∃ x, FilterTo (𝒰.top) 𝓕 x

/-- Every Cauchy sequence converges. -/
def SequencesConverge (𝒰 : Uniformity X) : Prop :=
  ∀ a, CauchySequence 𝒰 a → ∃ x, SeqTo (𝒰.top) a x

/-- The set `E ∩ (A × A)` as a set of pairs of points of `A`. -/
def trace (A : Set X) (E : Set (X × X)) : Set (A × A) := {p | (p.1.1, p.2.1) ∈ E}

/-- The uniformity of a subset `A`. Its entourages are the sets `E ∩ (A × A)`. -/
def restrict (𝒰 : Uniformity X) (A : Set X) : Uniformity A where
  ent :=
    { sets := {E' | ∃ E ∈ 𝒰.ent, E' = trace A E}
      univ_sets := ⟨univ, Filter.univ_mem, rfl⟩
      sets_of_superset := by
        rintro _ F ⟨E, hE, rfl⟩ h
        refine ⟨E ∪ {p | ∃ q ∈ F, p = (q.1.1, q.2.1)},
          Filter.mem_of_superset hE subset_union_left, ?_⟩
        ext p
        constructor
        · exact fun hp => .inr ⟨p, hp, rfl⟩
        · rintro (hp | ⟨q, hq, hpq⟩)
          · exact h hp
          · have : p = q := Prod.ext (Subtype.ext (congrArg Prod.fst hpq))
              (Subtype.ext (congrArg Prod.snd hpq))
            exact this ▸ hq
      inter_sets := by
        rintro _ _ ⟨E, hE, rfl⟩ ⟨E', hE', rfl⟩
        exact ⟨E ∩ E', Filter.inter_mem hE hE', rfl⟩ }
  refl := by
    rintro _ ⟨E, hE, rfl⟩ x
    exact 𝒰.refl E hE x
  symm := by
    rintro _ ⟨E, hE, rfl⟩
    exact ⟨inv E, 𝒰.symm E hE, rfl⟩
  half := by
    rintro _ ⟨E, hE, rfl⟩
    obtain ⟨D, hD, hDE⟩ := 𝒰.half E hE
    exact ⟨trace A D, ⟨D, hD, rfl⟩, fun p ⟨y, h1, h2⟩ => hDE ⟨y, h1, h2⟩⟩

theorem mem_restrict {𝒰 : Uniformity X} {A : Set X} {E' : Set (A × A)} :
    E' ∈ (restrict 𝒰 A).ent ↔ ∃ E ∈ 𝒰.ent, E' = trace A E := Iff.rfl

/-- Its topology is the subspace topology. -/
theorem top_restrict (𝒰 : Uniformity X) (A : Set X) (V : Set A) :
    IsOpen[(restrict 𝒰 A).top] V ↔
      ∃ U, IsOpen[𝒰.top] U ∧ V = {a : A | a.1 ∈ U} := by
  constructor
  · intro hV
    refine ⟨⋃₀ {U | IsOpen[𝒰.top] U ∧ {a : A | a.1 ∈ U} ⊆ V},
      (𝒰.top).isOpen_sUnion _ fun U hU => hU.1, ?_⟩
    ext a
    constructor
    · intro ha
      obtain ⟨_, ⟨E, hE, rfl⟩, hEV⟩ := hV a ha
      obtain ⟨U, hU, haU, hUE⟩ := isNbhd_at 𝒰 hE a.1
      exact ⟨U, ⟨hU, fun b hb => hEV (hUE hb)⟩, haU⟩
    · rintro ⟨U, ⟨_, hUV⟩, haU⟩
      exact hUV haU
  · rintro ⟨U, hU, rfl⟩ a ha
    obtain ⟨E, hE, hEU⟩ := hU a.1 ha
    exact ⟨trace A E, ⟨E, hE, rfl⟩, fun b hb => hEU hb⟩

end Arche.Lessons.First.W4Topology.Entourages
