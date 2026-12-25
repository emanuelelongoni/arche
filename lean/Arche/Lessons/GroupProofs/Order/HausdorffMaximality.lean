import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
# Hausdorff's maximality principle, twice

Certificates for the two proofs of the order cluster that every chain lies in a maximal chain. Chains are
non-empty, as in the library. Choice is that of Lean.
-/

namespace Arche.Lessons.GroupProofs.Order.HausdorffMaximality

/-- A chain: a non-empty subset in which every two elements are comparable. -/
def Chain {P : Type*} [PartialOrder P] (C : Set P) : Prop := C.Nonempty ∧ IsChain (· ≤ ·) C

/-- A chain that is not strictly contained in another chain. -/
def MaximalChain {P : Type*} [PartialOrder P] (K : Set P) : Prop :=
  Chain K ∧ ∀ L, Chain L → K ⊆ L → L = K

/-- Hausdorff's principle for the poset `P`. -/
def Hausdorff (P : Type*) [PartialOrder P] : Prop :=
  (∀ C₀ : Set P, Chain C₀ → ∃ K, MaximalChain K ∧ C₀ ⊆ K) ∧
  (Nonempty P → ∃ K : Set P, MaximalChain K)

variable {P : Type*} [PartialOrder P]

/-- The last sentence of the theorem: start from a chain with one element. -/
theorem of_containing (h : ∀ C₀ : Set P, Chain C₀ → ∃ K, MaximalChain K ∧ C₀ ⊆ K) :
    Hausdorff P := by
  refine ⟨h, fun ⟨p⟩ => ?_⟩
  obtain ⟨K, hK, _⟩ := h {p} ⟨⟨p, rfl⟩, by simp⟩
  exact ⟨K, hK⟩

/-- The union of a non-empty set of chains, any two of which are nested, is a chain. -/
theorem chain_sUnion {𝒦 : Set (Set P)} (hne : 𝒦.Nonempty) (hall : ∀ K ∈ 𝒦, Chain K)
    (hnest : ∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ⊆ L ∨ L ⊆ K) : Chain (⋃₀ 𝒦) := by
  obtain ⟨K, hK⟩ := hne
  obtain ⟨x, hx⟩ := (hall K hK).1
  refine ⟨⟨x, K, hK, hx⟩, ?_⟩
  rintro x ⟨K₁, h₁, hx⟩ y ⟨K₂, h₂, hy⟩ hxy
  rcases hnest K₁ h₁ K₂ h₂ with h | h
  · exact (hall K₂ h₂).2 (h hx) hy hxy
  · exact (hall K₁ h₁).2 hx (h hy) hxy

/-- The chains of `P` that contain `C₀`, ordered by inclusion. -/
abbrev Above (C₀ : Set P) : Type _ := {C : Set P // Chain C ∧ C₀ ⊆ C}

/-- Every chain of `Above C₀` has a supremum, the union of its members. -/
@[instance_reducible]
noncomputable def chainComplete (C₀ : Set P) : ChainCompletePartialOrder (Above C₀) :=
  { (inferInstance : PartialOrder (Above C₀)) with
    cSup := fun c => ⟨⋃₀ (Subtype.val '' c.carrier), by
      constructor
      · refine chain_sUnion (c.Nonempty'.image _) ?_ ?_
        · rintro _ ⟨K, _, rfl⟩
          exact K.2.1
        · rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩
          exact c.isChain'.total hK hL
      · obtain ⟨K, hK⟩ := c.Nonempty'
        exact fun x hx => ⟨K, ⟨K, hK, rfl⟩, K.2.2 hx⟩⟩
    le_cSup := fun c K hK x hx => ⟨K, ⟨K, hK, rfl⟩, hx⟩
    cSup_le := by
      rintro c L hL x ⟨_, ⟨K, hK, rfl⟩, hx⟩
      exact hL K hK hx }

/-- The points by which the chain `K` can be enlarged. -/
def plus (K : Set P) : Set P := {x | x ∉ K ∧ IsChain (· ≤ ·) (insert x K)}

/-- `grp.order.hausdorff-maximality.proof-fixed-point-on-the-poset-of-chains`.
The chains containing `C₀` have suprema of chains, namely unions. A choice function gives an inflationary
map that enlarges a chain by one point whenever that is possible. By the theorem of Bourbaki and Witt it
has a fixed point, and a fixed point is a maximal chain. -/
theorem hausdorff_by_fixed_point (P : Type*) [PartialOrder P] : Hausdorff P := by
  classical
  apply of_containing
  intro C₀ hC₀
  obtain ⟨c, hc⟩ : ∃ c : {A : Set P // A.Nonempty} → P, ∀ A, c A ∈ A.1 :=
    Classical.axiomOfChoice (r := fun (A : {A : Set P // A.Nonempty}) (x : P) => x ∈ A.1)
      fun A => A.2
  let enlarge : Above C₀ → Above C₀ := fun K =>
    if h : (plus K.1).Nonempty then
      ⟨insert (c ⟨plus K.1, h⟩) K.1,
        ⟨⟨_, Set.mem_insert _ _⟩, (hc ⟨plus K.1, h⟩).2⟩, K.2.2.trans (Set.subset_insert _ _)⟩
    else K
  have inflationary : ∀ K, K ≤ enlarge K := by
    intro K
    by_cases h : (plus K.1).Nonempty
    · simp only [enlarge, dite_eq_left h]
      exact Set.subset_insert _ _
    · simp only [enlarge, dite_eq_right h]
      exact le_rfl
  let _ : ChainCompletePartialOrder (Above C₀) := chainComplete C₀
  have : Nonempty (Above C₀) := ⟨⟨C₀, hC₀, Set.Subset.rfl⟩⟩
  obtain ⟨K, hK⟩ :=
    ChainCompletePartialOrder.nonempty_fixedPoints_of_inflationary (f := enlarge) inflationary
  have hfix : enlarge K = K := hK
  have hempty : ¬ (plus K.1).Nonempty := by
    intro h
    simp only [enlarge, dite_eq_left h] at hfix
    have hmem : c ⟨plus K.1, h⟩ ∈ K.1 := by
      have e : insert (c ⟨plus K.1, h⟩) K.1 = K.1 := congrArg Subtype.val hfix
      exact e.subset (Set.mem_insert _ _)
    exact (hc ⟨plus K.1, h⟩).1 hmem
  refine ⟨K.1, ⟨K.2.1, fun L hL hKL => ?_⟩, K.2.2⟩
  refine Set.Subset.antisymm (fun x hx => ?_) hKL
  by_contra hxK
  exact hempty ⟨x, hxK, hL.2.mono (Set.insert_subset hx hKL)⟩

/-- `grp.order.hausdorff-maximality.proof-zorn-on-the-poset-of-chains`.
The family of chains containing `C₀` is closed under unions of nested members, so Zorn's lemma for
families of sets gives a maximal member, which is a maximal chain. -/
theorem hausdorff_by_zorn (P : Type*) [PartialOrder P] : Hausdorff P := by
  apply of_containing
  intro C₀ hC₀
  obtain ⟨K, hsub, hK⟩ := zorn_subset_nonempty {C : Set P | Chain C ∧ C₀ ⊆ C} (by
    intro 𝒦 h𝒦 hnest hne
    refine ⟨⋃₀ 𝒦, ⟨chain_sUnion hne (fun K hK => (h𝒦 hK).1)
      (fun K hK L hL => hnest.total hK hL), ?_⟩, fun K hK => Set.subset_sUnion_of_mem hK⟩
    obtain ⟨K, hK⟩ := hne
    exact fun x hx => ⟨K, hK, (h𝒦 hK).2 hx⟩) C₀ ⟨hC₀, Set.Subset.rfl⟩
  refine ⟨K, ⟨hK.prop.1, fun L hL hKL => ?_⟩, hsub⟩
  exact Set.Subset.antisymm (hK.le_of_ge ⟨hL, hsub.trans hKL⟩ hKL) hKL

end Arche.Lessons.GroupProofs.Order.HausdorffMaximality
