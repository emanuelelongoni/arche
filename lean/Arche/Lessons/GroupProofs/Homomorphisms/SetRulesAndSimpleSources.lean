import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic

/-!
# Images and preimages against set operations, and homomorphisms out of a simple group

The set rules are proved by following one element. A group is simple exactly when it is not trivial and every
homomorphism out of it is injective or trivial.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.SetRulesAndSimpleSources

/-- `A` is a union of fibres of `f`. -/
def IsUnionOfFibres {S T : Type*} (f : S → T) (A : Set S) : Prop :=
  ∃ P : Set T, A = ⋃ t ∈ P, f ⁻¹' {t}

/-- A union of fibres is the preimage of its image. -/
theorem IsUnionOfFibres.preimage_image {S T : Type*} {f : S → T} {A : Set S}
    (h : IsUnionOfFibres f A) {x : S} (hx : f x ∈ f '' A) : x ∈ A := by
  obtain ⟨P, rfl⟩ := h
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨t, ht, rfl⟩ := Set.mem_iUnion₂.mp ha
  exact Set.mem_iUnion₂.mpr ⟨f a, ht, hax.symm⟩

/-- `grp.homs.image-preimage-set-rules.proof-chase-elements`. The four parts and the monotonicity, each by
following one element; the example of a constant map on two points shows that the inclusion in part 2 can be
strict. The index set may be empty. -/
theorem image_preimage_rules {S T : Type*} (f : S → T) :
    ((∀ (I : Type*) (Y : I → Set T), f ⁻¹' (⋃ i, Y i) = ⋃ i, f ⁻¹' (Y i)) ∧
      (∀ (I : Type*) (Y : I → Set T), f ⁻¹' (⋂ i, Y i) = ⋂ i, f ⁻¹' (Y i)) ∧
      (∀ Y : Set T, f ⁻¹' (Set.univ \ Y) = Set.univ \ f ⁻¹' Y)) ∧
    ((∀ (I : Type*) (X : I → Set S), f '' (⋃ i, X i) = ⋃ i, f '' (X i)) ∧
      (∀ (I : Type*) (X : I → Set S), f '' (⋂ i, X i) ⊆ ⋂ i, f '' (X i)) ∧
      ∃ (g : Bool → Unit) (X : Bool → Set Bool), g '' (⋂ i, X i) ≠ ⋂ i, g '' (X i)) ∧
    ((∀ A : Set S, A ⊆ f ⁻¹' (f '' A)) ∧
      (∀ Y : Set T, f '' (f ⁻¹' Y) = Y ∩ f '' Set.univ)) ∧
    ((∀ A B : Set S, IsUnionOfFibres f A → f '' (A ∩ B) = f '' A ∩ f '' B) ∧
      (Function.Injective f → (∀ A : Set S, IsUnionOfFibres f A) ∧
        ∀ A B : Set S, f '' (A ∩ B) = f '' A ∩ f '' B)) ∧
    ((∀ X X' : Set S, X ⊆ X' → f '' X ⊆ f '' X') ∧
      (∀ Y Y' : Set T, Y ⊆ Y' → f ⁻¹' Y ⊆ f ⁻¹' Y')) := by
  have saturated (A B : Set S) (hA : IsUnionOfFibres f A) : f '' (A ∩ B) = f '' A ∩ f '' B := by
    ext t
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨x, ha, rfl⟩, ⟨x, hb, rfl⟩⟩
    · rintro ⟨ht, ⟨b, hb, rfl⟩⟩
      exact ⟨b, ⟨hA.preimage_image ht, hb⟩, rfl⟩
  have all (inj : Function.Injective f) (A : Set S) : IsUnionOfFibres f A := by
    refine ⟨f '' A, ?_⟩
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      exact inj hx ▸ ha
  refine ⟨⟨fun I Y => ?_, fun I Y => ?_, fun Y => ?_⟩, ⟨fun I X => ?_, fun I X => ?_, ?_⟩,
    ⟨fun A a ha => ⟨a, ha, rfl⟩, fun Y => ?_⟩,
    ⟨saturated, fun inj => ⟨all inj, fun A B => saturated A B (all inj A)⟩⟩, ?_, ?_⟩
  · ext x
    rw [Set.mem_preimage, Set.mem_iUnion, Set.mem_iUnion]
    rfl
  · ext x
    rw [Set.mem_preimage, Set.mem_iInter, Set.mem_iInter]
    rfl
  · ext x
    exact Iff.rfl
  · ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, x, hi, rfl⟩
    · rintro ⟨i, x, hi, rfl⟩
      exact ⟨x, Set.mem_iUnion.mpr ⟨i, hi⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iInter.mpr fun i => ⟨x, Set.mem_iInter.mp hx i, rfl⟩
  · refine ⟨fun _ => (), fun i => {i}, fun h => ?_⟩
    have : () ∈ ⋂ i : Bool, (fun _ : Bool => ()) '' {i} :=
      Set.mem_iInter.mpr fun i => ⟨i, rfl, rfl⟩
    rw [← h] at this
    obtain ⟨x, hx, -⟩ := this
    have h₁ : x = true := Set.mem_iInter.mp hx true
    have h₂ : x = false := Set.mem_iInter.mp hx false
    exact Bool.noConfusion (h₁.symm.trans h₂)
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x, trivial, rfl⟩
    · rintro ⟨ht, x, -, rfl⟩
      exact ⟨x, ht, rfl⟩
  · rintro X X' h _ ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩
  · intro Y Y' h x hx
    exact h hx

universe u v

/-- `grp.homs.homs-from-simple.proof-the-kernel-is-normal`. The kernel is normal, so it is trivial or
everything, and the image is `G` modulo the kernel; conversely a normal subgroup is the kernel of the
projection to the quotient. In part 2 homomorphisms to groups in the universe of `G` are enough. -/
theorem homs_from_simple (G : Type u) [Group G] :
    (IsSimpleGroup G → ∀ (H : Type v) [Group H] (f : G →* H),
      (Function.Injective f ∨ ∀ g : G, f g = 1) ∧
      (Subsingleton f.range ∨ Nonempty (f.range ≃* G))) ∧
    (Nontrivial G →
      (∀ (H : Type u) [Group H] (f : G →* H), Function.Injective f ∨ ∀ g : G, f g = 1) →
      IsSimpleGroup G) ∧
    (Subsingleton G → (∀ (H : Type v) [Group H] (f : G →* H), Function.Injective f) ∧
      ¬ IsSimpleGroup G) := by
  refine ⟨fun hG H _ f => ?_, fun hG h => ⟨fun N hN => ?_⟩, fun hG => ⟨fun H _ f a b _ =>
    Subsingleton.elim a b, fun hs => not_subsingleton G hG⟩⟩
  · have image : G ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f
    rcases hG.eq_bot_or_eq_top_of_normal f.ker with hk | hk
    · refine ⟨Or.inl ((MonoidHom.ker_eq_bot_iff f).mp hk), Or.inr ⟨?_⟩⟩
      exact image.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk).trans QuotientGroup.quotientBot)
    · refine ⟨Or.inr fun g => MonoidHom.mem_ker.mp (hk ▸ Subgroup.mem_top g), Or.inl ?_⟩
      have : Subsingleton (G ⧸ f.ker) := QuotientGroup.subsingleton_iff.mpr hk
      exact image.symm.toEquiv.subsingleton
  · rcases h (G ⧸ N) (QuotientGroup.mk' N) with inj | triv
    · left
      rw [← QuotientGroup.ker_mk' N]
      exact (MonoidHom.ker_eq_bot_iff _).mpr inj
    · right
      rw [← QuotientGroup.ker_mk' N]
      exact eq_top_iff.mpr fun g _ => MonoidHom.mem_ker.mpr (triv g)

end Arche.Lessons.GroupProofs.Homomorphisms.SetRulesAndSimpleSources
