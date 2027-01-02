import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Generating sets of a finite group and of its quotient by the Frattini subgroup. -/

namespace Arche.Lessons.Nilpotent.GeneratorsModuloFrattini

open Subgroup

variable {G : Type*} [Group G]

/-- The easy direction of part 1, in every group and for every normal subgroup. -/
theorem image_generates (N : Subgroup G) [N.Normal] {S : Set G} (h : closure S = ⊤) :
    closure (QuotientGroup.mk' N '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, h, map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

/-- The converse: `⟨S⟩` meets every coset of `Φ(G)`, so it supplements `Φ(G)`. -/
theorem generates_of_image [Finite G] {S : Set G}
    (h : closure (QuotientGroup.mk' (frattini G) '' S) = ⊤) : closure S = ⊤ := by
  rw [← MonoidHom.map_closure] at h
  refine frattini_nongenerating (eq_top_iff.2 fun g _ => ?_)
  obtain ⟨k, hk, e⟩ : QuotientGroup.mk' (frattini G) g ∈
      (closure S).map (QuotientGroup.mk' (frattini G)) := h ▸ mem_top _
  have hf : k⁻¹ * g ∈ frattini G := QuotientGroup.eq.1 e
  have := mul_mem (mem_sup_left (T := frattini G) hk) (mem_sup_right (S := closure S) hf)
  rwa [mul_inv_cancel_left] at this

/-- The sizes of the generating sets of a group. -/
def generatingSizes (G : Type*) [Group G] : Set ℕ := {k | ∃ S : Set G, closure S = ⊤ ∧ S.ncard = k}

/-- A finite group is cyclic exactly when a set with at most one element generates it. -/
theorem cyclic_iff [Finite G] : IsCyclic G ↔ ∃ k ∈ generatingSizes G, k ≤ 1 := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨1, ⟨{g}, ?_, Set.ncard_singleton g⟩, le_rfl⟩
    rw [← zpowers_eq_closure]
    exact eq_top_iff.2 fun x _ => hg x
  · rintro ⟨_, ⟨S, hS, rfl⟩, h⟩
    obtain ⟨g, hg⟩ : ∃ g, S ⊆ {g} := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
      · exact ⟨1, Set.empty_subset _⟩
      · exact ⟨g, fun x hx => (Set.ncard_le_one S.toFinite).1 h x hx g hg⟩
    refine ⟨g, fun x => ?_⟩
    change x ∈ zpowers g
    rw [zpowers_eq_closure]
    exact closure_mono hg (hS ▸ mem_top x)

/-- Certifies `grp.nilpotent.generators-modulo-frattini.proof-supplement-the-frattini-subgroup`. -/
theorem supplement_the_frattini_subgroup (G : Type*) [Group G] [Finite G] :
    -- 1
    (∀ S : Set G, closure S = ⊤ ↔ closure (QuotientGroup.mk' (frattini G) '' S) = ⊤) ∧
    -- 2
    (∃ d, IsLeast {k | ∃ S : Set G, closure S = ⊤ ∧ S.ncard = k} d ∧
      IsLeast {k | ∃ T : Set (G ⧸ frattini G), closure T = ⊤ ∧ T.ncard = k} d) ∧
    -- 3
    (IsCyclic G ↔ IsCyclic (G ⧸ frattini G)) := by
  classical
  have one (S : Set G) : closure S = ⊤ ↔ closure (QuotientGroup.mk' (frattini G) '' S) = ⊤ :=
    ⟨image_generates _, generates_of_image⟩
  -- the image of a generating set is no larger
  have down : ∀ k ∈ generatingSizes G, ∃ l ∈ generatingSizes (G ⧸ frattini G), l ≤ k := by
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨_, ⟨_, (one S).1 hS, rfl⟩, Set.ncard_image_le S.toFinite⟩
  -- choose one element in each coset
  have up : ∀ k ∈ generatingSizes (G ⧸ frattini G), k ∈ generatingSizes G := by
    rintro _ ⟨T, hT, rfl⟩
    refine ⟨Quotient.out '' T, (one _).2 ?_, Set.ncard_image_of_injective _ Quotient.out_injective⟩
    rw [Set.image_image]
    simpa using hT
  have two : ∃ d, IsLeast (generatingSizes G) d ∧ IsLeast (generatingSizes (G ⧸ frattini G)) d := by
    have ex : ∃ k, k ∈ generatingSizes G := ⟨_, ⊤, by simp, rfl⟩
    refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun k hk => Nat.find_min' ex hk⟩, ?_, fun k hk =>
      Nat.find_min' ex (up k hk)⟩
    obtain ⟨l, hl, le⟩ := down _ (Nat.find_spec ex)
    rwa [← le_antisymm le (Nat.find_min' ex (up l hl))]
  refine ⟨one, two, ?_⟩
  obtain ⟨d, h, h'⟩ := two
  rw [cyclic_iff, cyclic_iff]
  exact ⟨fun ⟨k, hk, le⟩ => ⟨d, h'.1, (h.2 hk).trans le⟩,
    fun ⟨k, hk, le⟩ => ⟨d, h.1, (h'.2 hk).trans le⟩⟩

end Arche.Lessons.Nilpotent.GeneratorsModuloFrattini
