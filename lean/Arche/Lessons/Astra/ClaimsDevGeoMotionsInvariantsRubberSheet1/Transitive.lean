import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Transitive

open Equiv

theorem m7 :
    (∀ n k : ℕ, 3 ≤ n → k ≤ n - 2 → ∀ R : Set (Fin k → Fin n),
      (∀ g ∈ alternatingGroup (Fin n), ∀ t ∈ R, g ∘ t ∈ R) →
      ∀ σ : Perm (Fin n), ∀ t ∈ R, σ ∘ t ∈ R) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ R : Set (Fin n → Fin n),
      (∀ g ∈ alternatingGroup (Fin n), ∀ t ∈ R, g ∘ t ∈ R) ∧
      ¬ ∀ σ : Perm (Fin n), ∀ t ∈ R, σ ∘ t ∈ R) := by
  constructor
  · intro n k hn hk R h σ t ht
    rcases Int.units_eq_one_or (Perm.sign σ) with he | ho
    · exact h σ (Perm.mem_alternatingGroup.mpr he) t ht
    -- Exchange two omitted points to correct the sign without changing the list.
    let s := Finset.univ.image t
    have le : s.card ≤ k := Finset.card_image_le.trans (by simp)
    have many : 1 < sᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp many
    have he : σ * swap a b ∈ alternatingGroup (Fin n) := by
      rw [Perm.mem_alternatingGroup, map_mul, ho, Perm.sign_swap hab, neg_mul_neg, one_mul]
    have eq : σ ∘ t = (σ * swap a b) ∘ t := by
      funext i
      have mem : t i ∈ s := Finset.mem_image_of_mem t (Finset.mem_univ _)
      have h₁ : t i ≠ a := fun e => Finset.mem_compl.mp ha (e ▸ mem)
      have h₂ : t i ≠ b := fun e => Finset.mem_compl.mp hb (e ▸ mem)
      simp [swap_apply_of_ne_of_ne h₁ h₂]
    rw [eq]
    exact h _ he t ht
  · intro n hn
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    -- The orbit of the identity list consists of exactly the even permutations.
    refine ⟨{t | ∃ g ∈ alternatingGroup (Fin n), (g : Fin n → Fin n) = t}, ?_, ?_⟩
    · rintro g hg _ ⟨f, hf, rfl⟩
      exact ⟨g * f, Subgroup.mul_mem _ hg hf, rfl⟩
    · intro h
      obtain ⟨g, hg, he⟩ := h (swap a b) id ⟨1, Subgroup.one_mem _, rfl⟩
      have eq : g = swap a b := Equiv.ext (congrFun he)
      rw [eq, Perm.mem_alternatingGroup, Perm.sign_swap hab] at hg
      exact (by decide : (-1 : ℤˣ) ≠ 1) hg

private theorem match_pair {X : Type*} (a b : Fin 2 → X)
    (pat : a 0 = a 1 ↔ b 0 = b 1) : ∃ f : Perm X, f ∘ a = b := by
  classical
  let s := swap (a 0) (b 0)
  have e : s (a 0) = b 0 := swap_apply_left _ _
  by_cases same : a 0 = a 1
  · refine ⟨s, ?_⟩
    funext i
    fin_cases i
    · exact e
    · change s (a 1) = b 1
      rw [← same, e, pat.mp same]
  have h₁ : b 0 ≠ s (a 1) := by rw [← e]; exact s.injective.ne same
  have h₂ : b 0 ≠ b 1 := mt pat.mpr same
  refine ⟨swap (s (a 1)) (b 1) * s, ?_⟩
  funext i
  fin_cases i
  · change swap _ _ (s (a 0)) = b 0
    rw [e, swap_apply_of_ne_of_ne h₁ h₂]
  · exact swap_apply_left _ _

private theorem binary {X : Type*} (R : Set (Fin 2 → X)) :
    (∀ σ : Perm X, ∀ t ∈ R, σ ∘ t ∈ R) ↔
      R = ∅ ∨ R = {t | t 0 = t 1} ∨ R = {t | t 0 ≠ t 1} ∨ R = Set.univ := by
  constructor
  · intro h
    have mem (a : Fin 2 → X) : a ∈ R ↔
        ((a 0 = a 1 ∧ ∃ t ∈ R, t 0 = t 1) ∨ (a 0 ≠ a 1 ∧ ∃ t ∈ R, t 0 ≠ t 1)) := by
      constructor
      · intro ha
        by_cases e : a 0 = a 1
        · exact .inl ⟨e, a, ha, e⟩
        · exact .inr ⟨e, a, ha, e⟩
      · rintro (⟨he,t,ht,ht'⟩ | ⟨he,t,ht,ht'⟩) <;>
          obtain ⟨σ,rfl⟩ := match_pair t a (by simp [ht',he]) <;> exact h σ t ht
    by_cases he : ∃ t ∈ R, t 0 = t 1
    · by_cases hn : ∃ t ∈ R, t 0 ≠ t 1
      · right; right; right; ext t; rw [mem]; simp [he, hn, em]
      · right; left; ext t; rw [mem]; simp [he, hn]
    · by_cases hn : ∃ t ∈ R, t 0 ≠ t 1
      · right; right; left; ext t; rw [mem]; simp [he, hn]
      · left; ext t; rw [mem]; simp [he, hn]
  · rintro (rfl|rfl|rfl|rfl) <;> simp

/-- Complete the distinct entries of a short tuple to k points, even when X is infinite. -/
theorem m12 (X : Type*) :
    (∀ k : ℕ, Nonempty (Fin k ↪ X) → ∀ G : Subgroup (Perm X),
      (∀ a b : Fin k → X, Function.Injective a → Function.Injective b → ∃ g ∈ G, g ∘ a = b) →
      ∀ m : ℕ, m ≤ k → ∀ R : Set (Fin m → X),
      (∀ g ∈ G, ∀ t ∈ R, g ∘ t ∈ R) → ∀ σ : Perm X, ∀ t ∈ R, σ ∘ t ∈ R) ∧
    (Nontrivial X → ∀ R : Set (Fin 2 → X), (∀ σ : Perm X, ∀ t ∈ R, σ ∘ t ∈ R) ↔
      R = ∅ ∨ R = {t | t 0 = t 1} ∨ R = {t | t 0 ≠ t 1} ∨ R = Set.univ) := by
  classical
  refine ⟨?_, fun _ => binary⟩
  rintro k ⟨e⟩ G trans m hm R hR σ t ht
  let s := Finset.univ.image t
  let d := Finset.univ.map e
  have le : s.card ≤ k := Finset.card_image_le.trans (by simpa using hm)
  have ge : k ≤ (s ∪ d).card := by
    have h := Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := d))
    simpa [d] using h
  obtain ⟨u,hu,_,hk⟩ := Finset.exists_subsuperset_card_eq Finset.subset_union_left le ge
  let b : Fin k ≃ ↥u := (Fintype.equivFinOfCardEq (by simpa using hk)).symm
  let a : Fin k → X := fun i => b i
  have hi : Function.Injective a := Subtype.val_injective.comp b.injective
  obtain ⟨g,hg,he⟩ := trans a (σ ∘ a) hi (σ.injective.comp hi)
  have eq : σ ∘ t = g ∘ t := by
    funext i
    have mem : t i ∈ u := hu (Finset.mem_image_of_mem t (Finset.mem_univ _))
    obtain ⟨j,hj⟩ := b.surjective ⟨t i,mem⟩
    have e' : a j = t i := congrArg Subtype.val hj
    exact (show g (t i) = σ (t i) by rw [← e']; exact congrFun he j).symm
  rw [eq]
  exact hR g hg t ht

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Transitive
