import Arche.Lessons.Astra.SeriesCompositionSeries1.Largest

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice2.Forced

open Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms
open Arche.Lessons.Astra.SeriesCompositionSeries1.Largest
universe u

/-- A descending composition series recorded recursively in the successive subgroups.
The maximal normal condition is equivalent to simplicity of the factor by
`maximal_normal_subgroups.1`. -/
inductive Descent : (G : Type u) → [Group G] → Type (u+1) where
  | stop {G : Type u} [Group G] (h : Subsingleton G) : Descent G
  | step {G : Type u} [Group G] (M : Subgroup G) (h : IsMaximalNormal M)
      (tail : Descent M) : Descent G

variable {G : Type u} [Group G]

def AllForced {G : Type u} [Group G] : Descent G → Prop
  | .stop _ => True
  | .step M _ s => (∀ N : Subgroup G, IsMaximalNormal N → N = M) ∧ AllForced s

lemma trivial [Subsingleton G] (s : Descent G) : s = .stop inferInstance := by
  cases s with
  | stop => rfl
  | step M h => exact (h.2.1 (Subsingleton.elim _ _)).elim

theorem existsSeries (G : Type u) [Group G] [Finite G] : Nonempty (Descent G) := by
  induction e : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst e
    rcases subsingleton_or_nontrivial G with h | h
    · exact ⟨.stop h⟩
    obtain ⟨M, _, hm, _⟩ := (certificate G).2.1 h
    obtain ⟨t⟩ := ih _ (lt_of_le_of_ne (Subgroup.card_le_card_group M)
      fun eq => hm.2.1 (Subgroup.eq_top_of_card_eq M eq)) M rfl
    exact ⟨.step M hm t⟩

abbrev First (G : Type u) [Group G] := {M : Subgroup G // IsMaximalNormal M}

def splitFirst (G : Type u) [Group G] [Nontrivial G] :
    Descent G ≃ Σ M : First G, Descent M.val where
  toFun
    | .stop h => (not_subsingleton G h).elim
    | .step M hm t => ⟨⟨M, hm⟩, t⟩
  invFun x := .step x.1.val x.1.property x.2
  left_inv s := by cases s with
                   | stop h => exact (not_subsingleton G h).elim
                   | step => rfl
  right_inv _ := rfl

lemma smaller [Finite G] (M : First G) : Nat.card M.val < Nat.card G :=
  lt_of_le_of_ne (Subgroup.card_le_card_group M.val)
    fun e => M.property.2.1 (Subgroup.eq_top_of_card_eq M.val e)

theorem finiteSeries (G : Type u) [Group G] [Finite G] : Finite (Descent G) := by
  induction e : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst e
    rcases subsingleton_or_nontrivial G with h | h
    · have : Subsingleton (Descent G) := ⟨fun s t => (trivial s).trans (trivial t).symm⟩
      infer_instance
    have : ∀ M : First G, Finite (Descent M.val) := fun M => ih _ (smaller M) M.val rfl
    exact Finite.of_equiv _ (splitFirst G).symm

noncomputable def count (G : Type u) [Group G] := Nat.card (Descent G)

lemma positive [Finite G] : 0 < count G := by
  have := finiteSeries G
  have := existsSeries G
  exact Nat.card_pos

lemma recursion [Finite G] [Nontrivial G] [Fintype (First G)] :
    count G = ∑ M : First G, count M.val := by
  have : ∀ M : First G, Finite (Descent M.val) := fun M => finiteSeries _
  exact (Nat.card_congr (splitFirst G)).trans Nat.card_sigma

lemma firstStep [Finite G] : count G = 1 ↔ Subsingleton G ∨
    ∃ M : First G, (∀ N : First G, N = M) ∧ count M.val = 1 := by
  classical
  rcases subsingleton_or_nontrivial G with h | h
  · exact iff_of_true (Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun s t => (trivial s).trans (trivial t).symm⟩, existsSeries G⟩) (.inl h)
  let _ := Fintype.ofFinite (First G)
  rw [recursion, or_iff_right (not_subsingleton G)]
  constructor
  · intro one
    obtain ⟨K, _, hk, _⟩ := (certificate G).2.1 h
    let M : First G := ⟨K, hk⟩
    let f := fun N : First G => count N.val
    have eq : (∑ N ∈ Finset.univ.erase M, f N) + f M = 1 :=
      (Finset.sum_erase_add _ f (Finset.mem_univ M)).trans one
    have pos : 0 < f M := positive
    have zero : ∑ N ∈ Finset.univ.erase M, f N = 0 := by omega
    refine ⟨M, ?_, show f M = 1 by omega⟩
    intro N
    by_contra ne
    have bad := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero N
      (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩)
    exact (show 0 < f N from positive).ne' bad
  · rintro ⟨M, only, one⟩
    rw [Finset.sum_eq_single_of_mem M (Finset.mem_univ _)
      (fun N _ ne => (ne (only N)).elim)]
    exact one

theorem unwound [Finite G] (s : Descent G) : count G = 1 ↔ AllForced s := by
  revert ‹Finite G›
  induction s with
  | stop h => intro; exact iff_of_true (firstStep.mpr (.inl h)) (by simp [AllForced])
  | @step G _ M hm tail ih =>
    intro fin
    have nt : ¬ Subsingleton G := fun _ => hm.2.1 (Subsingleton.elim _ _)
    rw [firstStep, or_iff_right nt, AllForced]
    constructor
    · rintro ⟨K, only, one⟩
      obtain rfl := only ⟨M, hm⟩
      exact ⟨fun N hn => congrArg Subtype.val (only ⟨N, hn⟩), ih.mp one⟩
    · rintro ⟨only, forced⟩
      exact ⟨⟨M, hm⟩, fun N => Subtype.ext (only _ N.property), ih.mpr forced⟩

theorem certificate (G : Type u) [Group G] [Finite G] :
    (count G = 1 ↔ Subsingleton G ∨
      ∃ M : First G, (∀ N : First G, N = M) ∧ count M.val = 1) ∧
    (∀ s : Descent G, count G = 1 ↔ AllForced s) ∧ Nonempty (Descent G) :=
  ⟨firstStep, unwound, existsSeries G⟩

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice2.Forced
