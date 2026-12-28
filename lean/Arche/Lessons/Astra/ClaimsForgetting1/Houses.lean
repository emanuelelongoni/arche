import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Houses
noncomputable section

open Set
abbrev Allowed (S : Set ℕ) := S.Finite ∨ Sᶜ.Finite

lemma neg {S : Set ℕ} (h : Allowed S) : Allowed Sᶜ := by
  simpa [Allowed,or_comm] using h

lemma union {S T : Set ℕ} (h : Allowed S) (k : Allowed T) : Allowed (S ∪ T) := by
  rcases h with h|h
  · rcases k with k|k
    · exact Or.inl (h.union k)
    exact Or.inr (k.subset (compl_subset_compl.mpr subset_union_right))
  exact Or.inr (h.subset (compl_subset_compl.mpr subset_union_left))

lemma inter {S T : Set ℕ} (h : Allowed S) (k : Allowed T) : Allowed (S ∩ T) := by
  simpa using neg (union (neg h) (neg k))

/-- Only values on allowed questions are used. Truth values represent the two answers. -/
def Law (f : Set ℕ → Prop) :=
  (∀ S, Allowed S → (f Sᶜ ↔ ¬ f S)) ∧
  (∀ S T, Allowed S → Allowed T → (f (S ∪ T) ↔ f S ∨ f T)) ∧
  (∀ S T, Allowed S → Allowed T → (f (S ∩ T) ↔ f S ∧ f T))

def answer : Option ℕ → Set ℕ → Prop
  | none, S => Sᶜ.Finite
  | some n, S => n ∈ S

lemma exclusive {S : Set ℕ} (h : S.Finite) : ¬ Sᶜ.Finite := by
  intro k
  exact Set.infinite_univ (by simpa using h.union k)

lemma correct (n : Option ℕ) : Law (answer n) := by
  cases n with
  | some n => exact ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  | none =>
    have hn (S) (h : Allowed S) : answer none Sᶜ ↔ ¬ answer none S := by
      simp only [answer,compl_compl]
      exact ⟨exclusive,fun k => h.resolve_right k⟩
    have hi (S T : Set ℕ) : answer none (S ∩ T) ↔ answer none S ∧ answer none T := by
      simp only [answer,compl_inter,Set.finite_union]
    refine ⟨hn,?_,fun S T _ _ => hi S T⟩
    intro S T h k
    rw [← not_iff_not,← hn _ (union h k),compl_union,hi,hn _ h,hn _ k,not_or]

lemma house {f : Set ℕ → Prop} (h : Law f) :
    ∃ n, ∀ S, Allowed S → (f S ↔ answer n S) := by
  have hs (n : ℕ) : Allowed {n} := Or.inl (finite_singleton n)
  by_cases yes : ∃ n, f {n}
  · obtain ⟨n,hn⟩ := yes
    have up (S : Set ℕ) (hS : Allowed S) (e : n ∈ S) : f S :=
      ((h.2.2 _ _ (hs n) hS).mp (by rw [inter_eq_left.mpr (singleton_subset_iff.mpr e)]; exact hn)).2
    refine ⟨some n,fun S hS => ⟨fun hf => ?_,up S hS⟩⟩
    by_contra hnS
    exact (h.1 _ hS).mp (up _ (neg hS) hnS) hf
  have no (S : Set ℕ) (k : S.Finite) : ¬ f S := by
    induction S,k using Set.Finite.induction_on with
    | empty =>
      have a : Allowed ∅ := Or.inl finite_empty
      have t := h.2.2 _ _ a (neg a)
      rw [h.1 _ a,empty_inter] at t
      tauto
    | @insert n S _ k ih =>
      rw [show insert n S = {n} ∪ S by rfl,h.2.1 _ _ (hs n) (Or.inl k)]
      exact not_or.mpr ⟨fun w => yes ⟨n,w⟩,ih⟩
  refine ⟨none,fun S hS => ⟨fun hf => hS.resolve_left (fun e => no S e hf),fun k => ?_⟩⟩
  exact Classical.byContradiction fun w => no _ k ((h.1 S hS).mpr w)

theorem newHouse (f : Set ℕ → Prop) :
    Law f ↔ ∃! n, ∀ S, Allowed S → (f S ↔ answer n S) := by
  constructor
  · intro h
    obtain ⟨n,he⟩ := house h
    refine ⟨n,he,fun m hm => ?_⟩
    have eq (i : ℕ) := (hm {i} (.inl (finite_singleton i))).symm.trans
      (he {i} (.inl (finite_singleton i)))
    have no (i : ℕ) := exclusive (finite_singleton i)
    cases m with
    | none =>
      cases n with
      | none => rfl
      | some n => exact (no n ((eq n).mpr rfl)).elim
    | some m =>
      cases n with
      | none => exact (no m ((eq m).mp rfl)).elim
      | some n => exact congrArg some (show m = n from (eq n).mpr rfl)
  rintro ⟨n,e,_⟩
  refine ⟨fun S h => ?_,fun S T h k => ?_,fun S T h k => ?_⟩
  · rw [e _ (neg h),e _ h]; exact (correct n).1 S h
  · rw [e _ (union h k),e _ h,e _ k]; exact (correct n).2.1 S T h k
  rw [e _ (inter h k),e _ h,e _ k]; exact (correct n).2.2 S T h k

theorem infinitely (f : Set ℕ → Prop) (hc : ∀ S, f Sᶜ ↔ ¬ f S)
    (hu : ∀ s : ℕ → Set ℕ, f (⋃ i, s i) ↔ ∃ i, f (s i)) :
    ∃! n : ℕ, ∀ S, f S ↔ n ∈ S := by
  have up {S T : Set ℕ} (sub : S ⊆ T) (h : f S) : f T := by
    let s := fun i : ℕ => if i = 0 then S else T
    have e : (⋃ i, s i) = T := by
      refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
      · unfold s; split <;> simp [sub]
      simpa [s] using subset_iUnion s 1
    rw [← e,hu]
    exact ⟨0,by simpa [s]⟩
  have top : f univ := by
    by_contra h
    exact h (up (subset_univ _) ((hc univ).mpr h))
  have e : (⋃ i : ℕ, {i}) = univ := by ext; simp
  rw [← e,hu] at top
  obtain ⟨n,hn⟩ := top
  refine ⟨n,fun S => ⟨fun h => ?_,fun h => up (singleton_subset_iff.mpr h) hn⟩,?_⟩
  · by_contra h'
    exact (hc S).mp (up (singleton_subset_iff.mpr h') hn) h
  intro y hy
  exact (hy {n}).mp hn

end
end Arche.Lessons.Astra.ClaimsForgetting1.Houses
