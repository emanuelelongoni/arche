import Arche.Lessons.Matchings.Hall

namespace Arche.Lessons.Astra.ClaimsCombOrderHall1.Search
open Arche.Lessons.Matchings.Hall Finset
variable {A B : Type*} [DecidableEq A] [DecidableEq B]
  {N : A → Finset B} {M : Finset A} {f : A → B} {r : A}

/-- Enlarge the set of people asked by following every wish to its current owner. -/
def expand (N : A → Finset B) (M : Finset A) (f : A → B) (S : Finset A) :=
  S ∪ M.filter (fun j => f j ∈ S.biUnion N)

def asked (N : A → Finset B) (M : Finset A) (f : A → B) (r : A) : ℕ → Finset A
  | 0 => {r}
  | t+1 => expand N M f (asked N M f r t)

lemma grows (t : ℕ) : asked N M f r t ⊆ asked N M f r (t+1) :=
  subset_union_left

lemma root (t : ℕ) : r ∈ asked N M f r t := by
  induction t with
  | zero => simp [asked]
  | succ t ih => exact grows _ ih

lemma inside (t : ℕ) : asked N M f r t ⊆ insert r M := by
  induction t with
  | zero => simp [asked]
  | succ t ih => exact union_subset ih ((filter_subset _ M).trans (subset_insert _ _))

/-- After at most |M| rounds no new owner can be reached. -/
lemma stable : asked N M f r (M.card+1) = asked N M f r M.card := by
  have aux (t : ℕ) : asked N M f r (t+1) = asked N M f r t ∨
      t+1 ≤ (asked N M f r t).card := by
    induction t with
    | zero => right; simp [asked]
    | succ t ih =>
      rcases ih with eq | le
      · left
        exact congrArg (expand N M f) eq
      by_cases h : asked N M f r t = asked N M f r (t+1)
      · left
        exact congrArg (expand N M f) h.symm
      right
      exact Nat.succ_le_of_lt (lt_of_le_of_lt le
        (card_lt_card (ssubset_iff_subset_ne.mpr ⟨grows _,h⟩)))
  by_contra h
  have le := (aux M.card).resolve_left h
  have lt := card_lt_card (ssubset_iff_subset_ne.mpr
    ⟨grows (N := N) (M := M) (f := f) (r := r) M.card,Ne.symm h⟩)
  have bound := (card_le_card (inside (N := N) (M := M) (f := f) (r := r) (M.card+1))).trans
    (card_insert_le _ _)
  omega

/-- An alternating path with the current hole at i. Each new owner j gives
the previous hole its old assignment. No owner is visited twice. -/
inductive Trail (N : A → Finset B) (M : Finset A) (f : A → B) (r : A) :
    Finset A → A → (A → B) → Prop
  | start : Trail N M f r {r} r f
  | step {v i j g} : Trail N M f r v i g → j ∈ M → j ∉ v → f j ∈ N i →
      Trail N M f r (insert j v) j (Function.update g i (f j))

lemma reached (t : ℕ) (j : A) (hj : j ∈ asked N M f r t) :
    ∃ v ⊆ asked N M f r t, ∃ g, Trail N M f r v j g := by
  induction t generalizing j with
  | zero =>
    simp [asked] at hj
    subst j
    exact ⟨_,Subset.rfl,_,.start⟩
  | succ t ih =>
    by_cases old : j ∈ asked N M f r t
    · obtain ⟨v,hv,g,hg⟩ := ih _ old
      exact ⟨v,hv.trans (grows _),g,hg⟩
    obtain ⟨jm,hit⟩ := mem_filter.mp ((mem_union.mp hj).resolve_left old)
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hit
    obtain ⟨v,hv,g,hg⟩ := ih _ hi
    exact ⟨_,insert_subset hj (hv.trans (grows _)),_,.step hg jm (fun h => old (hv h)) he⟩

omit [DecidableEq B] in
lemma add {i : A} {b : B} (h : Good N M f) (wish : b ∈ N i)
    (fresh : ∀ j ∈ M, b ≠ f j) :
    Good N (insert i M) (Function.update f i b) := by
  constructor
  · intro j hj k hk
    simp only [mem_coe,mem_insert] at hj hk
    by_cases ji : j = i
    · subst j
      by_cases ki : k = i
      · exact fun _ => ki.symm
      rw [Function.update_self,Function.update_of_ne ki]
      exact fun e => (fresh k (hk.resolve_left ki) e).elim
    by_cases ki : k = i
    · subst k
      rw [Function.update_self,Function.update_of_ne ji]
      exact fun e => (fresh j (hj.resolve_left ji) e.symm).elim
    rw [Function.update_of_ne ji,Function.update_of_ne ki]
    exact h.1 (hj.resolve_left ji) (hk.resolve_left ki)
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa using wish
    by_cases e : j = i
    · simpa [e] using wish
    simpa [e] using h.2 j hj
