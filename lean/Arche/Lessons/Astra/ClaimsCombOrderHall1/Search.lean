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
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows _,h⟩)))
  by_contra h
  have le := (aux M.card).resolve_left h
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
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

omit [DecidableEq B] in
lemma hole {v : Finset A} {i : A} {g : A → B} (trail : Trail N M f r v i g)
    (good : Good N M f) (hr : r ∉ M) :
    i ∈ v ∧ i ∈ insert r M ∧ (∀ j ∉ v, g j = f j) ∧
    Good N ((insert r M).erase i) g ∧
      ∀ j ∈ (insert r M).erase i, g j ∈ M.image f := by
  induction trail with
  | start =>
    rw [erase_insert hr]
    exact ⟨mem_singleton_self _,mem_insert_self _ _,fun _ _ => rfl,good,
      fun _ h => mem_image_of_mem f h⟩
  | @step v i j g tr jm jv wish ih =>
    obtain ⟨iv,it,out,hg,used⟩ := ih
    have ne : j ≠ i := fun e => jv (e.symm ▸ iv)
    let T := insert r M
    have jt : j ∈ T.erase i := mem_erase.mpr ⟨ne,mem_insert_of_mem jm⟩
    have rest : Good N ((T.erase i).erase j) g :=
      ⟨hg.1.mono (by simp [T]),fun k hk => hg.2 k (mem_erase.mp hk).2⟩
    have free : ∀ k ∈ (T.erase i).erase j, f j ≠ g k := by
      intro k hk he
      have e : g j = g k := (out _ jv).trans he
      exact (mem_erase.mp hk).1 (hg.1 jt (mem_erase.mp hk).2 e).symm
    have valid := add rest wish free
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ne.symm,it⟩ : i ∈ T.erase j)] at valid
    refine ⟨mem_insert_self _ _,mem_insert_of_mem jm,?_,valid,?_⟩
    · intro k hk
      have kv : k ∉ v := fun h => hk (mem_insert_of_mem h)
      rw [Function.update_of_ne (show k ≠ i from fun e => kv (e.symm ▸ iv)),out k kv]
    · intro k hk
      by_cases ki : k = i
      · subst k
        rw [Function.update_self]
        exact mem_image_of_mem _ jm
      rw [Function.update_of_ne ki]
      exact used k (mem_erase.mpr ⟨ki,(mem_erase.mp hk).2⟩)

def Found (N : A → Finset B) (M : Finset A) (f : A → B) (r : A) :=
  ∃ i ∈ asked N M f r M.card, ∃ b ∈ N i, b ∉ M.image f

/-- A successful search ends by giving the free candidate to the last owner. -/
def Augment (N : A → Finset B) (M : Finset A) (f : A → B) (r : A) (g : A → B) :=
  r ∉ M ∧ ∃ i ∈ asked N M f r M.card, ∃ b ∈ N i, b ∉ M.image f ∧
    ∃ v h, Trail N M f r v i h ∧ g = Function.update h i b

lemma success (hr : r ∉ M) (h : Found N M f r) : ∃ g, Augment N M f r g := by
  obtain ⟨i,hi,b,hb,free⟩ := h
  obtain ⟨v,_,g,hg⟩ := reached _ _ hi
  exact ⟨_,hr,i,hi,b,hb,free,v,g,hg,rfl⟩

lemma valid {g : A → B} (step : Augment N M f r g) (hf : Good N M f) :
    Good N (insert r M) g ∧ (insert r M).card = M.card+1 := by
  obtain ⟨hr,i,_,b,hb,free,v,h,tr,rfl⟩ := step
  obtain ⟨_,hi,_,good,used⟩ := hole tr hf hr
  have next := add good hb (fun k hk e => free (e.symm ▸ used k hk))
  rw [insert_erase hi] at next
  exact ⟨next,card_insert_of_notMem hr⟩

lemma failure (hr : r ∉ M) (h : ¬ Found N M f r) :
    let S := asked N M f r M.card
    S.biUnion N ⊆ (S.erase r).image f ∧ (S.biUnion N).card < S.card := by
  let S := asked N M f r M.card
  have sub : S.biUnion N ⊆ (S.erase r).image f := by
    intro b hb
    obtain ⟨i,hi,wish⟩ := mem_biUnion.mp hb
    have used : b ∈ M.image f := by
      by_contra free
      exact h ⟨i,hi,b,wish,free⟩
    obtain ⟨j,jm,rfl⟩ := mem_image.mp used
    have js : j ∈ asked N M f r (M.card+1) :=
      mem_union.mpr (Or.inr (mem_filter.mpr ⟨jm,hb⟩))
    rw [stable] at js
    exact mem_image_of_mem f (mem_erase.mpr ⟨fun eq => hr (eq ▸ jm),js⟩)
  exact ⟨sub,lt_of_le_of_lt ((card_le_card sub).trans card_image_le)
    (card_erase_lt_of_mem (root _))⟩
