import Arche.Lessons.Next.N8Truth.Enlarged

/-!
# A name for everybody and an answer to every question

Certificate for `logic.truth.witnesses.proof`. Step 1 is `Renaming.derives_drop` and
`Enlarged.consistent_lift`; steps 2, 3 and 4 are here.
-/

namespace Arche.Lessons.Next.N8Truth.Witnesses

open Arche.Lessons.First.W1Sentences Syntax Semantics Rules Lists Renaming Enlarged
open scoped Classical

universe u v

variable {L : Language.{u, v}}

/-- The sentence `∃ x φ → φ[c/x]`. -/
def naming (x : ℕ) (φ : Formula L) (c : L.Fn 0) : Formula L :=
  (Formula.ex x φ).imp (φ.subst x (const c))

/-- Property (a): for every formula `φ` and every variable `x` such that no other variable is free in
`φ`, there is a constant `c` with `T ⊢ ∃ x φ → φ[c/x]`. -/
def HasNames (T : Set (Formula L)) : Prop :=
  ∀ (φ : Formula L) (x : ℕ), φ.free ⊆ {x} → ∃ c : L.Fn 0, Derives T (naming x φ c)

/-- Property (b): for every sentence `φ`, `φ ∈ T` or `¬ φ ∈ T`. -/
def Decides (T : Set (Formula L)) : Prop := ∀ φ, IsSentence φ → φ ∈ T ∨ φ.not ∈ T

/-! ### Step 2 -/

theorem isSentence_ex {x : ℕ} {φ : Formula L} (hφ : φ.free ⊆ {x}) : IsSentence (.ex x φ) :=
  Set.sdiff_eq_empty.2 hφ

theorem isSentence_naming {x : ℕ} {φ : Formula L} (hφ : φ.free ⊆ {x}) (c : L.Fn 0) :
    IsSentence (naming x φ c) := by
  change (Formula.ex x φ).free ∪ (φ.subst x (const c)).free = ∅
  rw [show (Formula.ex x φ).free = ∅ from isSentence_ex hφ,
    show (φ.subst x (const c)).free = ∅ from isSentence_subst hφ (const_vars c), Set.union_empty]

/-- From `¬ (α → β)` one gets `α`. -/
theorem left_of_not_imp (α β : Formula L) : Derivable {(α.imp β).not} α := by
  have h1 : Derivable {α, α.not, (α.imp β).not} β :=
    .contradiction (.imp_elim (φ := α) (.assumption (by simp [Formula.not]))
      (.assumption (by simp)))
  exact .contradiction (.imp_elim (φ := α.imp β) (.assumption (by simp [Formula.not]))
    (.imp_intro h1))

/-- From `¬ (α → β)` one gets `¬ β`. -/
theorem right_of_not_imp (α β : Formula L) : Derivable {(α.imp β).not} β.not :=
  .imp_intro (.imp_elim (φ := α.imp β) (.assumption (by simp [Formula.not]))
    (.imp_intro (.assumption (by simp))))

/-- After `y` has been put for `x`, the variable `x` is free for `y`. -/
theorem freeFor_back {x y : ℕ} {φ : Formula L} (hy : y ∉ occurs φ) :
    (φ.subst x (.var y)).FreeFor y (.var x) := by
  induction φ with
  | bot | eq _ _ | rel _ _ => trivial
  | and _ _ h k | or _ _ h k | imp _ _ h k =>
    exact ⟨h fun h' => hy (Or.inl h'), k fun h' => hy (Or.inr h')⟩
  | all z φ h | ex z φ h =>
    by_cases e : z = x
    · simp only [Formula.subst, e, ite_true]
      exact fun h' => absurd (free_subset_occurs _ h'.1) fun h'' => hy (Or.inr h'')
    · simp only [Formula.subst, e, ite_false]
      exact fun _ => ⟨e, h fun h' => hy (Or.inr h')⟩

/-- **Step 2.** A new name for one formula does not make a consistent set contradictory. -/
theorem consistent_naming {S : Set (Formula L)} (hS : Sentences S) (hc : Consistent S) {x : ℕ}
    {φ : Formula L} (hφ : φ.free ⊆ {x}) {c : L.Fn 0} (hcS : ∀ γ ∈ S, ⟨0, c⟩ ∉ symbols γ)
    (hcφ : ⟨0, c⟩ ∉ symbols φ) : Consistent (insert (naming x φ c) S) := by
  intro h
  -- otherwise `S ⊢ ¬ (∃ x φ → φ[c/x])`, and so `S ⊢ ∃ x φ` and `S ⊢ ¬ φ[c/x]`
  have h0 : Derives S (naming x φ c).not := derives_imp (isSentence_naming hφ c) h
  have h1 : Derives S (.ex x φ) :=
    derives_cut hS (left_of_not_imp _ _) fun γ hγ => Finset.mem_singleton.1 hγ ▸ h0
  have h2 : Derives S (φ.subst x (const c)).not :=
    derives_cut hS (right_of_not_imp _ _) fun γ hγ => Finset.mem_singleton.1 hγ ▸ h0
  -- by step 1 `S ⊢ ¬ φ[y/x]`
  obtain ⟨F, hF, h3⟩ := derives_drop hcS h2
  obtain ⟨y, hy⟩ := ((hF.union (finite_occurs φ)).insert x).exists_notMem
  have hxy : x ≠ y := fun e => hy (Or.inl e.symm)
  have hyφ : y ∉ occurs φ := fun h' => hy (Or.inr (Or.inr h'))
  have h4 : Derives S (φ.subst x (.var y)).not := by
    have h5 := h3 y fun h' => hy (Or.inr (Or.inl h'))
    have e : (drop c).formula y (φ.subst x (const c)).not = (φ.subst x (.var y)).not := by
      change ((drop c).formula y (φ.subst x (const c))).imp .bot = _
      rw [change_subst hxy, drop_formula y hcφ, drop_const]
      rfl
    rwa [e] at h5
  -- `S ⊢ ∀ y ¬ φ[y/x]`, since `y` is free in no sentence of `S`
  have h5 : Derives S (.all y (φ.subst x (.var y)).not) := by
    obtain ⟨Γ, k1, k2⟩ := h4
    refine ⟨Γ, k1, .all_intro (fun γ hγ => ?_) k2⟩
    rw [show γ.free = ∅ from hS γ (k1 hγ)]
    exact Set.notMem_empty y
  -- inserting `x` for `y` gives `¬ φ`, and with `φ` one gets `⊥`
  let Γ : Finset (Formula L) := {.all y (φ.subst x (.var y)).not, .ex x φ}
  have h6 : Derivable (insert φ Γ) φ.not := by
    have k : Derivable (insert φ Γ) (.all y (φ.subst x (.var y)).not) := .assumption (by simp [Γ])
    have k' := Derivable.all_elim (φ := (φ.subst x (.var y)).not) (t := .var x)
      ⟨freeFor_back hyφ, trivial⟩ k
    have e : (φ.subst x (.var y)).not.subst y (.var x) = φ.not :=
      congrArg (Formula.imp · .bot) (subst_back hyφ)
    rwa [e] at k'
  have h7 : Derivable (insert φ Γ) .bot := .imp_elim h6 (.assumption (by simp))
  -- the second rule for *some*
  have hx : ∀ γ ∈ Γ, x ∉ γ.free := by
    intro γ hγ hxγ
    rcases (by simpa [Γ] using hγ : γ = _ ∨ γ = _) with rfl | rfl
    · rcases hxγ.1 with h' | h'
      · rcases free_subst x _ φ h' with h'' | h''
        · exact h''.2 rfl
        · exact hxy h''
      · exact h'
    · exact hxγ.2 rfl
  have h8 : Derivable Γ .bot := .ex_elim hx (Set.notMem_empty x) (.assumption (by simp [Γ])) h7
  refine hc (derives_cut hS h8 fun γ hγ => ?_)
  rcases (by simpa [Γ] using hγ : γ = _ ∨ γ = _) with rfl | rfl
  · exact h5
  · exact h1

/-! ### Unions of longer and longer sets -/

/-- A derivation of `⊥` uses only finitely many sentences, and these lie together in one of the sets. -/
theorem consistent_iUnion {S : ℕ → Set (Formula L)} (hm : Monotone S) (h : ∀ n, Consistent (S n)) :
    Consistent (⋃ n, S n) := by
  rintro ⟨Γ, h1, h2⟩
  have h3 : ∃ n, (Γ : Set (Formula L)) ⊆ S n := by
    clear h2
    induction Γ using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert γ Γ _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at h1
      obtain ⟨n, hn⟩ := ih h1.2
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h1.1
      refine ⟨max n k, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hm (le_max_right n k) hk, hn.trans (hm (le_max_left n k))⟩
  obtain ⟨n, hn⟩ := h3
  exact h n ⟨Γ, hn, h2⟩

/-! ### Step 3 -/

/-- A pair of a variable `x` and a formula of the larger language in which at most `x` is free. -/
abbrev Pair (L : Language.{u, v}) := {p : ℕ × Formula (larger L) // p.2.free ⊆ {p.1}}

/-- The number of the first new constant that occurs neither in `φ` nor in a member of `A`. -/
noncomputable def firstNew (A : Finset (Formula (larger L))) (φ : Formula (larger L)) : ℕ :=
  sInf {n | ⟨0, new n⟩ ∉ symbols φ ∧ ∀ α ∈ A, ⟨0, new n⟩ ∉ symbols α}

/-- There is one, since these are finitely many formulas. -/
theorem firstNew_spec (A : Finset (Formula (larger L))) (φ : Formula (larger L)) :
    ⟨0, new (firstNew A φ)⟩ ∉ symbols φ ∧ ∀ α ∈ A, ⟨0, new (firstNew A φ)⟩ ∉ symbols α := by
  refine Nat.sInf_mem (s := {n | ⟨0, new n⟩ ∉ symbols φ ∧ ∀ α ∈ A, ⟨0, new n⟩ ∉ symbols α}) ?_
  have hfin : (symbols φ ∪ ⋃ α ∈ A, symbols α).Finite :=
    (finite_symbols φ).union (A.finite_toSet.biUnion fun α _ => finite_symbols α)
  have hinj : Function.Injective fun n : ℕ => (⟨0, new n⟩ : Σ k, (larger L).Fn k) := by
    intro m n h
    exact new_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  obtain ⟨n, hn⟩ := (hfin.preimage hinj.injOn).exists_notMem
  exact ⟨n, fun h => hn (Or.inl h), fun α hα h => hn (Or.inr (Set.mem_biUnion hα h))⟩

/-- The sentences added before the pair with number `n` is treated. -/
noncomputable def added (e : ℕ → Pair L) : ℕ → Finset (Formula (larger L))
  | 0 => ∅
  | n + 1 => insert (naming (e n).1.1 (e n).1.2 (new (firstNew (added e n) (e n).1.2))) (added e n)

/-- The set reached before the pair with number `n` is treated. -/
noncomputable def reached (T : Set (Formula L)) (e : ℕ → Pair L) (n : ℕ) : Set (Formula (larger L)) :=
  lift '' T ∪ added e n

theorem reached_succ (T : Set (Formula L)) (e : ℕ → Pair L) (n : ℕ) : reached T e (n + 1) =
    insert (naming (e n).1.1 (e n).1.2 (new (firstNew (added e n) (e n).1.2))) (reached T e n) := by
  simp only [reached, added, Finset.coe_insert, Set.union_insert]

theorem reached_spec {T : Set (Formula L)} (hT : Sentences T) (hc : Consistent T) (e : ℕ → Pair L)
    (n : ℕ) : Sentences (reached T e n) ∧ Consistent (reached T e n) := by
  induction n with
  | zero =>
    have h0 : reached T e 0 = lift '' T := by simp [reached, added]
    rw [h0]
    exact ⟨sentences_lift hT, consistent_lift hc⟩
  | succ n ih =>
    rw [reached_succ]
    obtain ⟨h1, h2⟩ := firstNew_spec (added e n) (e n).1.2
    refine ⟨sentences_insert ih.1 (isSentence_naming (e n).2 _),
      consistent_naming ih.1 ih.2 (e n).2 ?_ h1⟩
    rintro γ (⟨φ, -, rfl⟩ | hγ)
    · exact symbols_lift _ φ
    · exact h2 γ hγ

/-- **Step 3.** There is a consistent set `T' ⊇ T` with (a). -/
theorem exists_names (hL : CountableLanguage L) {T : Set (Formula L)} (hT : Sentences T)
    (hc : Consistent T) : ∃ T' : Set (Formula (larger L)),
      lift '' T ⊆ T' ∧ Sentences T' ∧ Consistent T' ∧ HasNames T' := by
  have := countable_formula (countable_larger hL)
  have : Nonempty (Pair L) := ⟨⟨(0, .bot), Set.empty_subset _⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Pair L)
  have hm : Monotone (reached T e) :=
    monotone_nat_of_le_succ fun n => by rw [reached_succ]; exact Set.subset_insert _ _
  refine ⟨⋃ n, reached T e n, ?_, ?_, consistent_iUnion hm fun n => (reached_spec hT hc e n).2, ?_⟩
  · exact Set.subset_union_left.trans (Set.subset_iUnion (reached T e) 0)
  · intro φ hφ
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hφ
    exact (reached_spec hT hc e n).1 φ hn
  · intro φ x hφ
    obtain ⟨n, hn⟩ := he ⟨(x, φ), hφ⟩
    refine ⟨new (firstNew (added e n) φ), derives_mem (Set.mem_iUnion.2 ⟨n + 1, ?_⟩)⟩
    rw [reached_succ, hn]
    exact Set.mem_insert _ _

/-! ### Step 4 -/

/-- Go through the list `e` of the sentences: add `φ` if the set remains consistent, and else `¬ φ`. -/
noncomputable def answered (S : Set (Formula L)) (e : ℕ → {φ : Formula L // IsSentence φ}) :
    ℕ → Set (Formula L)
  | 0 => S
  | n + 1 => if Consistent (insert (e n).1 (answered S e n)) then insert (e n).1 (answered S e n)
      else insert (e n).1.not (answered S e n)

/-- If `φ` cannot be added, then `S ⊢ ¬ φ`, and `¬ φ` can be added. -/
theorem consistent_not {S : Set (Formula L)} (hS : Sentences S) (hc : Consistent S) {φ : Formula L}
    (hφ : IsSentence φ) (h : ¬ Consistent (insert φ S)) : Consistent (insert φ.not S) := by
  have h1 : Derives S φ.not := derives_imp hφ (not_not.1 h)
  exact fun k => hc (derives_mp hS (derives_imp (isSentence_not hφ) k) h1)

theorem answered_spec {S : Set (Formula L)} (hS : Sentences S) (hc : Consistent S)
    (e : ℕ → {φ : Formula L // IsSentence φ}) (n : ℕ) :
    Sentences (answered S e n) ∧ Consistent (answered S e n) := by
  induction n with
  | zero => exact ⟨hS, hc⟩
  | succ n ih =>
    unfold answered
    split_ifs with h
    · exact ⟨sentences_insert ih.1 (e n).2, h⟩
    · exact ⟨sentences_insert ih.1 (isSentence_not (e n).2), consistent_not ih.1 ih.2 (e n).2 h⟩

/-- **Step 4.** A consistent set of sentences lies in one with (b). -/
theorem exists_answers (hL : CountableLanguage L) {S : Set (Formula L)} (hS : Sentences S)
    (hc : Consistent S) : ∃ T : Set (Formula L), S ⊆ T ∧ Sentences T ∧ Consistent T ∧ Decides T := by
  have := countable_formula hL
  have : Nonempty {φ : Formula L // IsSentence φ} := ⟨⟨.bot, rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {φ : Formula L // IsSentence φ}
  have hm : Monotone (answered S e) := by
    refine monotone_nat_of_le_succ fun n => ?_
    conv_rhs => unfold answered
    split_ifs <;> exact Set.subset_insert _ _
  refine ⟨⋃ n, answered S e n, Set.subset_iUnion (answered S e) 0, ?_,
    consistent_iUnion hm fun n => (answered_spec hS hc e n).2, ?_⟩
  · intro φ hφ
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hφ
    exact (answered_spec hS hc e n).1 φ hn
  · intro φ hφ
    obtain ⟨n, hn⟩ := he ⟨φ, hφ⟩
    have h1 : φ ∈ answered S e (n + 1) ∨ φ.not ∈ answered S e (n + 1) := by
      unfold answered
      rw [hn]
      split_ifs
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inr (Set.mem_insert _ _)
    exact h1.imp (fun h => Set.mem_iUnion.2 ⟨_, h⟩) fun h => Set.mem_iUnion.2 ⟨_, h⟩

/-- Certifies `logic.truth.witnesses.proof`. Let `T` be a consistent set of sentences of a countable
language, and add the constants `c₀, c₁, …`. In the larger language there is a consistent set `T* ⊇ T` of
sentences with (a) and (b). `lift '' T` is `T`, read in the larger language. -/
theorem witnesses (hL : CountableLanguage L) (T : Set (Formula L)) (hT : Sentences T)
    (hc : Consistent T) : ∃ T' : Set (Formula (larger L)),
      lift '' T ⊆ T' ∧ Sentences T' ∧ Consistent T' ∧
      (∀ (φ : Formula (larger L)) (x : ℕ), φ.free ⊆ {x} →
        ∃ c : (larger L).Fn 0, Derives T' ((Formula.ex x φ).imp (φ.subst x (const c)))) ∧
      ∀ φ : Formula (larger L), IsSentence φ → φ ∈ T' ∨ φ.not ∈ T' := by
  obtain ⟨T', h1, h2, h3, h4⟩ := exists_names hL hT hc
  obtain ⟨T'', k1, k2, k3, k4⟩ := exists_answers (countable_larger hL) h2 h3
  refine ⟨T'', h1.trans k1, k2, k3, fun φ x hφ => ?_, k4⟩
  obtain ⟨c, hc⟩ := h4 φ x hφ
  exact ⟨c, derives_mono k1 hc⟩

end Arche.Lessons.Next.N8Truth.Witnesses
