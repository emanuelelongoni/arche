import Arche.Lessons.Next.N8Truth.Lists

/-!
# Replacing constants by a variable in a derivation

Auxiliary file for `logic.truth.witnesses.proof`, step 1, and for the files that work with `T ⊢ φ`.

*The plan.* Variables keep their names, so a derivation may use a letter as the variable of a rule and
as a bound variable, and the new variable `y` must avoid all of them. A derivation is a proposition, so
"the letters of the derivation" is not a set that can be formed. Instead `derivable_replace` gives a
finite set `F` of letters, built along the derivation, such that every `y` outside `F` will do. For
such a `y` the conditions on free variables and on "free for" are kept by every rule.

One operation covers the two uses. A `Change L₁ L₂` says what becomes of each symbol of `L₁`: a symbol of
`L₂`, or "to be replaced by the variable". `drop c` replaces the one constant `c` within one language.
-/

namespace Arche.Lessons.Next.N8Truth.Renaming

open Arche.Lessons.First.W1Sentences Syntax Semantics Rules Lists
open scoped Classical

universe u v u' v' w

variable {L : Language.{u, v}} {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}

/-! ### Rules for `T ⊢ φ` -/

/-- Sentences may be added to the assumptions of a derivation. For formulas with free variables this
needs a change of letters, and it is not used here. -/
theorem weaken {Γ : Finset (Formula L)} {φ : Formula L} (h : Derivable Γ φ) (Δ : Finset (Formula L))
    (hΔ : ∀ δ ∈ Δ, IsSentence δ) : Derivable (Γ ∪ Δ) φ := by
  have side : ∀ {Γ : Finset (Formula L)} {x : ℕ}, (∀ γ ∈ Γ, x ∉ γ.free) →
      ∀ γ ∈ Γ ∪ Δ, x ∉ γ.free := by
    intro Γ x h γ hγ
    rcases Finset.mem_union.1 hγ with h1 | h1
    · exact h γ h1
    · rw [show γ.free = ∅ from hΔ γ h1]
      exact Set.notMem_empty x
  induction h with
  | assumption h => exact .assumption (Finset.mem_union_left _ h)
  | and_intro _ _ h k => exact .and_intro h k
  | and_left _ h => exact .and_left h
  | and_right _ h => exact .and_right h
  | or_left _ h => exact .or_left h
  | or_right _ h => exact .or_right h
  | cases _ _ _ h h₁ h₂ =>
    rw [Finset.insert_union] at h₁ h₂
    exact .cases h h₁ h₂
  | imp_intro _ h => rw [Finset.insert_union] at h; exact .imp_intro h
  | imp_elim _ _ h k => exact .imp_elim h k
  | contradiction _ h => rw [Finset.insert_union] at h; exact .contradiction h
  | all_intro hx _ h => exact .all_intro (side hx) h
  | all_elim ht _ h => exact .all_elim ht h
  | ex_intro ht _ h => exact .ex_intro ht h
  | ex_elim hx hχ _ _ h k => rw [Finset.insert_union] at k; exact .ex_elim (side hx) hχ h k
  | eq_refl => exact .eq_refl
  | eq_elim hs ht _ _ h k => exact .eq_elim hs ht h k

theorem weaken_subset {Γ Δ : Finset (Formula L)} {φ : Formula L} (h : Derivable Γ φ) (hs : Γ ⊆ Δ)
    (hΔ : ∀ δ ∈ Δ, IsSentence δ) : Derivable Δ φ := by
  have := weaken h Δ hΔ
  rwa [Finset.union_eq_right.2 hs] at this

section
variable {T T' : Set (Formula L)} {φ ψ σ : Formula L}

theorem derives_mono (hT : T ⊆ T') (h : Derives T φ) : Derives T' φ :=
  let ⟨Γ, h1, h2⟩ := h
  ⟨Γ, h1.trans hT, h2⟩

theorem derives_mem (h : φ ∈ T) : Derives T φ :=
  ⟨{φ}, by simpa using h, .assumption (by simp)⟩

/-- Two derivations from `T` can be brought to the same assumptions. -/
theorem common (hT : Sentences T) (h : Derives T φ) (k : Derives T ψ) :
    ∃ Γ : Finset (Formula L), (Γ : Set (Formula L)) ⊆ T ∧ Derivable Γ φ ∧ Derivable Γ ψ := by
  obtain ⟨Γ, h1, h2⟩ := h
  obtain ⟨Δ, k1, k2⟩ := k
  have hs : ((Γ ∪ Δ : Finset (Formula L)) : Set (Formula L)) ⊆ T := by
    rw [Finset.coe_union]; exact Set.union_subset h1 k1
  have hu : ∀ δ ∈ Γ ∪ Δ, IsSentence δ := fun δ hδ => hT δ (hs hδ)
  exact ⟨_, hs, weaken_subset h2 Finset.subset_union_left hu,
    weaken_subset k2 Finset.subset_union_right hu⟩

theorem derives_mp (hT : Sentences T) (h : Derives T (φ.imp ψ)) (k : Derives T φ) : Derives T ψ :=
  let ⟨Γ, h1, h2, h3⟩ := common hT h k
  ⟨Γ, h1, .imp_elim h2 h3⟩

/-- What is derivable from finitely many formulas that are derivable from `T` is derivable from `T`. -/
theorem derives_cut (hT : Sentences T) {Γ : Finset (Formula L)} (h : Derivable Γ φ)
    (hΓ : ∀ γ ∈ Γ, Derives T γ) : Derives T φ := by
  induction Γ using Finset.induction_on generalizing φ with
  | empty => exact ⟨∅, by simp, h⟩
  | insert γ Γ _ ih =>
    exact derives_mp hT (ih (.imp_intro h) fun δ hδ => hΓ δ (Finset.mem_insert_of_mem hδ))
      (hΓ γ (Finset.mem_insert_self γ Γ))

/-- A derivation from `T` and one more sentence `σ` can be brought to assumptions `σ, Γ` with
`Γ ⊆ T`. -/
theorem split (hσ : IsSentence σ) (h : Derives (insert σ T) φ) :
    ∃ Γ : Finset (Formula L), (Γ : Set (Formula L)) ⊆ T ∧ Derivable (insert σ Γ) φ := by
  obtain ⟨Γ, h1, h2⟩ := h
  refine ⟨Γ.erase σ, fun γ hγ => ?_, ?_⟩
  · have h3 := Finset.mem_erase.1 (Finset.mem_coe.1 hγ)
    exact (h1 h3.2).resolve_left h3.1
  · have h4 := weaken h2 {σ} (by simpa using hσ)
    have e : insert σ (Γ.erase σ) = Γ ∪ {σ} := by
      ext γ
      by_cases hg : γ = σ <;> simp [hg]
    rwa [e]

theorem derives_imp (hσ : IsSentence σ) (h : Derives (insert σ T) φ) : Derives T (σ.imp φ) :=
  let ⟨Γ, h1, h2⟩ := split hσ h
  ⟨Γ, h1, .imp_intro h2⟩

theorem isSentence_not (h : IsSentence φ) : IsSentence φ.not := by
  change φ.free ∪ ∅ = ∅
  rw [Set.union_empty]; exact h

/-- The rule of contradiction for `T`. -/
theorem derives_of_not (hφ : IsSentence φ) (h : Derives (insert φ.not T) .bot) : Derives T φ :=
  let ⟨Γ, h1, h2⟩ := split (isSentence_not hφ) h
  ⟨Γ, h1, .contradiction h2⟩

theorem sentences_insert (hT : Sentences T) (hσ : IsSentence σ) : Sentences (insert σ T) := by
  rintro φ (rfl | h)
  · exact hσ
  · exact hT φ h

end

/-! ### A variable in place of itself and back -/

theorem term_subst_self (x : ℕ) (s : Term L) : Term.subst x (.var x) s = s := by
  induction s with
  | var y => by_cases e : y = x <;> simp [Term.subst, e]
  | app f s ih => simp only [Term.subst]; exact congrArg _ (funext ih)

theorem subst_self (x : ℕ) (φ : Formula L) : φ.subst x (.var x) = φ := by
  induction φ with
  | bot => rfl
  | eq r s => simp only [Formula.subst, term_subst_self]
  | rel R s => simp only [Formula.subst, term_subst_self]
  | and _ _ h k | or _ _ h k | imp _ _ h k => simp only [Formula.subst, h, k]
  | all y _ h | ex y _ h => simp only [Formula.subst, h, ite_self]

theorem freeFor_self (x : ℕ) (φ : Formula L) : φ.FreeFor x (.var x) := by
  induction φ with
  | bot | eq _ _ | rel _ _ => trivial
  | and _ _ h k | or _ _ h k | imp _ _ h k => exact ⟨h, k⟩
  | all y _ h | ex y _ h => exact fun hx => ⟨fun e => hx.2 (show x = y from (show y = x from e).symm), h⟩

theorem term_subst_back {x y : ℕ} {s : Term L} (hy : y ∉ s.vars) :
    Term.subst y (.var x) (Term.subst x (.var y) s) = s := by
  induction s with
  | var z =>
    have e : z ≠ y := fun e => hy e.symm
    by_cases h : z = x
    · simp [Term.subst, h]
    · simp [Term.subst, h, e]
  | app f s ih =>
    simp only [Term.subst]
    exact congrArg _ (funext fun i => ih i fun h => hy ⟨i, h⟩)

/-- Inserting `x` for `y` in `φ[y/x]` gives `φ`, if `y` does not occur in `φ`. -/
theorem subst_back {x y : ℕ} {φ : Formula L} (hy : y ∉ occurs φ) :
    (φ.subst x (.var y)).subst y (.var x) = φ := by
  induction φ with
  | bot => rfl
  | eq r s =>
    simp only [Formula.subst, term_subst_back fun h => hy (Or.inl h),
      term_subst_back fun h => hy (Or.inr h)]
  | rel R s =>
    simp only [Formula.subst]
    exact congrArg _ (funext fun i => term_subst_back fun h => hy ⟨i, h⟩)
  | and _ _ h k | or _ _ h k | imp _ _ h k =>
    simp only [Formula.subst, h fun h' => hy (Or.inl h'), k fun h' => hy (Or.inr h')]
  | all z φ h | ex z φ h =>
    have e : z ≠ y := fun e => hy (Or.inl e.symm)
    by_cases hz : z = x
    · simp only [Formula.subst, hz, ite_true]
      split_ifs
      · rfl
      · rw [subst_of_not_free fun h' => hy (Or.inr (free_subset_occurs _ h'))]
    · simp only [Formula.subst, hz, e, ite_false, h fun h' => hy (Or.inr h')]

theorem term_free_subst {x : ℕ} {t s : Term L} :
    (Term.subst x t s).vars ⊆ (s.vars \ {x}) ∪ t.vars := by
  induction s with
  | var y =>
    by_cases e : y = x
    · simp [Term.subst, e]
    · simp only [Term.subst, e, ite_false]
      rintro z rfl
      exact Or.inl ⟨rfl, e⟩
  | app f s ih =>
    rintro z ⟨i, hi⟩
    exact (ih i hi).imp_left fun h => ⟨⟨i, h.1⟩, h.2⟩

/-- The free variables of `φ[t/x]`. -/
theorem free_subst (x : ℕ) (t : Term L) (φ : Formula L) :
    (φ.subst x t).free ⊆ (φ.free \ {x}) ∪ t.vars := by
  induction φ with
  | bot => exact Set.empty_subset _
  | eq r s =>
    rintro z (h | h)
    · exact (term_free_subst h).imp_left fun h => ⟨Or.inl h.1, h.2⟩
    · exact (term_free_subst h).imp_left fun h => ⟨Or.inr h.1, h.2⟩
  | rel R s =>
    rintro z ⟨i, hi⟩
    exact (term_free_subst hi).imp_left fun h => ⟨⟨i, h.1⟩, h.2⟩
  | and _ _ h k | or _ _ h k | imp _ _ h k =>
    rintro z (h' | h')
    · exact (h h').imp_left fun h => ⟨Or.inl h.1, h.2⟩
    · exact (k h').imp_left fun h => ⟨Or.inr h.1, h.2⟩
  | all y φ h | ex y φ h =>
    by_cases e : y = x
    · subst e
      simp only [Formula.subst, ite_true]
      exact fun z hz => Or.inl ⟨hz, hz.2⟩
    · simp only [Formula.subst, e, ite_false]
      rintro z ⟨hz, hzy⟩
      exact (h hz).imp_left fun h => ⟨⟨h.1, hzy⟩, h.2⟩

/-- If at most `x` is free in `φ` and `t` is closed, then `φ[t/x]` is a sentence. -/
theorem isSentence_subst {x : ℕ} {t : Term L} {φ : Formula L} (hφ : φ.free ⊆ {x})
    (ht : t.vars = ∅) : IsSentence (φ.subst x t) := by
  refine Set.eq_empty_of_subset_empty fun z hz => ?_
  rcases free_subst x t φ hz with h | h
  · exact h.2 (hφ h.1)
  · exact ht ▸ h

/-- A closed term is free for every variable. -/
theorem freeFor_closed {t : Term L} (ht : t.vars = ∅) (x : ℕ) (φ : Formula L) : φ.FreeFor x t :=
  freeFor_of_quantified x fun y _ h => by simp [ht] at h

/-! ### Changing the symbols of a derivation -/

/-- What becomes of each symbol; `none` means that terms which begin with it are replaced by the variable. -/
structure Change (L₁ : Language.{u, v}) (L₂ : Language.{u', v'}) where
  fn : ∀ k, L₁.Fn k → Option (L₂.Fn k)
  rel : ∀ k, L₁.Rel k → L₂.Rel k

variable (r : Change L₁ L₂) (y : ℕ)

def Change.term : Term L₁ → Term L₂
  | .var x => .var x
  | .app (k := k) f t => match r.fn k f with
    | some g => .app g fun i => Change.term (t i)
    | none => .var y

def Change.formula : Formula L₁ → Formula L₂
  | .bot => .bot
  | .eq s t => .eq (r.term y s) (r.term y t)
  | .rel R t => .rel (r.rel _ R) fun i => r.term y (t i)
  | .and φ ψ => .and (Change.formula φ) (Change.formula ψ)
  | .or φ ψ => .or (Change.formula φ) (Change.formula ψ)
  | .imp φ ψ => .imp (Change.formula φ) (Change.formula ψ)
  | .all x φ => .all x (Change.formula φ)
  | .ex x φ => .ex x (Change.formula φ)

variable {r y}

/-- No variable but `y` is new in a term. -/
theorem vars_change {t : Term L₁} {z : ℕ} (hz : z ≠ y) (h : z ∈ (r.term y t).vars) : z ∈ t.vars := by
  induction t with
  | var x => exact h
  | app f t ih =>
    unfold Change.term at h
    split at h
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, ih i hi⟩
    · exact absurd h hz

/-- No variable but `y` becomes free. -/
theorem free_change {φ : Formula L₁} {z : ℕ} (hz : z ≠ y) (h : z ∈ (r.formula y φ).free) :
    z ∈ φ.free := by
  induction φ with
  | bot => exact h
  | eq s t => exact h.imp (vars_change hz) (vars_change hz)
  | rel R t => obtain ⟨i, hi⟩ := h; exact ⟨i, vars_change hz hi⟩
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ => exact h.imp h₁ h₂
  | all x _ ih | ex x _ ih => exact ⟨ih h.1, h.2⟩

theorem term_change_subst {x : ℕ} (hx : x ≠ y) (t s : Term L₁) :
    r.term y (Term.subst x t s) = Term.subst x (r.term y t) (r.term y s) := by
  induction s with
  | var z => by_cases e : z = x <;> simp [Term.subst, Change.term, e]
  | app f s ih =>
    simp only [Term.subst, Change.term]
    split
    · simp only [Term.subst]
      exact congrArg _ (funext ih)
    · simp [Term.subst, hx.symm]

/-- Replacing symbols and inserting a term for `x ≠ y` can be done in either order. -/
theorem change_subst {x : ℕ} (hx : x ≠ y) (t : Term L₁) (φ : Formula L₁) :
    r.formula y (φ.subst x t) = (r.formula y φ).subst x (r.term y t) := by
  induction φ with
  | bot => rfl
  | eq _ _ => simp only [Formula.subst, Change.formula, term_change_subst hx]
  | rel _ _ => simp only [Formula.subst, Change.formula, term_change_subst hx]
  | and _ _ h k | or _ _ h k | imp _ _ h k => simp only [Formula.subst, Change.formula, h, k]
  | all z _ h | ex z _ h =>
    by_cases e : z = x
    · simp only [Formula.subst, Change.formula, e, ite_true]
    · simp only [Formula.subst, Change.formula, e, ite_false, h]

/-- If `y` stands at no quantifier of `φ`, a term that was free for `x` remains so. -/
theorem change_freeFor {x : ℕ} (hx : x ≠ y) {t : Term L₁} {φ : Formula L₁} (hy : y ∉ quantified φ)
    (h : φ.FreeFor x t) : (r.formula y φ).FreeFor x (r.term y t) := by
  induction φ with
  | bot | eq _ _ | rel _ _ => trivial
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ =>
    exact ⟨h₁ (fun k => hy (Or.inl k)) h.1, h₂ (fun k => hy (Or.inr k)) h.2⟩
  | all z _ ih | ex z _ ih =>
    intro hf
    have h1 := h ⟨free_change hx hf.1, hf.2⟩
    have hz : z ≠ y := fun e => hy (Or.inl e.symm)
    exact ⟨fun k => h1.1 (vars_change hz k), ih (fun k => hy (Or.inr k)) h1.2⟩

variable (r) in
/-- **Step 1 of `logic.truth.witnesses.proof`**, for derivations: outside a finite set of letters every
`y` can be put in the place of the symbols to be removed, in the whole derivation. -/
theorem derivable_replace {Γ : Finset (Formula L₁)} {φ : Formula L₁} (h : Derivable Γ φ) :
    ∃ F : Set ℕ, F.Finite ∧ ∀ y ∉ F, Derivable (Γ.image (r.formula y)) (r.formula y φ) := by
  have side : ∀ {Γ : Finset (Formula L₁)} {x y : ℕ}, x ≠ y → (∀ γ ∈ Γ, x ∉ γ.free) →
      ∀ γ ∈ Γ.image (r.formula y), x ∉ γ.free := by
    intro Γ x y hxy h γ hγ
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hγ
    exact fun k => h δ hδ (free_change hxy k)
  induction h with
  | assumption h => exact ⟨∅, Set.finite_empty, fun y _ => .assumption (Finset.mem_image_of_mem _ h)⟩
  | and_intro _ _ h k =>
    obtain ⟨F, hF, h⟩ := h
    obtain ⟨G, hG, k⟩ := k
    exact ⟨F ∪ G, hF.union hG, fun y hy =>
      .and_intro (h y fun h' => hy (Or.inl h')) (k y fun h' => hy (Or.inr h'))⟩
  | and_left _ h => obtain ⟨F, hF, h⟩ := h; exact ⟨F, hF, fun y hy => .and_left (h y hy)⟩
  | and_right _ h => obtain ⟨F, hF, h⟩ := h; exact ⟨F, hF, fun y hy => .and_right (h y hy)⟩
  | or_left _ h => obtain ⟨F, hF, h⟩ := h; exact ⟨F, hF, fun y hy => .or_left (h y hy)⟩
  | or_right _ h => obtain ⟨F, hF, h⟩ := h; exact ⟨F, hF, fun y hy => .or_right (h y hy)⟩
  | cases _ _ _ h k l =>
    obtain ⟨F, hF, h⟩ := h
    obtain ⟨G, hG, k⟩ := k
    obtain ⟨H, hH, l⟩ := l
    simp only [Finset.image_insert] at k l
    exact ⟨F ∪ G ∪ H, (hF.union hG).union hH, fun y hy =>
      .cases (h y fun h' => hy (Or.inl (Or.inl h'))) (k y fun h' => hy (Or.inl (Or.inr h')))
        (l y fun h' => hy (Or.inr h'))⟩
  | imp_intro _ h =>
    obtain ⟨F, hF, h⟩ := h
    simp only [Finset.image_insert] at h
    exact ⟨F, hF, fun y hy => .imp_intro (h y hy)⟩
  | imp_elim _ _ h k =>
    obtain ⟨F, hF, h⟩ := h
    obtain ⟨G, hG, k⟩ := k
    exact ⟨F ∪ G, hF.union hG, fun y hy =>
      .imp_elim (h y fun h' => hy (Or.inl h')) (k y fun h' => hy (Or.inr h'))⟩
  | contradiction _ h =>
    obtain ⟨F, hF, h⟩ := h
    simp only [Finset.image_insert] at h
    exact ⟨F, hF, fun y hy => .contradiction (h y hy)⟩
  | @all_intro Γ φ x hx _ h =>
    obtain ⟨F, hF, h⟩ := h
    exact ⟨insert x F, hF.insert x, fun y hy =>
      .all_intro (side (fun e => hy (Or.inl e.symm)) hx) (h y fun h' => hy (Or.inr h'))⟩
  | @all_elim Γ φ x t ht _ h =>
    obtain ⟨F, hF, h⟩ := h
    refine ⟨insert x (F ∪ occurs φ), (hF.union (finite_occurs φ)).insert x, fun y hy => ?_⟩
    have hx : x ≠ y := fun e => hy (Or.inl e.symm)
    rw [change_subst hx]
    exact .all_elim (change_freeFor hx (fun h' => hy (Or.inr (Or.inr (quantified_subset_occurs φ h')))) ht)
      (h y fun h' => hy (Or.inr (Or.inl h')))
  | @ex_intro Γ φ x t ht _ h =>
    obtain ⟨F, hF, h⟩ := h
    refine ⟨insert x (F ∪ occurs φ), (hF.union (finite_occurs φ)).insert x, fun y hy => ?_⟩
    have hx : x ≠ y := fun e => hy (Or.inl e.symm)
    have h1 := h y fun h' => hy (Or.inr (Or.inl h'))
    rw [change_subst hx] at h1
    exact .ex_intro
      (change_freeFor hx (fun h' => hy (Or.inr (Or.inr (quantified_subset_occurs φ h')))) ht) h1
  | @ex_elim Γ φ χ x hx hχ _ _ h k =>
    obtain ⟨F, hF, h⟩ := h
    obtain ⟨G, hG, k⟩ := k
    simp only [Finset.image_insert] at k
    refine ⟨insert x (F ∪ G), (hF.union hG).insert x, fun y hy => ?_⟩
    have hxy : x ≠ y := fun e => hy (Or.inl e.symm)
    exact .ex_elim (side hxy hx) (fun h' => hχ (free_change hxy h'))
      (h y fun h' => hy (Or.inr (Or.inl h'))) (k y fun h' => hy (Or.inr (Or.inr h')))
  | eq_refl => exact ⟨∅, Set.finite_empty, fun y _ => .eq_refl⟩
  | @eq_elim Γ φ x s t hs ht _ _ h k =>
    obtain ⟨F, hF, h⟩ := h
    obtain ⟨G, hG, k⟩ := k
    refine ⟨insert x (F ∪ G ∪ occurs φ), ((hF.union hG).union (finite_occurs φ)).insert x,
      fun y hy => ?_⟩
    have hx : x ≠ y := fun e => hy (Or.inl e.symm)
    have hq : y ∉ quantified φ := fun h' => hy (Or.inr (Or.inr (quantified_subset_occurs φ h')))
    have k1 := k y fun h' => hy (Or.inr (Or.inl (Or.inr h')))
    rw [change_subst hx] at k1 ⊢
    exact .eq_elim (change_freeFor hx hq hs) (change_freeFor hx hq ht)
      (h y fun h' => hy (Or.inr (Or.inl (Or.inl h')))) k1

/-! ### One constant -/

/-- The symbols that occur in a term, a constant being a symbol with no places. -/
def termSymbols : Term L → Set (Σ k, L.Fn k)
  | .var _ => ∅
  | .app f t => insert ⟨_, f⟩ {s | ∃ i, s ∈ termSymbols (t i)}

/-- The function symbols that occur in a formula. -/
def symbols : Formula L → Set (Σ k, L.Fn k)
  | .bot => ∅
  | .eq s t => termSymbols s ∪ termSymbols t
  | .rel _ t => {s | ∃ i, s ∈ termSymbols (t i)}
  | .and φ ψ | .or φ ψ | .imp φ ψ => symbols φ ∪ symbols ψ
  | .all _ φ | .ex _ φ => symbols φ

theorem finite_termSymbols (t : Term L) : (termSymbols t).Finite := by
  induction t with
  | var _ => exact Set.finite_empty
  | app f t ih =>
    have h : {s | ∃ i, s ∈ termSymbols (t i)} = ⋃ i, termSymbols (t i) := by ext; simp
    unfold termSymbols
    rw [h]
    exact (Set.finite_iUnion ih).insert _

theorem finite_symbols (φ : Formula L) : (symbols φ).Finite := by
  induction φ with
  | bot => exact Set.finite_empty
  | eq s t => exact (finite_termSymbols s).union (finite_termSymbols t)
  | rel R t =>
    have h : symbols (.rel R t) = ⋃ i, termSymbols (t i) := by ext; simp [symbols]
    rw [h]
    exact Set.finite_iUnion fun i => finite_termSymbols (t i)
  | and _ _ h k | or _ _ h k | imp _ _ h k => exact h.union k
  | all _ _ h | ex _ _ h => exact h

/-- The constant `c` as a term. -/
def const (c : L.Fn 0) : Term L := .app c Fin.elim0

theorem const_vars (c : L.Fn 0) : (const c).vars = ∅ := by
  ext x; simp [const, Term.vars]

/-- A term without variables that begins with a constant is this constant. -/
theorem app_eq_const (c : L.Fn 0) (t : Fin 0 → Term L) : Term.app c t = const c :=
  congrArg _ (Subsingleton.elim _ _)

/-- Replace the constant `c`, and nothing else. -/
noncomputable def drop (c : L.Fn 0) : Change L L where
  fn k f := if (⟨k, f⟩ : Σ k, L.Fn k) = ⟨0, c⟩ then none else some f
  rel _ R := R

theorem drop_const (c : L.Fn 0) (y : ℕ) : (drop c).term y (const c) = .var y := by
  simp [const, Change.term, drop]

theorem drop_term {c : L.Fn 0} (y : ℕ) {t : Term L} (h : ⟨0, c⟩ ∉ termSymbols t) :
    (drop c).term y t = t := by
  induction t with
  | var _ => rfl
  | @app k f t ih =>
    have h1 : (drop c).fn k f = some f := ite_eq_right fun e => h (Or.inl e.symm)
    unfold Change.term
    rw [h1]
    exact congrArg _ (funext fun i => ih i fun h' => h (Or.inr ⟨i, h'⟩))

/-- Where `c` does not occur, nothing is replaced. -/
theorem drop_formula {c : L.Fn 0} (y : ℕ) {φ : Formula L} (h : ⟨0, c⟩ ∉ symbols φ) :
    (drop c).formula y φ = φ := by
  induction φ with
  | bot => rfl
  | eq s t =>
    simp only [Change.formula, drop_term y fun h' => h (Or.inl h'), drop_term y fun h' => h (Or.inr h')]
  | rel R t =>
    simp only [Change.formula]
    exact congrArg _ (funext fun i => drop_term y fun h' => h ⟨i, h'⟩)
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ =>
    simp only [Change.formula, h₁ fun h' => h (Or.inl h'), h₂ fun h' => h (Or.inr h')]
  | all _ _ ih | ex _ _ ih => simp only [Change.formula, ih h]

/-- **Step 1 of `logic.truth.witnesses.proof`.** If `c` does not occur in `S` and `S ⊢ ψ`, then
`S ⊢ ψ'`, where `ψ'` arises from `ψ` by replacing `c` by `y`, for all `y` outside a finite set. -/
theorem derives_drop {S : Set (Formula L)} {c : L.Fn 0} (hc : ∀ γ ∈ S, ⟨0, c⟩ ∉ symbols γ)
    {ψ : Formula L} (h : Derives S ψ) :
    ∃ F : Set ℕ, F.Finite ∧ ∀ y ∉ F, Derives S ((drop c).formula y ψ) := by
  obtain ⟨Γ, h1, h2⟩ := h
  obtain ⟨F, hF, h3⟩ := derivable_replace (drop c) h2
  refine ⟨F, hF, fun y hy => ⟨Γ, h1, ?_⟩⟩
  have e : Γ.image ((drop c).formula y) = Γ := by
    refine (Finset.image_congr fun γ hγ => drop_formula y (hc γ (h1 hγ))).trans Finset.image_id
  rw [← e]
  exact h3 y hy

end Arche.Lessons.Next.N8Truth.Renaming
