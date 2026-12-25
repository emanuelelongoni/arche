import Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.CompleteReducibility
open Module Representation Finset

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

/-- Decompositions of two disjoint subspaces join to one of their sum. -/
lemma join {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → Submodule F V) (B : κ → Submodule F V)
    (hA : iSupIndep A) (hB : iSupIndep B) (h : Disjoint (⨆ i, A i) (⨆ k, B k)) :
    iSupIndep (Sum.elim A B) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hA hB ⊢
  intro s v hv hs
  let w (x : ι ⊕ κ) : V := if x ∈ s then v x else 0
  have hw (x : ι ⊕ κ) : w x ∈ Sum.elim A B x := by
    by_cases hx : x ∈ s
    · simpa [w, hx] using hv x hx
    · simp [w, hx]
  have total : ∑ i, w (.inl i) + ∑ k, w (.inr k) = 0 := by
    rw [← Fintype.sum_sum_type, ← hs]
    simp [w, sum_ite_mem]
  have a : ∑ i, w (.inl i) ∈ ⨆ i, A i :=
    sum_mem fun i _ => Submodule.mem_iSup_of_mem i (hw (.inl i))
  have b : ∑ k, w (.inr k) ∈ ⨆ k, B k :=
    sum_mem fun k _ => Submodule.mem_iSup_of_mem k (hw (.inr k))
  have za : ∑ i, w (.inl i) = 0 := by
    refine Submodule.disjoint_def.mp h _ a ?_
    rw [eq_neg_of_add_eq_zero_left total]
    exact neg_mem b
  have zb : ∑ k, w (.inr k) = 0 := by rwa [za, zero_add] at total
  have all (x : ι ⊕ κ) : w x = 0 := by
    rcases x with i | k
    · exact hA univ (fun i => w (.inl i)) (fun i _ => hw (.inl i)) za i (mem_univ i)
    · exact hB univ (fun k => w (.inr k)) (fun k _ => hw (.inr k)) zb k (mem_univ k)
  intro x hx
  simpa [w, hx] using all x

/-- Irreducibility of an invariant subspace is a condition on the invariant subspaces inside it. -/
lemma irreducible_of (ρ : Representation F G V) (W : Subrepresentation ρ) (ne : W ≠ ⊥)
    (h : ∀ X : Subrepresentation ρ, X ≤ W → X = ⊥ ∨ X = W) : IsIrreducible W.toRepresentation := by
  have nontriv : Nontrivial (Subrepresentation W.toRepresentation) := by
    refine ⟨⊥, ⊤, fun e => ne ?_⟩
    have e' : (⊥ : Submodule F W.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule e
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.subsingleton_iff_eq_bot.mp ((Submodule.subsingleton_iff F).mp
      (subsingleton_of_bot_eq_top e'))
  refine { eq_bot_or_eq_top := fun X => ?_ }
  let Y : Subrepresentation ρ :=
    ⟨X.toSubmodule.map W.toSubmodule.subtype, by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨W.toRepresentation g x, X.apply_mem_toSubmodule g hx, rfl⟩⟩
  have hY : Y ≤ W := by rintro _ ⟨x, _, rfl⟩; exact x.2
  rcases h Y hY with e | e
  · left
    apply Subrepresentation.toSubmodule_injective
    have e' : X.toSubmodule.map W.toSubmodule.subtype = ⊥ := congrArg Subrepresentation.toSubmodule e
    exact Submodule.map_injective_of_injective W.toSubmodule.injective_subtype
      (e'.trans (Submodule.map_bot _).symm)
  · right
    apply Subrepresentation.toSubmodule_injective
    refine (Submodule.eq_top_iff'.mpr fun x => ?_)
    have : (x : V) ∈ Y := by rw [e]; exact x.2
    obtain ⟨y, hy, hxy⟩ := this
    rwa [← Subtype.ext hxy]

/-- The strong induction on the dimension, for the invariant subspaces of one representation. -/
lemma induct [Finite G] [NeZero (Nat.card G : F)] [FiniteDimensional F V]
    (ρ : Representation F G V) (n : ℕ) :
    ∀ W : Subrepresentation ρ, finrank F W.toSubmodule = n →
      ∃ (k : ℕ) (U : Fin k → Subrepresentation ρ), (∀ i, IsIrreducible (U i).toRepresentation) ∧
        iSupIndep (fun i => (U i).toSubmodule) ∧ ⨆ i, (U i).toSubmodule = W.toSubmodule := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W dim
    by_cases ne : W = ⊥
    · subst ne
      exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp; rfl⟩
    by_cases irr : ∀ X : Subrepresentation ρ, X ≤ W → X = ⊥ ∨ X = W
    · exact ⟨1, fun _ => W, fun _ => irreducible_of ρ W ne irr,
        fun i => by simp [Subsingleton.elim _ i], by simp⟩
    push Not at irr
    obtain ⟨X, le, nb, nt⟩ := irr
    -- Maschke's theorem: an invariant complement of `X`, cut down to `W`
    obtain ⟨Y, hY⟩ := exists_isCompl X
    let Z := Y ⊓ W
    have disj : Disjoint X.toSubmodule Z.toSubmodule := by
      rw [Submodule.disjoint_def]
      intro x hx hz
      have : x ∈ X ⊓ Y := ⟨hx, hz.1⟩
      rw [hY.inf_eq_bot] at this
      exact this
    have sup : X.toSubmodule ⊔ Z.toSubmodule = W.toSubmodule := by
      have t : X.toSubmodule ⊔ Y.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hY.sup_eq_top
      change X.toSubmodule ⊔ Y.toSubmodule ⊓ W.toSubmodule = _
      rw [← sup_inf_assoc_of_le _ (show X.toSubmodule ≤ W.toSubmodule from le), t, top_inf_eq]
    have add : finrank F X.toSubmodule + finrank F Z.toSubmodule = n := by
      have := Submodule.finrank_sup_add_finrank_inf_eq X.toSubmodule Z.toSubmodule
      rw [sup, disj.eq_bot, finrank_bot, dim] at this
      omega
    have pos : 0 < finrank F X.toSubmodule := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      exact fun e => nb (Subrepresentation.toSubmodule_injective e)
    have lt : finrank F X.toSubmodule < n := by
      rw [← dim]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le
        fun e => nt (Subrepresentation.toSubmodule_injective e))
    obtain ⟨j, A, iA, dA, sA⟩ := ih _ lt X rfl
    obtain ⟨k, B, iB, dB, sB⟩ := ih _ (by omega) Z rfl
    have both := join _ _ dA dB (by rw [sA, sB]; exact disj)
    refine ⟨j + k, Sum.elim A B ∘ finSumFinEquiv.symm, fun i => ?_, ?_, ?_⟩
    · rcases h : finSumFinEquiv.symm i with a | b
      · rw [Function.comp_apply, h]; exact iA a
      · rw [Function.comp_apply, h]; exact iB b
    · convert both.comp finSumFinEquiv.symm.injective using 1
      funext i
      rcases h : finSumFinEquiv.symm i with a | b <;> simp [h]
    · rw [← sup, ← sA, ← sB]
      rw [← finSumFinEquiv.iSup_comp, iSup_sum]
      simp

/-- Certifies `grp.extensions.complete-reducibility.proof-induct-on-the-dimension`. -/
theorem complete_reducibility [Finite G] (hG : (Nat.card G : F) ≠ 0) [FiniteDimensional F V]
    (ρ : Representation F G V) :
    ∃ (k : ℕ) (U : Fin k → Subrepresentation ρ), Shared.IsDecomposition ρ U := by
  have : NeZero (Nat.card G : F) := ⟨hG⟩
  obtain ⟨k, U, irr, ind, sup⟩ := induct ρ _ ⊤ rfl
  exact ⟨k, U, irr, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind sup⟩

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.CompleteReducibility
