import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Linear.Closure

/-- The intersection defining closure in lin.closure.least. -/
def closure {V : Type*} (F : Set (Set V)) (S : Set V) : Set V :=
  ⋂₀ {W | W ∈ F ∧ S ⊆ W}

/-- The family of subspace carriers in lin.closure.least and lin.closure.span. -/
def subspaces (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Set (Set V) := {W | ∃ U : Submodule K V, (U : Set V) = W}

/-- Finite linear combinations in lin.closure.span, including the empty sum. -/
def combinations (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Set V) : Set V :=
  {v | ∃ (n : ℕ) (r : Fin n → K) (x : Fin n → V), (∀ i, x i ∈ S) ∧ v = ∑ i, r i • x i}

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- lin.closure.least via lin.closure.least.proof, including the empty-set remark. -/
theorem least (F : Set (Set V)) (hF : F ⊆ subspaces K V) (hV : Set.univ ∈ F)
    (hI : ∀ G ⊆ F, G.Nonempty → ⋂₀ G ∈ F) (S : Set V) :
    (closure F S ∈ F ∧ closure F S ∈ subspaces K V ∧ S ⊆ closure F S ∧
      ∀ W ∈ F, S ⊆ W → closure F S ⊆ W) ∧
    closure F (closure F S) = closure F S ∧ closure F ∅ = ⋂₀ F := by
  -- Step 1. The whole space is a witness.
  have nonempty : {W | W ∈ F ∧ S ⊆ W}.Nonempty :=
    ⟨Set.univ, hV, Set.subset_univ S⟩
  -- Step 2. Intersect this nonempty subfamily, then use hF.
  have member : closure F S ∈ F :=
    hI {W | W ∈ F ∧ S ⊆ W} (fun _ h => h.1) nonempty
  have carrier : closure F S ∈ subspaces K V := hF member
  -- Step 3. Every set intersected contains the input.
  have contains : ∀ T : Set V, T ⊆ closure F T :=
    fun _ _ hv => Set.mem_sInter.mpr fun _ h => h.2 hv
  -- Step 4. W is one of the sets intersected.
  have least : ∀ T : Set V, ∀ W ∈ F, T ⊆ W → closure F T ⊆ W :=
    fun _ W hW hT _ hv => Set.mem_sInter.mp hv W ⟨hW, hT⟩
  -- Step 5. The first closure is itself an eligible member.
  have idempotent : closure F (closure F S) = closure F S :=
    Set.Subset.antisymm (least (closure F S) (closure F S) member subset_rfl)
      (contains (closure F S))
  refine ⟨⟨member, carrier, contains S, least S⟩, idempotent, ?_⟩
  simp [closure]

/-- lin.closure.span via lin.closure.span.proof, including the empty span. -/
theorem span (S : Set V) :
    (Set.univ ∈ subspaces K V ∧ ∀ G ⊆ subspaces K V, G.Nonempty → ⋂₀ G ∈ subspaces K V) ∧
    closure (subspaces K V) S = combinations K S ∧
    (combinations K S ∈ subspaces K V ∧ S ⊆ combinations K S ∧
      ∀ W ∈ subspaces K V, S ⊆ W → combinations K S ⊆ W) ∧
    combinations K (combinations K S) = combinations K S ∧
    combinations K (∅ : Set V) = {0} := by
  -- Step 1. Check the three subspace conditions in every member.
  have family : Set.univ ∈ subspaces K V ∧
      ∀ G ⊆ subspaces K V, G.Nonempty → ⋂₀ G ∈ subspaces K V := by
    refine ⟨⟨⊤, rfl⟩, ?_⟩
    intro G hG _
    refine ⟨{ carrier := ⋂₀ G
              zero_mem' := ?_
              add_mem' := ?_
              smul_mem' := ?_ }, rfl⟩
    · intro u v hu hv
      apply Set.mem_sInter.mpr
      intro W hW
      obtain ⟨U, rfl⟩ := hG hW
      exact U.add_mem (Set.mem_sInter.mp hu _ hW) (Set.mem_sInter.mp hv _ hW)
    · apply Set.mem_sInter.mpr
      intro W hW
      obtain ⟨U, rfl⟩ := hG hW
      exact U.zero_mem
    · intro a u hu
      apply Set.mem_sInter.mpr
      intro W hW
      obtain ⟨U, rfl⟩ := hG hW
      exact U.smul_mem a (Set.mem_sInter.mp hu _ hW)
  -- Step 2. Use empty sums, concatenation, termwise scaling and one-term sums.
  have subspace : ∀ T : Set V, combinations K T ∈ subspaces K V ∧ T ⊆ combinations K T := by
    intro T
    refine ⟨⟨{ carrier := combinations K T
               zero_mem' := ?_
               add_mem' := ?_
               smul_mem' := ?_ }, rfl⟩, ?_⟩
    · rintro _ _ ⟨m, r, x, hx, rfl⟩ ⟨n, s, y, hy, rfl⟩
      refine ⟨m + n, Fin.append r s, Fin.append x y, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hx j
        · simpa using hy j
      · rw [Fin.sum_univ_add]
        simp
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
    · rintro a _ ⟨n, r, x, hx, rfl⟩
      exact ⟨n, fun i => a * r i, x, hx, by simp only [Finset.smul_sum, smul_smul]⟩
    · intro v hv
      exact ⟨1, fun _ => 1, fun _ => v, fun _ => hv, by simp⟩
  -- Step 3. Each term, and hence the sum, belongs to W.
  have inside : ∀ T : Set V, ∀ W ∈ subspaces K V, T ⊆ W → combinations K T ⊆ W := by
    rintro T _ ⟨U, rfl⟩ hT _ ⟨n, r, x, hx, rfl⟩
    exact U.sum_mem fun i _ => U.smul_mem (r i) (hT (hx i))
  -- Step 4. The combinations form one member and lie in every member.
  have compare : ∀ T : Set V, closure (subspaces K V) T = combinations K T := by
    intro T
    exact Set.Subset.antisymm
      (fun _ hv => Set.mem_sInter.mp hv _ (subspace T))
      (fun _ hv => Set.mem_sInter.mpr fun W h => inside T W h.1 h.2 hv)
  -- Step 5. Transfer leastness and idempotence through the equality for all inputs.
  have transfer : (combinations K S ∈ subspaces K V ∧ S ⊆ combinations K S ∧
      ∀ W ∈ subspaces K V, S ⊆ W → combinations K S ⊆ W) ∧
      combinations K (combinations K S) = combinations K S := by
    obtain ⟨⟨hm, _, hc, hl⟩, hi, _⟩ :=
      least (subspaces K V) subset_rfl family.1 family.2 S
    simp only [compare] at hm hc hl hi
    exact ⟨⟨hm, hc, hl⟩, hi⟩
  refine ⟨family, compare S, transfer.1, transfer.2, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, r, x, hx, rfl⟩
    cases n with
    | zero => simp
    | succ n => exact (hx 0).elim
  · rintro _ rfl
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

end Arche.Lessons.Linear.Closure
