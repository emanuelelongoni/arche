import Arche.Developments.RubberBand.Claim2
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Developments.RubberBand.Claim5

/-- The sets that arise from `A` by applying `k` and the complement in any order, any number of
times. -/
inductive Arises {X : Type*} (k : Set X → Set X) (A : Set X) : Set X → Prop
  | start : Arises k A A
  | close (B : Set X) : Arises k A B → Arises k A (k B)
  | compl (B : Set X) : Arises k A B → Arises k A Bᶜ

/-- The fourteen sets of the solution, in its order: `A`, `kA`, `nkA`, `knkA`, `nknkA`, `knknkA`,
`nknknkA`, and the same words after `nA`. -/
def fourteen {X : Type*} (k n : Set X → Set X) (A : Set X) : List (Set X) :=
  [A, k A, n (k A), k (n (k A)),
    n (k (n (k A))), k (n (k (n (k A)))), n (k (n (k (n (k A))))),
    n A, k (n A), n (k (n A)), k (n (k (n A))),
    n (k (n (k (n A)))), k (n (k (n (k (n A))))), n (k (n (k (n (k (n A))))))]

section
variable {X : Type*} {k : Set X → Set X}

/-- `iB = n k n B` lies in `B`. -/
theorem i_subset (hk : IsClosure k) (B : Set X) : (k Bᶜ)ᶜ ⊆ B :=
  Set.compl_subset_comm.1 (hk.subset Bᶜ)

/-- `i` respects inclusion. -/
theorem i_mono (hk : IsClosure k) {B C : Set X} (h : B ⊆ C) : (k Bᶜ)ᶜ ⊆ (k Cᶜ)ᶜ :=
  Set.compl_subset_compl.2 (hk.mono _ _ (Set.compl_subset_compl.2 h))

/-- `i i = i`. -/
theorem i_idem (hk : IsClosure k) (B : Set X) : (k ((k Bᶜ)ᶜ)ᶜ)ᶜ = (k Bᶜ)ᶜ := by
  rw [compl_compl, hk.idem]

/-- `k i k i B = k i B`. -/
theorem ki_idem (hk : IsClosure k) (B : Set X) :
    k (k (k (k Bᶜ)ᶜ)ᶜ)ᶜ = k (k Bᶜ)ᶜ := by
  refine Set.Subset.antisymm ?_ ?_
  · have h := hk.mono _ _ (i_subset hk (k (k Bᶜ)ᶜ))
    rwa [hk.idem] at h
  · have h := i_mono hk (hk.subset (k Bᶜ)ᶜ)
    rw [i_idem hk] at h
    exact hk.mono _ _ h

/-- `k n k n k n k A = k n k A`. -/
theorem seven (hk : IsClosure k) (A : Set X) :
    k (k (k (k A)ᶜ)ᶜ)ᶜ = k (k A)ᶜ := by
  have h := ki_idem hk (k A)ᶜ
  rwa [compl_compl, hk.idem] at h

end

/-- Claim m5. For a closure operator `k` on `X`, with `n` the complement, `k n k n k n k A = k n k A`
for every `A`. The sets that arise from `A` by applying `k` and `n` in any order and any number of times
are exactly those in the list of fourteen in the solution; so there are at most `14`. -/
theorem certificate {X : Type*} (k : Set X → Set X) (hk : IsClosure k) :
    let n : Set X → Set X := fun B => Bᶜ
    (∀ A, k (n (k (n (k (n (k A)))))) = k (n (k A))) ∧
    (∀ A B, Arises k A B ↔ B ∈ fourteen k n A) ∧
    (∀ A, {B | Arises k A B}.Finite ∧ {B | Arises k A B}.ncard ≤ 14) := by
  intro n
  have h7 : ∀ A, k (n (k (n (k (n (k A)))))) = k (n (k A)) := seven hk
  have nn : ∀ B, n (n B) = B := compl_compl
  have key : ∀ A B, Arises k A B ↔ B ∈ fourteen k n A := by
    intro A B
    constructor
    · intro h
      induction h with
      | start => simp [fourteen]
      | close B _ ih =>
        simp only [fourteen, List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
        rcases ih with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
          simp only [hk.idem, h7, true_or, or_true]
      | compl B _ ih =>
        change n B ∈ _
        simp only [fourteen, List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
        rcases ih with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
          simp only [nn, true_or, or_true]
    · have c : ∀ B, Arises k A B → Arises k A (k B) := Arises.close
      have d : ∀ B, Arises k A B → Arises k A (n B) := Arises.compl
      have s : Arises k A A := .start
      intro h
      simp only [fourteen, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
        repeat first | exact s | apply c | apply d
  refine ⟨h7, key, fun A => ?_⟩
  classical
  have e : {B | Arises k A B} = ((fourteen k n A).toFinset : Set (Set X)) := by
    ext B; simp [key]
  rw [e]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans (le_of_eq rfl)

end Arche.Developments.RubberBand.Claim5
