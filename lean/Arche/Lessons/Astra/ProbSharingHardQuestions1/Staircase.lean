import Arche.Lessons.Astra.ProbSharingHardQuestions1.Gain

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.Staircase

open Finset Gain

variable {P Ω β : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [Fintype β]
variable {α : P → Type} [∀ i, Fintype (α i)] {Γ : Rule P}

/-- The first `k` newcomers. -/
def newcomers {m : ℕ} (b : Fin m → P) (k : ℕ) : Finset P :=
  (univ.filter fun i : Fin m ↦ i.val < k).image b

omit [Fintype P] in
@[simp] private lemma prefix_zero {m : ℕ} (b : Fin m → P) : newcomers b 0 = ∅ := by
  simp [newcomers]

omit [Fintype P] in
private lemma prefix_succ {m : ℕ} (b : Fin m → P) (i : Fin m) :
    newcomers b (i.val + 1) = insert (b i) (newcomers b i.val) := by
  ext x
  simp only [newcomers, mem_image, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val = i.val
    · exact Or.inl (congrArg b (Fin.ext h))
    · exact Or.inr ⟨j, by omega, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨j, by omega, rfl⟩

omit [Fintype P] in
private lemma disjoint_prefix {m k : ℕ} {b : Fin m → P} {A : Finset P}
    (outside : ∀ i, b i ∉ A) : Disjoint A (newcomers b k) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
  exact outside i hx

/-- prob.sharing.staircase.proof. Every newcomer costs at least one secret, with one more
if the final group of newcomers is unauthorized. -/
theorem certificate (M : Method Γ α Ω β) {m : ℕ} (A : Finset P) (b : Fin m → P)
    (part : Fin m → Finset P) (allowed : Γ.allowed A) (_distinct : Function.Injective b)
    (outside : ∀ i, b i ∉ A) (contained : ∀ i, part i ⊆ A)
    (after : ∀ i, Γ.allowed (part i ∪ newcomers b (i.val + 1)))
    (before : ∀ i, ¬ Γ.allowed (part i ∪ newcomers b i.val)) :
    (m : ℝ) ≤ f M A ∧ (¬ Γ.allowed (newcomers b m) → (m : ℝ) + 1 ≤ f M A) := by
  classical
  obtain ⟨zero, mono, sub, gain, strict, _⟩ := Gain.certificate M
  let d (k : ℕ) := f M (A ∪ newcomers b k) - f M (newcomers b k)
  have decrease (i : Fin m) : d (i.val+1) + 1 ≤ d i.val := by
    let B := newcomers b i.val
    let T := newcomers b (i.val+1)
    have hT : T = insert (b i) B := prefix_succ b i
    have hU : (A ∪ B) ∪ (part i ∪ T) = A ∪ T := by
      ext x
      simp only [mem_union]
      have hA := @contained i x
      have hB : x ∈ B → x ∈ T := fun h ↦ by rw [hT]; exact mem_insert_of_mem h
      tauto
    have hI : (A ∪ B) ∩ (part i ∪ T) = part i ∪ B := by
      ext x
      simp only [hT, mem_inter, mem_union, mem_insert]
      have hA := @contained i x
      have nA : x = b i → x ∉ A := by intro h; rw [h]; exact outside i
      tauto
    have hU' : T ∪ (part i ∪ B) = part i ∪ T := by
      ext x
      simp only [hT, mem_union, mem_insert]
      tauto
    have hI' : T ∩ (part i ∪ B) = B := by
      ext x
      simp only [mem_inter, mem_union]
      have disj : x ∈ T → x ∉ part i := fun hx hp ↦
        (disjoint_left.mp (disjoint_prefix outside) (contained i hp) hx)
      have hB : x ∈ B → x ∈ T := fun h ↦ by rw [hT]; exact mem_insert_of_mem h
      tauto
    have h₁ := strict (A ∪ B) (part i ∪ T) (Γ.upward subset_union_left allowed) (after i)
      (by rw [hI]; exact before i)
    rw [hU, hI] at h₁
    have h₂ := sub T (part i ∪ B)
    rw [hU', hI'] at h₂
    change f M (A ∪ T) - f M T + 1 ≤ f M (A ∪ B) - f M B
    linarith
  have accum (k : ℕ) : k ≤ m → (k : ℝ) + d k ≤ f M A := by
    induction k with
    | zero =>
      intro _
      simp [d, zero]
    | succ k ih =>
      intro hk
      have step := decrease ⟨k, by omega⟩
      have prev := ih (by omega)
      push_cast
      linarith
  have last := accum m le_rfl
  change (m : ℝ) + (f M (A ∪ newcomers b m) - f M (newcomers b m)) ≤ f M A at last
  refine ⟨by linarith [mono (newcomers b m) (A ∪ newcomers b m) subset_union_right], ?_⟩
  intro no
  linarith [gain (newcomers b m) (A ∪ newcomers b m) subset_union_right
    (Γ.upward subset_union_left allowed) no]

end Arche.Lessons.Astra.ProbSharingHardQuestions1.Staircase
