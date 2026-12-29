import Arche.Lessons.FiniteChance.Entropy

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.Gain

open Arche.Lessons.FiniteChance Space Entropy Finset
open scoped Classical
noncomputable section

structure Rule (P : Type) [Fintype P] where
  allowed : Finset P → Prop
  empty : ¬ allowed ∅
  full : allowed univ
  upward : ∀ {A B}, A ⊆ B → allowed A → allowed B

variable {P Ω β : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [Fintype β]
variable {α : P → Type} [∀ i, Fintype (α i)]

/-- A tuple of the shares of the group, with a fixed `none` at each absent coordinate. -/
def view (X : (i : P) → Ω → α i) (A : Finset P) (ω : Ω) : (i : P) → Option (α i) :=
  fun i ↦ if i ∈ A then some (X i ω) else none

omit [Fintype P] [Fintype Ω] [∀ i, Fintype (α i)] in
lemma view_eq (X : (i : P) → Ω → α i) (A : Finset P) (u v : Ω) :
    view X A u = view X A v ↔ ∀ i ∈ A, X i u = X i v := by
  constructor
  · intro h i hi
    simpa [view, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ A <;> simp [view, hi, h]

structure Method (Γ : Rule P) (α : P → Type) [∀ i, Fintype (α i)] (Ω β : Type)
    [Fintype Ω] [Fintype β] where
  law : Law Ω
  secret : Ω → β
  share : (i : P) → Ω → α i
  nontrivial : ∃ u v, 0 < law.w u ∧ 0 < law.w v ∧ secret u ≠ secret v
  recovery : ∀ A, Γ.allowed A → C law secret (view share A) = 0
  privacy : ∀ A, ¬ Γ.allowed A → ∀ s x,
    mass law (pair secret (view share A)) (s, x) =
      mass law secret s * mass law (view share A) x

omit [Fintype β] in
private lemma entropy_pos (p : Law Ω) (S : Ω → β)
    (nontrivial : ∃ u v, 0 < p.w u ∧ 0 < p.w v ∧ S u ≠ S v) : 0 < H p S := by
  obtain ⟨u, v, hu, hv, sep⟩ := nontrivial
  have oneBound (i : Ω) : mass p S (S i) ≤ 1 := by
    refine le_trans (sum_le_sum (g := p.w) (fun j _ ↦ ?_)) p.total.le
    by_cases h : S j = S i <;> simp [h, p.pos]
  have ltOne : mass p S (S u) < 1 := by
    have d : 0 < mass p S (S v) := atom p S v hv
    have bound : mass p S (S u) + mass p S (S v) ≤ 1 := by
      unfold mass
      rw [← sum_add_distrib, ← p.total]
      apply sum_le_sum
      intro i _
      by_cases a : S i = S u
      · simp [a, sep]
      · by_cases b : S i = S v
        · simp [b, Ne.symm sep]
        · simp [a, b, p.pos]
    linarith
  have pos : 0 < info (mass p S (S u)) :=
    div_pos (neg_pos.mpr (Real.log_neg (atom p S u hu) ltOne)) Entropy.two
  exact sum_pos' (fun i _ ↦ mul_nonneg
      (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (nn p S _) (oneBound i))) Entropy.two.le)
      (p.pos i)) ⟨u, mem_univ u, mul_pos pos hu⟩

def f {Γ : Rule P} (M : Method Γ α Ω β) (A : Finset P) :=
  H M.law (view M.share A) / H M.law M.secret

private def g {Γ : Rule P} (M : Method Γ α Ω β) (A : Finset P) :=
  H M.law (pair (view M.share A) M.secret) / H M.law M.secret

omit [Fintype P] [∀ i, Fintype (α i)] in
private lemma mono_joint {η : Type} (p : Law Ω) (X : (i : P) → Ω → α i) (U : Ω → η)
    {A B : Finset P} (sub : A ⊆ B) :
    H p (pair (view X A) U) ≤ H p (pair (view X B) U) := by
  apply Entropy.compare
  intro u v h
  simp only [pair, Prod.mk.injEq, view_eq] at h ⊢
  exact ⟨fun i hi ↦ h.1 i (sub hi), h.2⟩

private lemma submod_joint {η : Type} [Fintype η] (p : Law Ω)
    (X : (i : P) → Ω → α i) (U : Ω → η) (A B : Finset P) :
    H p (pair (view X (A ∪ B)) U) + H p (pair (view X (A ∩ B)) U) ≤
      H p (pair (view X A) U) + H p (pair (view X B) U) := by
  let I := pair (view X (A ∩ B)) U
  let J := pair (view X B) U
  let Y := view X (A \ B)
  have incl (u v : Ω) (h : J u = J v) : I u = I v := by
    simp only [I, J, pair, Prod.mk.injEq, view_eq] at h ⊢
    exact ⟨fun i hi ↦ h.1 i (mem_inter.mp hi).2, h.2⟩
  have sameJ : H p (pair I J) = H p J := by
    apply same
    intro u v
    exact ⟨fun h ↦ (Prod.mk.inj h).2, fun h ↦ Prod.ext (incl _ _ h) h⟩
  have union : H p (pair Y (pair I J)) = H p (pair (view X (A ∪ B)) U) := by
    apply same
    intro u v
    simp only [Y, I, J, pair, Prod.mk.injEq, view_eq]
    constructor
    · rintro ⟨dy, _, by', du⟩
      refine ⟨fun i hi ↦ ?_, du⟩
      by_cases b : i ∈ B
      · exact by' i b
      · exact dy i (mem_sdiff.mpr ⟨(mem_union.mp hi).resolve_right b, b⟩)
    · rintro ⟨h, eq⟩
      exact ⟨fun i hi ↦ h i (mem_union_left _ (mem_sdiff.mp hi).1),
        ⟨fun i hi ↦ h i (mem_union_left _ (mem_inter.mp hi).1), eq⟩,
        fun i hi ↦ h i (mem_union_right _ hi), eq⟩
  have left : H p (pair Y I) = H p (pair (view X A) U) := by
    apply same
    intro u v
    simp only [Y, I, pair, Prod.mk.injEq, view_eq]
    constructor
    · rintro ⟨a, b, e⟩
      refine ⟨fun i h ↦ ?_, e⟩
      by_cases m : i ∈ B
      · exact b i (mem_inter.mpr ⟨h, m⟩)
      · exact a i (mem_sdiff.mpr ⟨h, m⟩)
    · rintro ⟨h, eq⟩
      exact ⟨fun i hi ↦ h i (mem_sdiff.mp hi).1, fun i hi ↦ h i (mem_inter.mp hi).1, eq⟩
  have less := more p Y I J
  unfold C at less
  rw [union, sameJ, left] at less
  change _ - H p J ≤ _ - H p I at less
  linarith

variable {Γ : Rule P} (M : Method Γ α Ω β)

theorem secret_pos : 0 < H M.law M.secret := entropy_pos M.law M.secret M.nontrivial

private lemma g_eq (A : Finset P) :
    g M A = if Γ.allowed A then f M A else f M A + 1 := by
  have swap : H M.law (pair (view M.share A) M.secret) =
      H M.law (pair M.secret (view M.share A)) := by
    apply same
    simp [pair, and_comm]
  unfold g f
  rw [swap]
  by_cases a : Γ.allowed A
  · have eq := M.recovery A a
    unfold C at eq
    rw [ite_eq_left a, sub_eq_zero.mp eq]
  · have eq := (joint M.law M.secret (view M.share A)).2.2.mpr (M.privacy A a)
    unfold C at eq
    rw [ite_eq_right a, sub_eq_iff_eq_add.mp eq, add_div, div_self (secret_pos M).ne']
    exact add_comm _ _

private lemma plain (A : Finset P) :
    H M.law (pair (view M.share A) (fun _ ↦ ())) = H M.law (view M.share A) := by
  apply same
  simp [pair]

/-- prob.sharing.gain.proof. The ordinary and strict entropy inequalities for a valid method. -/
theorem certificate :
    f M ∅ = 0 ∧
    (∀ A B : Finset P, A ⊆ B → f M A ≤ f M B) ∧
    (∀ A B : Finset P, f M (A ∪ B) + f M (A ∩ B) ≤ f M A + f M B) ∧
    (∀ A B : Finset P, A ⊆ B → Γ.allowed B → ¬ Γ.allowed A → f M A + 1 ≤ f M B) ∧
    (∀ A B : Finset P, Γ.allowed A → Γ.allowed B → ¬ Γ.allowed (A ∩ B) →
      f M (A ∪ B) + f M (A ∩ B) + 1 ≤ f M A + f M B) ∧
    (∀ (A : Finset P) (i : P), ¬ Γ.allowed A → Γ.allowed (A ∪ {i}) → 1 ≤ f M {i}) := by
  have pos := secret_pos M
  have zero : f M ∅ = 0 := by
    have eq : H M.law (view M.share ∅) = H M.law (fun _ ↦ ()) := by
      apply same
      simp [view_eq]
    simp [f, eq, trivialH]
  have mon (A B : Finset P) (h : A ⊆ B) : f M A ≤ f M B := by
    have le' := mono_joint M.law M.share (fun _ ↦ ()) h
    rw [plain, plain] at le'
    exact div_le_div_of_nonneg_right le' pos.le
  have sub (A B : Finset P) : f M (A ∪ B) + f M (A ∩ B) ≤ f M A + f M B := by
    have le' := submod_joint M.law M.share (fun _ ↦ ()) A B
    simp only [plain] at le'
    simpa only [f, ← add_div] using div_le_div_of_nonneg_right le' pos.le
  have gain (A B : Finset P) (ab : A ⊆ B) (b : Γ.allowed B) (a : ¬ Γ.allowed A) :
      f M A + 1 ≤ f M B := by
    have le' : g M A ≤ g M B := div_le_div_of_nonneg_right
      (mono_joint M.law M.share M.secret ab) pos.le
    simpa only [g_eq M A, g_eq M B, ite_eq_right a, ite_eq_left b] using le'
  refine ⟨zero, mon, sub, gain, ?_, ?_⟩
  · intro A B a b i
    have u := Γ.upward (subset_union_left : A ⊆ A ∪ B) a
    have le' : g M (A ∪ B) + g M (A ∩ B) ≤ g M A + g M B := by
      simpa only [g, ← add_div] using div_le_div_of_nonneg_right
        (submod_joint M.law M.share M.secret A B) pos.le
    rw [g_eq, g_eq, g_eq, g_eq, ite_eq_left u, ite_eq_right i, ite_eq_left a, ite_eq_left b] at le'
    linarith
  · intro A i a b
    have hi : i ∉ A := by intro h; exact a (by simpa [union_eq_left.mpr (singleton_subset_iff.mpr h)] using b)
    have disj : A ∩ {i} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hi)
    have w := sub A {i}
    rw [disj, zero, add_zero] at w
    linarith [gain A (A ∪ {i}) subset_union_left b a]

end
end Arche.Lessons.Astra.ProbSharingHardQuestions1.Gain
