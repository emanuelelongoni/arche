import Mathlib.GroupTheory.Complement

namespace Arche.Lessons.Products.NoComplementWhenSubgroupsAllMeet

set_option maxHeartbeats 4000000

variable {G : Type*} [Group G]

def meet (G : Type*) [Group G] :=
  ∀ A B : Subgroup G, A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥

def full (N H : Subgroup G) := ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g

theorem step1 (N H : Subgroup G) (p : N ≠ ⊤) (f : full N H) : H ≠ ⊥ := by
  rintro rfl
  apply p
  apply top_unique
  intro g _
  obtain ⟨n, hn, h, hh, rfl⟩ := f g
  rw [Subgroup.mem_bot.mp hh, mul_one]
  exact hn

theorem step2 (N H : Subgroup G) (m : meet G) (n : N ≠ ⊥) (h : H ≠ ⊥) :
    N ⊓ H ≠ ⊥ := m N H n h

theorem step3 (M : Subgroup G) (hm : M ≠ ⊥)
    (c : ∀ A : Subgroup G, A ≠ ⊥ → M ≤ A) : meet G := by
  intro A B a b e
  exact hm (bot_unique ((le_inf (c A a) (c B b)).trans e.le))

theorem certificate (N : Subgroup G) (n : N ≠ ⊥) (p : N ≠ ⊤) :
    (meet G → ¬ ∃ H, full N H ∧ N ⊓ H = ⊥) ∧
    (∀ M : Subgroup G, M ≠ ⊥ → (∀ A : Subgroup G, A ≠ ⊥ → M ≤ A) → meet G) := by
  refine ⟨?_, step3⟩
  rintro m ⟨H, f, d⟩
  exact step2 N H m n (step1 N H p f) d

#print axioms certificate
end Arche.Lessons.Products.NoComplementWhenSubgroupsAllMeet
