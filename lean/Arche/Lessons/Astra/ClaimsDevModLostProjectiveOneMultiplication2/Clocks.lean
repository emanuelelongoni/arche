import Arche.Lessons.Next.N9Lost.ResiduesProjective

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Clocks
open Arche.Lessons.Next.N9Lost.Injective Arche.Lessons.Next.N9Lost.ResiduesProjective
universe u v

/-- A module structure exists and the lifting property has the indicated truth
value for every such structure. -/
def Two (n : ℕ) (answer : Prop) : Prop :=
  Nonempty (Module (ZMod n) (ZMod 2)) ∧
  ∀ [Module (ZMod n) (ZMod 2)], IsProjective.{0,0,u} (ZMod n) (ZMod 2) ↔ answer

private lemma two (n : ℕ) (hn : 1 ≤ n) (hd : 2 ∣ n) (answer : Prop)
    (h : Nat.Coprime 2 (n / 2) ↔ answer) : Two.{u} n answer := by
  obtain ⟨hM,hP⟩ := (residues_projective.{u,0} n hn).2.1 2 (by decide) hd
  exact ⟨hM, hP.trans h⟩

theorem two_elements :
    Two.{u} 2 True ∧ Two.{u} 4 False ∧ Two.{u} 6 True ∧ Two.{u} 12 False ∧ Two.{u} 18 True := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply two <;> decide

def All (n : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module (ZMod n) M],
    IsProjective.{0,u,max u v} (ZMod n) M

lemma all_iff (n : ℕ) (hn : 1 ≤ n) : All.{u,v} n ↔ Squarefree n := by
  rw [All, (residues_projective.{u,v} n hn).2.2, Nat.squarefree_iff_prime_squarefree]
  simp only [pow_two]

theorem all_projective :
    ¬ All.{u,v} 20 ∧ All.{u,v} 30 ∧ ¬ All.{u,v} 45 ∧ All.{u,v} 7 := by
  rw [all_iff 20 (by decide), all_iff 30 (by decide), all_iff 45 (by decide),
    all_iff 7 (by decide)]
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication2.Clocks
