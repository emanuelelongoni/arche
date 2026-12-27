import Arche.Lessons.UniversalAlgebra.Malcev
import Arche.Lessons.First.W2Closure.Congruences

/-! # Majority terms, and joins and meets of two congruences

Shared by the certificates of the second half of the cluster `alg.corners`. -/

namespace Arche.Lessons.Next.N9Corners.SharedB
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.UniversalAlgebra.Malcev
open Arche.Lessons.First.W2Structures.Basic Arche.Lessons.First.W2Closure.Congruences
universe s u v w x
variable {σ : Signature.{u}}

/-- The identities `m(x,x,y) ≈ m(x,y,x) ≈ m(y,x,x) ≈ x` hold in `A`. -/
def Majority (A : Alg.{u,v} σ) (m : Term σ Three.{u}) : Prop :=
  Holds A (sub3 m (.var .u) (.var .u) (.var .v)) (.var .u) ∧
    Holds A (sub3 m (.var .u) (.var .v) (.var .u)) (.var .u) ∧
    Holds A (sub3 m (.var .v) (.var .u) (.var .u)) (.var .u)

/-- The identities, read in `A`. -/
lemma majority_iff (A : Alg.{u,v} σ) (m : Term σ Three.{u}) :
    Majority A m ↔ ∀ a b : A, at3 m a a b = a ∧ at3 m a b a = a ∧ at3 m b a a = a := by
  constructor
  · rintro ⟨h, k, l⟩ a b
    let e : Two → A := fun | .u => a | .v => b
    have h := h e
    have k := k e
    have l := l e
    rw [value_sub3] at h k l
    exact ⟨h, k, l⟩
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [value_sub3]
    · exact (h (e .u) (e .v)).1
    · exact (h (e .u) (e .v)).2.1
    · exact (h (e .u) (e .v)).2.2

/-- An algebra that a family of homomorphisms separates satisfies the common identities of their
targets. -/
lemma holds_of_separated {τ : Signature.{s}} {X : Type x} {I : Type w} {B : Alg.{s,u} τ}
    {A : I → Alg.{s,v} τ} (f : ∀ i, Hom B (A i)) (hf : ∀ a b, (∀ i, f i a = f i b) → a = b)
    {t t' : Term τ X} (h : ∀ i, Holds (A i) t t') : Holds B t t' := by
  intro a
  refine hf _ _ fun i => ?_
  rw [(f i).map_value, (f i).map_value, h i]

section
variable {τ : Signature.{s}} {A : Alg.{s,v} τ}

/-- The meet is the intersection. -/
lemma inf_rel (α β : Cong A) (a b : A) : (α ⊓ β).rel a b ↔ α.rel a b ∧ β.rel a b := by
  constructor
  · exact fun h => ⟨(inf_le_left : α ⊓ β ≤ α) a b h, (inf_le_right : α ⊓ β ≤ β) a b h⟩
  · rintro ⟨h, k⟩
    have l : inter {α, β} ≤ α ⊓ β :=
      le_inf (fun a b h => h α (Or.inl rfl)) (fun a b h => h β (Or.inr rfl))
    refine l a b ?_
    rintro _ (rfl | rfl)
    · exact h
    · exact k

/-- `alg.closure.congruences` for two congruences: the join consists of chains. -/
lemma sup_rel (α β : Cong A) (a b : A) : (α ⊔ β).rel a b ↔
    ∃ (k : ℕ) (c : ℕ → A), c 0 = a ∧ c k = b ∧
      ∀ j < k, α.rel (c j) (c (j + 1)) ∨ β.rel (c j) (c (j + 1)) := by
  let γ : Bool → Cong A := fun i => if i then α else β
  have e : α ⊔ β = chi γ := by
    refine IsLUB.unique ?_ (isLUB_chi γ)
    have r : Set.range γ = {α, β} := by
      ext δ
      simp [γ, eq_comm, or_comm]
    rw [r]
    exact isLUB_pair
  rw [e]
  refine exists_congr fun k => exists_congr fun c => and_congr_right fun _ => and_congr_right
    fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  simp [γ, or_comm]
end

end Arche.Lessons.Next.N9Corners.SharedB
