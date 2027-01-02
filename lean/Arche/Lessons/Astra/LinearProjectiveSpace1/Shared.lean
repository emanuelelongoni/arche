import Mathlib
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Shared
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix MulAction Projectivization
variable {F : Type*} [Field F] {n : ℕ}
local notation "V" => (Fin n → F)
local notation "P" => ℙ F V

def Both (G X : Type*) [Group G] [MulAction G X] : Prop :=
  IsMultiplyPretransitive G X 2 ∧ IsPreprimitive G X

def Four (K : Type*) [Field K] (m : ℕ) : Prop :=
  Both (Matrix.SpecialLinearGroup (Fin m) K) (ℙ K (Fin m → K)) ∧ Both (GL (Fin m) K) (ℙ K (Fin m → K)) ∧
  Both (Matrix.ProjectiveSpecialLinearGroup (Fin m) K) (ℙ K (Fin m → K)) ∧ Both PGL(Fin m,K) (ℙ K (Fin m → K))

lemma extendAction {G : Type*} [Group G] [MulAction G P]
    (f : Matrix.SpecialLinearGroup (Fin n) F → G)
    (hf : ∀ g (x : P), f g • x = g • x)
    (h : ∀ {a b c d : P}, a ≠ b → c ≠ d →
      ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g • a = c ∧ g • b = d) :
    Both G P := by
  have two : IsMultiplyPretransitive G P 2 := by
    apply is_two_pretransitive_iff.mpr
    intro a b c d hab hcd
    obtain ⟨g,hg,hg'⟩ := h hab hcd
    exact ⟨f g,(hf g a).trans hg,(hf g b).trans hg'⟩
  exact ⟨two,isPreprimitive_of_is_two_pretransitive two⟩

lemma four (h : ∀ {a b c d : P}, a ≠ b → c ≠ d →
      ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g • a = c ∧ g • b = d) :
    Four F n :=
  ⟨extendAction id (fun _ _ => rfl) h,
   extendAction Matrix.SpecialLinearGroup.toGL (fun _ _ => rfl) h,
   extendAction (fun g => (g : Matrix.ProjectiveSpecialLinearGroup (Fin n) F))
     (fun _ _ => rfl) h,
   extendAction (fun g => (.mk (Matrix.SpecialLinearGroup.toGL g) : PGL(Fin n,F)))
     (fun _ _ => rfl) h⟩

end Arche.Lessons.Astra.LinearProjectiveSpace1.Shared
