import Mathlib
import Arche.Lessons.Rings.ZeroDivisors
import Arche.Lessons.Rings.WittConventions

namespace Arche.ZeroSides
open ZeroDivisors

theorem regular {R : Type*} [Ring R] (a : R) :
    (a ≠ 0 ∧ ¬ (romanLeft a ∨ romanRight a)) ↔
      a ≠ 0 ∧ Function.Injective (fun x => a*x) ∧ Function.Injective (fun x => x*a) := by
  simp only [← leftTest, ← rightTest, romanLeft, romanRight]
  tauto

theorem commutative {R : Type*} [CommRing R] (a : R) : romanLeft a ↔ romanRight a := by
  unfold romanLeft romanRight aluffiLeft aluffiRight
  simp_rw [mul_comm a]

/-- Group axioms on the nonzero subset, using the given multiplication and identity. -/
def nonzeroGroup (R : Type*) [CommRing R] : Prop :=
  (1 : R) ≠ 0 ∧ (∀ x y : R, x ≠ 0 → y ≠ 0 → x*y ≠ 0) ∧
  (∀ x y z : R, x*y*z = x*(y*z)) ∧ (∀ x y : R, x*y = y*x) ∧
  (∀ x : R, x*1 = x ∧ 1*x = x) ∧
  ∀ x : R, x ≠ 0 → ∃ y : R, y ≠ 0 ∧ x*y = 1 ∧ y*x = 1

theorem field (R : Type*) [CommRing R] [Nontrivial R] :
    IsField R ↔ nonzeroGroup R := by
  constructor
  · intro h
    have hu : ∀ x : R, x ≠ 0 → IsUnit x := by
      intro x hx
      obtain ⟨y,e⟩ := h.mul_inv_cancel hx
      exact ⟨⟨x,y,e,(mul_comm y x).trans e⟩,rfl⟩
    refine ⟨one_ne_zero,fun x y hx hy =>
      (Arche.Witt.unitsIff zero_ne_one hu _).mp ((hu x hx).mul (hu y hy)),
      mul_assoc, mul_comm, fun x => ⟨mul_one x,one_mul x⟩,?_⟩
    intro x hx
    obtain ⟨u,rfl⟩ := hu x hx
    exact ⟨↑u⁻¹,Units.ne_zero _,u.val_inv,u.inv_val⟩
  · rintro ⟨h,_,_,c,_,inv⟩
    refine ⟨⟨1,0,h⟩,c,?_⟩
    intro a ha
    obtain ⟨b,_,h1,_⟩ := inv a ha
    exact ⟨b,h1⟩

section Pairs
variable {R S : Type*} [Ring R] [Ring S]

theorem pairs (x y z : R × S) :
    x + y = (x.1+y.1,x.2+y.2) ∧ x * y = (x.1*y.1,x.2*y.2) ∧
    (0 : R × S) = (0,0) ∧ (1 : R × S) = (1,1) ∧ -x = (-x.1,-x.2) ∧
    x + y = y + x ∧ x + y + z = x + (y + z) ∧ x + 0 = x ∧ x + -x = 0 ∧
    x * y * z = x * (y * z) ∧ 1 * x = x ∧ x * 1 = x ∧
    x * (y + z) = x * y + x * z ∧ (x + y) * z = x * z + y * z := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply Prod.ext <;> simp [add_comm,mul_assoc,mul_add,add_mul] <;> ac_rfl

theorem axes (R S : Type*) [Ring R] [Ring S] [Nontrivial R] [Nontrivial S] :
    ((1,0) : R × S) ≠ 0 ∧ ((0,1) : R × S) ≠ 0 ∧
    ((1,0) : R × S) * (0,1) = 0 ∧ ((0,1) : R × S) * (1,0) = 0 ∧
    romanLeft ((1,0) : R × S) ∧ romanRight ((1,0) : R × S) ∧
    romanLeft ((0,1) : R × S) ∧ romanRight ((0,1) : R × S) ∧ ¬ IsDomain (R × S) := by
  have a : ((1,0) : R × S) ≠ 0 := fun h => one_ne_zero (show (1:R) = 0 from congrArg Prod.fst h)
  have b : ((0,1) : R × S) ≠ 0 := fun h => one_ne_zero (show (1:S) = 0 from congrArg Prod.snd h)
  have c : ((1,0) : R × S) * (0,1) = 0 := by ext <;> simp
  have d : ((0,1) : R × S) * (1,0) = 0 := by ext <;> simp
  refine ⟨a,b,c,d,⟨a,_,b,c⟩,⟨a,_,b,d⟩,⟨b,_,a,d⟩,⟨b,_,a,c⟩,?_⟩
  intro h
  exact mul_ne_zero a b c
end Pairs

/-- Combining the two entries of each input fails even for two copies of ℤ. -/
theorem mixed :
    let add (x y : ℤ × ℤ) := (x.1+x.2,y.1+y.2)
    let mul (x y : ℤ × ℤ) := (x.1*x.2,y.1*y.2)
    add (0,1) (0,0) = (1,0) ∧ add (0,1) (0,0) ≠ (0,1) ∧
    mul (1,0) (1,1) = (0,1) ∧ mul (1,0) (1,1) ≠ (1,0) := by
  decide

end Arche.ZeroSides
