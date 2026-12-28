import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Counts
open Zsqrtd
noncomputable section

abbrev Action (n : ℕ) := GaussianInt →+* AddMonoid.End (ZMod n)
abbrev Roots (n : ℕ) := {c : ZMod n // c^2 = -1}

variable {n : ℕ}

lemma scalar (f : AddMonoid.End (ZMod n)) (x : ZMod n) :
    f x = x * f 1 := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
  simpa [zsmul_eq_mul] using map_zsmul f j (1 : ZMod n)

def imageI (f : Action n) : Roots n := by
  refine ⟨f sqrtd 1, ?_⟩
  have h : sqrtd * sqrtd = (-1 : GaussianInt) := by simp [dmuld]
  rw [sq, ← scalar (f sqrtd)]
  change (f sqrtd * f sqrtd) (1 : ZMod n) = -1
  rw [← map_mul, h]
  rw [map_neg f, map_one f]
  rfl

def evalRoot (c : Roots n) : GaussianInt →+* ZMod n where
  toFun z := z.re + (z.im : ZMod n)*c.val
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp
    linear_combination -(z.im : ZMod n)*w.im*c.property

def act (c : Roots n) : Action n where
  toFun z := AddMonoidHom.mulLeft (evalRoot c z)
  map_zero' := by rw [map_zero]; ext x; exact zero_mul x
  map_one' := by rw [map_one]; ext x; exact one_mul x
  map_add' z w := by rw [map_add]; ext x; exact add_mul _ _ x
  map_mul' z w := by rw [map_mul]; ext x; exact mul_assoc _ _ x

def classify : Action n ≃ Roots n where
  toFun := imageI
  invFun := act
  left_inv f := by
    have h : act (imageI f) sqrtd = f sqrtd := by
      ext x
      change ((sqrtd (d := -1)).re + ((sqrtd (d := -1)).im : ZMod n)*(f sqrtd 1)) * x =
        f sqrtd x
      rw [scalar (f sqrtd) x]
      simp [mul_comm]
    apply RingHom.ext
    rintro ⟨a,b⟩
    rw [decompose, map_add, map_add, map_mul, map_mul, h]
    simp
  right_inv c := by
    apply Subtype.ext
    change evalRoot c sqrtd * 1 = c.val
    simp [evalRoot]

lemma size (n : ℕ) [NeZero n] : Nat.card (Action n) = Fintype.card (Roots n) :=
  (Nat.card_congr classify).trans Nat.card_eq_fintype_card

theorem count_the_turns :
    (∀ (n : ℕ) (f : Action n) (z : ℤ) (x : ZMod n), f z x = z • x) ∧
    Nat.card (Action 13) = 2 ∧ Nat.card (Action 7) = 0 ∧
    Nat.card (Action 2) = 1 ∧ Nat.card (Action 4) = 0 ∧
    IsEmpty (Action 7) ∧ IsEmpty (Action 4) := by
  refine ⟨fun _ f z x => by rw [map_intCast, AddMonoid.End.intCast_apply],
    ?_, ?_, ?_, ?_, ⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · rw [size]; decide +kernel
  · rw [size]; decide +kernel
  · rw [size]; decide +kernel
  · rw [size]; decide +kernel
  · exact (by decide : ∀ c : ZMod 7, c^2 ≠ -1) _ (imageI f).property
  · exact (by decide : ∀ c : ZMod 4, c^2 ≠ -1) _ (imageI f).property

open TensorProduct

def pair : GaussianInt ≃+ ℤ × ℤ where
  toFun z := (z.re,z.im)
  invFun z := ⟨z.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def room (n : ℕ) : GaussianInt ⊗[ℤ] ZMod n ≃ₗ[ℤ] ZMod n × ZMod n :=
  (TensorProduct.congr pair.toIntLinearEquiv (LinearEquiv.refl ℤ (ZMod n))).trans
    ((TensorProduct.prodLeft ℤ ℤ ℤ ℤ (ZMod n)).trans
      ((TensorProduct.lid ℤ (ZMod n)).prodCongr (TensorProduct.lid ℤ (ZMod n))))

lemma room_size (n : ℕ) : Nat.card (GaussianInt ⊗[ℤ] ZMod n) = n*n := by
  rw [Nat.card_congr (room n).toEquiv, Nat.card_prod, Nat.card_zmod]

def clock (n : ℕ) : ZMod n ⊗[ℤ] ZMod n ≃ ZMod n where
  toFun := TensorProduct.lift (LinearMap.mul ℤ (ZMod n))
  invFun x := 1 ⊗ₜ[ℤ] x
  right_inv x := by simp
  left_inv x := by
    dsimp only
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, tmul_add, hx, hy]
    | tmul x y =>
      obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
      rw [TensorProduct.lift.tmul]
      simpa [zsmul_eq_mul] using (TensorProduct.smul_tmul (R := ℤ) j (1 : ZMod n) y).symm

theorem count_the_room :
    Nat.card (GaussianInt ⊗[ℤ] ZMod 5) = 25 ∧
    Nat.card (GaussianInt ⊗[ℤ] ZMod 7) = 49 ∧
    (∃ f : Action 5, (∀ x, f sqrtd x = 2*x) ∧ Nat.card (GaussianInt ⊗[ℤ] ZMod 5) = 25) ∧
    Nat.card (ZMod 5 ⊗[ℤ] ZMod 5) = 5 := by
  refine ⟨room_size 5,room_size 7,⟨act ⟨2, by decide⟩, ?_, room_size 5⟩,
    (Nat.card_congr (clock 5)).trans (Nat.card_zmod 5)⟩
  intro x
  change evalRoot ⟨2, by decide⟩ sqrtd * x = _
  simp [evalRoot]

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Counts
