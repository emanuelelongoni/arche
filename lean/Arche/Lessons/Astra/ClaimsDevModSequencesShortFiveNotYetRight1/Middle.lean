import Arche.Lessons.Astra.ClaimsDevModSequencesShortFiveNotYetRight1.Scalar
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModSequencesShortFiveNotYetRight1.Middle

variable {n : ℕ}

def T (a b c : ZMod n) (p : ZMod n × ZMod n) := (a*p.1+b*p.2,c*p.2)

example : T 2 1 2 (2,0) = (0 : ZMod 4 × ZMod 4) := by decide

lemma bij [NeZero n] (a b c : ZMod n) :
    Function.Bijective (T a b c) ↔ IsUnit a ∧ IsUnit c := by
  constructor
  · intro h
    have ia : Function.Injective (fun x => a*x) := by
      intro x y e
      exact congrArg Prod.fst (h.1 (a₁ := (x,0)) (a₂ := (y,0)) (by simp [T,e]))
    obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp ia) 1
    obtain ⟨⟨_,y⟩,hy⟩ := h.2 (0,1)
    exact ⟨isUnit_iff_exists_inv.mpr ⟨x,hx⟩, isUnit_iff_exists_inv.mpr ⟨y,congrArg Prod.snd hy⟩⟩
  · rintro ⟨ha,hc⟩
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    simp only [T,Prod.mk.injEq] at h
    obtain rfl := hc.mul_left_cancel h.2
    exact Prod.ext (ha.mul_left_cancel (add_right_cancel h.1)) rfl

abbrev Sol (a b c : ZMod n) := {p // T a b c p = 0}
abbrev Ker (a : ZMod n) := {x : ZMod n // a*x = 0}

lemma upper [NeZero n] (a b c : ZMod n) :
    Nat.card (Sol a b c) ≤ Nat.card (Ker a) * Nat.card (Ker c) := by
  classical
  let u (y : ZMod n) := Classical.epsilon (fun x => a*x + b*y = 0)
  have row (p : Sol a b c) : a*p.val.1 + b*p.val.2 = 0 := congrArg Prod.fst p.property
  have hu (p : Sol a b c) : a*u p.val.2 + b*p.val.2 = 0 :=
    Classical.epsilon_spec (show ∃ x, a*x+b*p.val.2 = 0 from ⟨_,row p⟩)
  let encode (p : Sol a b c) : Ker a × Ker c :=
    (⟨p.val.1-u p.val.2,by rw [mul_sub,sub_eq_zero]; exact add_right_cancel ((row p).trans (hu p).symm)⟩,
     ⟨p.val.2,congrArg Prod.snd p.property⟩)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective encode
  intro p q h
  have y : p.val.2 = q.val.2 := congrArg (fun w => w.2.val) h
  have x : p.val.1-u p.val.2 = q.val.1-u q.val.2 := congrArg (fun w => w.1.val) h
  rw [y] at x
  exact Subtype.ext (Prod.ext (sub_left_inj.mp x) y)

lemma sharp (a c : ZMod n) :
    Nat.card (Sol a 0 c) = Nat.card (Ker a) * Nat.card (Ker c) := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun p => (⟨p.val.1,by simpa [T] using congrArg Prod.fst p.property⟩,
      ⟨p.val.2,congrArg Prod.snd p.property⟩)
    invFun := fun w => ⟨(w.1.val,w.2.val),by simp [T,w.1.property,w.2.property]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem certificate (n : ℕ) (hn : 1 ≤ n) (a b c : ZMod n) :
    (Function.Bijective (T a b c) ↔ IsUnit a ∧ IsUnit c) ∧
    Nat.card (Sol a b c) ≤ Nat.gcd a.val n * Nat.gcd c.val n ∧
    Nat.card (Sol a 0 c) = Nat.gcd a.val n * Nat.gcd c.val n := by
  have : NeZero n := ⟨by omega⟩
  rw [← Scalar.count n a, ← Scalar.count n c]
  exact ⟨bij a b c, upper a b c, sharp a c⟩

end Arche.Lessons.Astra.ClaimsDevModSequencesShortFiveNotYetRight1.Middle
