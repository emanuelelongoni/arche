import Mathlib
import Arche.Lessons.IterationOne.Reduction
import Arche.Lessons.IterationOne.BezoutSystem
namespace Arche.Lessons.IterationOne.ReductionFibres
open Reduction
open BezoutSystem
noncomputable section
variable (m n : ℕ)
def diff : ZMod m × ZMod n →+ ZMod (m.gcd n) :=
  ((ZMod.castHom (Nat.gcd_dvd_left m n) _).toAddMonoidHom.comp (AddMonoidHom.fst _ _)) -
  ((ZMod.castHom (Nat.gcd_dvd_right m n) _).toAddMonoidHom.comp (AddMonoidHom.snd _ _))

lemma difference (a b : ℤ) : diff m n (↑a,↑b) = ↑a - ↑b := by simp [diff]

/-- x.grp.products.crt.20.solution -/
theorem fibres [NeZero m] [NeZero n] :
    Nat.card (theta m n).range = m.lcm n ∧
    (∀ a b : ℤ, (↑a,↑b) ∈ (theta m n).range ↔ a ≡ b [ZMOD m.gcd n]) ∧
    (∀ k : ℤ, theta m n k = 0 ↔ (↑(m.lcm n) : ℤ) ∣ k) ∧
    Nat.card (theta m n).ker = m.gcd n ∧
    (∀ y ∈ (theta m n).range, Nat.card (↥((theta m n) ⁻¹' {y})) = m.gcd n) ∧
    (∀ a b y : ℤ, Sol m n a b y → ∀ x, Sol m n a b x ↔ x ≡ y [ZMOD m.lcm n]) ∧
    Function.Surjective (diff m n) ∧ (diff m n).ker = (theta m n).range ∧
    Nonempty (((ZMod m × ZMod n) ⧸ (theta m n).range) ≃+ ZMod (m.gcd n)) := by
  have I : ∀ a b : ℤ, (↑a,↑b) ∈ (theta m n).range ↔ a ≡ b [ZMOD m.gcd n] := by
    intro a b
    rw [← (system m n a b).1]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
      exact ⟨k, by simpa [Sol, reduce, ZMod.intCast_eq_intCast_iff] using h⟩
    · rintro ⟨k,h⟩
      exact ⟨k, by simpa [Sol, reduce, ZMod.intCast_eq_intCast_iff] using h⟩
  have K : ∀ k : ℤ, theta m n k = 0 ↔ (↑(m.lcm n) : ℤ) ∣ k := by
    intro k
    simp [reduce, Prod.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd,
      Nat.lcm_dvd_iff]
  have C : Nat.card (theta m n).ker = m.gcd n := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (NeZero.pos m) (NeZero.pos n))
    rw [Nat.gcd_mul_lcm, ← image, AddSubgroup.card_ker_mul_card_range, Nat.card_zmod]
  have F : ∀ y ∈ (theta m n).range, Nat.card (↥((theta m n) ⁻¹' {y})) = m.gcd n := by
    rintro _ ⟨x,rfl⟩
    exact (Nat.card_congr ((theta m n).fiberEquivKer x)).trans C
  have S : Function.Surjective (diff m n) := by
    intro z
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(↑k,↑(0 : ℤ)), by rw [difference]; simp⟩
  have D : (diff m n).ker = (theta m n).range := by
    ext ⟨x,y⟩
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    rw [I, AddMonoidHom.mem_ker, difference, sub_eq_zero, ZMod.intCast_eq_intCast_iff]
  refine ⟨image m n,I,K,C,F,fun a b => (system m n a b).2.1,S,D,?_⟩
  rw [← D]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ S⟩

/-- x.grp.products.crt.20.solution, numerical specializations of fibres. -/
theorem data : [(2,4),(4,6),(6,9),(4,4)].map (fun p : ℕ × ℕ =>
    (p.1.gcd p.2,p.1.lcm p.2,p.1*p.2)) = [(2,4,8),(2,12,24),(3,18,54),(4,4,16)] := by decide
end
end Arche.Lessons.IterationOne.ReductionFibres
