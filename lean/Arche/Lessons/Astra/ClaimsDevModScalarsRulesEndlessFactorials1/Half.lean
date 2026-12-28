import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Half
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def halve (x : A) := ((Nat.card A + 1) / 2) • x

lemma twice (h : Odd (Nat.card A)) (x : A) : (2:ℕ) • halve x = x := by
  obtain ⟨k,hk⟩ := h
  rw [halve, ← mul_smul, show 2*((Nat.card A+1)/2) = Nat.card A+1 by omega,
    add_smul, card_nsmul_eq_zero', one_smul, zero_add]

lemma onlyHalf (h : Odd (Nat.card A)) (x y : A) : (2:ℕ) • y = x ↔ y = halve x := by
  constructor
  · rintro rfl
    unfold halve
    rw [← mul_smul, mul_comm,mul_smul]
    exact (twice h y).symm
  · rintro rfl
    exact twice h x

lemma obstruction (N : ℤ) : ∃ n : ℕ, 0 < n ∧ Odd n ∧
    (2:ℕ) • (N • (1 : ZMod n)) ≠ 1 := by
  let n := 2 * (2*N-1).natAbs + 1
  refine ⟨n,by unfold n;omega,⟨_,rfl⟩,?_⟩
  intro h
  have eq : ((2*N-1:ℤ) : ZMod n) = 0 := by
    push_cast
    simpa [nsmul_eq_mul,zsmul_eq_mul,sub_eq_zero] using h
  have he := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq) (by omega)
  simp only [Int.natAbs_natCast] at he
  unfold n at he
  omega

theorem certificate (h : Odd (Nat.card A)) (x : A) :
    (∀ y : A, (2:ℕ) • y = x ↔ y = ((Nat.card A+1)/2) • x) ∧
    (∀ f : A →+ B, Odd (Nat.card B) → f (halve x) = halve (f x)) ∧
    ¬ ∃ N : ℤ, ∀ (G : Type) [AddCommGroup G] [Finite G], Odd (Nat.card G) →
      ∀ a : G, (2:ℕ) • (N • a) = a := by
  refine ⟨onlyHalf h x,fun f hb => (onlyHalf hb _ _).mp ?_,?_⟩
  · rw [← map_nsmul,twice h]
  · rintro ⟨N,hN⟩
    obtain ⟨n,hn,ho,ne⟩ := obstruction N
    letI : NeZero n := ⟨hn.ne'⟩
    exact ne (hN (ZMod n) (by rwa [Nat.card_zmod]) 1)

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Half
