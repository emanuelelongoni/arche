import Arche.Lessons.ClassicalNumbers.Windmills
import Arche.Lessons.ClassicalNumbers.OneModuloFour

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsFixedPoints1.Divisors
noncomputable section

open Arche.Lessons.ClassicalNumbers
open Windmills Finset

def small (n : ℕ) := n.divisorsAntidiagonal.filter fun q => q.1 < q.2
def alone (n : ℕ) := (S n).filter fun v => g v = v

lemma twice (n : ℕ) (ns : ¬ IsSquare n) : n.divisors.card = 2*(small n).card := by
  have eq : (small n).card =
      (n.divisorsAntidiagonal.filter fun q => ¬ q.1 < q.2).card := by
    refine card_bij (fun q _ => q.swap) ?_ (fun _ _ _ _ => Prod.swap_injective) ?_
    · intro q h
      obtain ⟨hq,lt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hq,lt.not_gt⟩
    · intro q h
      obtain ⟨hq,lt⟩ := mem_filter.mp h
      have ne : q.1 ≠ q.2 := by
        intro e
        exact ns ⟨q.2,by rw [← (Nat.mem_divisorsAntidiagonal.mp hq).1,e]⟩
      exact ⟨q.swap,mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hq,
        lt_of_le_of_ne (le_of_not_gt lt) ne.symm⟩,rfl⟩
  have sum := card_filter_add_card_filter_not (s := n.divisorsAntidiagonal) (fun q => q.1 < q.2)
  rw [← eq,← Nat.map_div_right_divisors,card_map] at sum
  exact sum.symm.trans (two_mul _).symm

lemma residues (a b : ℕ) (h : a*b % 4 = 1) : a%4 = b%4 := by
  rw [Nat.mul_mod] at h
  have x := Nat.mod_lt a (by decide : 0 < 4)
  have y := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at *

lemma count (n : ℕ) (h : n % 4 = 1) (ns : ¬ IsSquare n) :
    (alone n).card = n.divisors.card / 2 := by
  have odd : Odd (n : ℤ) := Int.odd_iff.mpr (by omega)
  have sq := mt Int.isSquare_natCast_iff.mp ns
  have shape (x y z : ℤ) (hv : (x,y,z) ∈ alone n) :
      0 < x ∧ 0 < z ∧ x = y ∧ x * (x+4*z) = n := by
    obtain ⟨hm,he⟩ := mem_filter.mp hv
    obtain ⟨hx,hy,hz,e⟩ := mem_S.mp hm
    have xy := (OneModuloFour.fixed_iff odd sq (mem_S.mp hm)).mp he
    exact ⟨hx,hz,xy,by rw [← e,xy]; ring⟩
  rw [twice n ns,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine card_bij (fun v _ => (v.1.toNat,(v.1+4*v.2.2).toNat)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ hv
    obtain ⟨hx,hz,_,e⟩ := shape x y z hv
    rw [small,mem_filter,Nat.mem_divisorsAntidiagonal]
    dsimp
    refine ⟨⟨?_,by omega⟩,by omega⟩
    zify
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ x + 4*z)]
  · rintro ⟨x,y,z⟩ hv ⟨a,b,c⟩ hw e
    obtain ⟨hx,hz,xy,_⟩ := shape x y z hv
    obtain ⟨ha,hc,ab,_⟩ := shape a b c hw
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨a,b⟩ hab
    have ee := Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hab).1
    have lt : a < b := (mem_filter.mp hab).2
    obtain ⟨e,ne⟩ : a*b = n ∧ n ≠ 0 := ee
    have pos : 0 < a := Nat.pos_of_ne_zero (fun ha => ne (by rw [←e,ha,zero_mul]))
    have r := residues a b (by rw [e];exact h)
    let z : ℤ := (b - (a : ℤ))/4
    have hz : 0 < z := by unfold z; omega
    have eb : (b : ℤ) = a + 4*z := by unfold z; omega
    have m : ((a : ℤ), (a : ℤ), z) ∈ S n := by
      refine mem_S.mpr ⟨by omega,by omega,hz,?_⟩
      rw [← e,Nat.cast_mul,eb]
      ring
    refine ⟨(a,a,z),mem_filter.mpr ⟨m,(OneModuloFour.fixed_iff odd sq (mem_S.mp m)).mpr rfl⟩,?_⟩
    simp only [Prod.mk.injEq]
    omega

end
end Arche.Lessons.Astra.ClaimsFixedPoints1.Divisors
