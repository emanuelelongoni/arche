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
    refine card_bij (fun q _ => q.swap) ?_ (fun _ _ _ _ e => Prod.swap_injective e) ?_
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
  rw [← eq] at sum
  change (small n).card + _ = _ at sum
  rw [← Nat.map_div_right_divisors,card_map] at sum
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
lemma general (n : ℕ) (h : n % 4 = 1) (ns : ¬ IsSquare n) :
    (alone n).card = n.divisors.card / 2 ∧
    (Odd (S n).card ↔ Odd (n.divisors.card / 2)) ∧
    (Odd (n.divisors.card / 2) → ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (n : ℤ) = x^2 + y^2) := by
  have inv (v) (hv : v ∈ S n) : g v ∈ S n ∧ g (g v) = v := by
    have sym := OneModuloFour.symmetry (n := (n : ℤ)) (Int.odd_iff.mpr (by omega))
      (mt Int.isSquare_natCast_iff.mp ns) v (mem_S.mp hv)
    exact ⟨mem_S.mpr sym.1,sym.2⟩
  have even := pairs (S n) g (fun v hv => (inv v hv).1) (fun v hv => (inv v hv).2)
  have split := card_filter_add_card_filter_not (s := S n) (fun v => g v = v)
  have parity : Odd (S n).card ↔ Odd (n.divisors.card / 2) := by
    rw [← count n h ns,← split,alone,Nat.odd_iff,Nat.odd_iff]
    rw [Nat.even_iff] at even
    rw [Nat.add_mod,even,add_zero,Nat.mod_mod]
  refine ⟨count n h ns,parity,?_⟩
  intro o
  have ex : ∃ v ∈ S n, f v = v := by
    by_contra! none
    have ev := pairs (S n) f f_maps fun _ _ => rfl
    rw [filter_true_of_mem none] at ev
    exact Nat.not_even_iff_odd.mpr (parity.mpr o) ev
  obtain ⟨⟨x,y,z⟩,hm,fix⟩ := ex
  obtain ⟨hx,hy,hz,e⟩ := mem_S.mp hm
  have yz : y = z := congrArg (fun v => v.2.2) fix
  exact ⟨x,2*y,hx,by omega,by rw [← e,yz]; ring⟩

lemma ways (a b : ℕ) (le : a ≤ b) : a^2 + b^2 = 65 ↔
    (a = 1 ∧ b = 8) ∨ (a = 4 ∧ b = 7) := by
  constructor
  · intro e
    have bound : b ≤ 8 := by nlinarith
    have ha : a ≤ 5 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem certificate :
    (∀ n : ℕ, n % 4 = 1 → ¬ IsSquare n →
      (alone n).card = n.divisors.card / 2 ∧
      (Odd (S n).card ↔ Odd (n.divisors.card / 2)) ∧
      (Odd (n.divisors.card / 2) → ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ (n : ℤ) = x^2 + y^2)) ∧
    (alone 21).card = 2 ∧ (alone 45).card = 3 ∧ (alone 65).card = 2 ∧
    (¬ ∃ x y : ℤ, (21 : ℤ) = x^2 + y^2) ∧ (45 : ℕ) = 6^2 + 3^2 ∧
    (∀ a b : ℕ, a ≤ b → (a^2 + b^2 = 65 ↔ (a = 1 ∧ b = 8) ∨ (a = 4 ∧ b = 7))) := by
  refine ⟨general,?_,?_,?_,OneModuloFour.not_sum,rfl,ways⟩
  all_goals rw [count _ (by decide) (by norm_num)]; decide +kernel

end
end Arche.Lessons.Astra.ClaimsFixedPoints1.Divisors
