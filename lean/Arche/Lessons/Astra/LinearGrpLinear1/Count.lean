import Arche.Lessons.PGroups.ElementaryAbelianClassification
import Arche.Lessons.GroupProofs.ProductsDirect1.ElementaryLinear

/-! The additive group of a finite field and the number of its automorphisms. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.LinearGrpLinear1.Count

open Arche.Lessons.PGroups.ElementaryAbelianClassification
open Arche.Lessons.GroupProofs.ProductsDirect1.ElementaryLinear

universe u

variable {F : Type u} [Field F] [Finite F] {p n : ℕ}

/-- Step 2. A proper factorization of the additive order of one would
give two nonzero elements of the field with product zero. -/
theorem elementary (hp : p.Prime) (hn : 1 ≤ n) (h : Nat.card F = p ^ n) :
    Nonempty (F ≃+ (Fin n → ZMod p)) := by
  let r := addOrderOf (1 : F)
  have hr : 0 < r := addOrderOf_pos _
  have char : CharP F r := CharP.addOrderOf_one _
  have zero : (r : F) = 0 := CharP.cast_eq_zero F r
  have prime : r.Prime := by
    refine Nat.prime_iff_not_exists_mul_eq.mpr ⟨?_, ?_⟩
    · have h1 : r ≠ 1 := by
        intro e
        simp [e] at zero
      omega
    · rintro ⟨s, t, hs, ht, hst⟩
      have hpos : 0 < s * t := hst.symm ▸ hr
      have hz : (s : F) * (t : F) = 0 := by rw [← Nat.cast_mul, hst, zero]
      rcases mul_eq_zero.mp hz with h' | h'
      · exact hs.not_ge (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos)
          ((CharP.cast_eq_zero_iff F r s).mp h'))
      · exact ht.not_ge (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hpos)
          ((CharP.cast_eq_zero_iff F r t).mp h'))
  have kill (x : F) : r • x = 0 := by rw [nsmul_eq_mul, zero, zero_mul]
  have kill' (x : Multiplicative F) : x ^ r = 1 := by
    exact congrArg Multiplicative.ofAdd (kill x.toAdd)
  have : Fact r.Prime := ⟨prime⟩
  obtain ⟨m, ⟨e⟩⟩ := exists_equiv_of_basis kill'
  have powers : p ^ n = r ^ m :=
    h.symm.trans ((Nat.card_congr Multiplicative.ofAdd).trans
      ((Nat.card_congr e.toEquiv).trans (card_power m)))
  have eq : p = r := (Nat.prime_dvd_prime_iff_eq hp prime).mp
    (hp.dvd_of_dvd_pow (powers ▸ dvd_pow_self p (by omega : n ≠ 0)))
  subst p
  obtain rfl := Nat.pow_right_injective prime.two_le powers
  exact ⟨{ toEquiv := e.toEquiv
           map_add' := fun x y => e.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }⟩

/-- Step 3. Conjugate each additive automorphism by the isomorphism of step 2. -/
theorem count (hp : p.Prime) (hn : 1 ≤ n) (h : Nat.card F = p ^ n) :
    Nat.card (F ≃+ F) = ∏ i ∈ Finset.range n, (p ^ n - p ^ i) := by
  obtain ⟨θ⟩ := elementary hp hn h
  let e : (F ≃+ F) ≃ AddAut (Fin n → ZMod p) :=
    { toFun := fun f => θ.symm.trans (f.trans θ)
      invFun := fun g => θ.trans (g.trans θ.symm)
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  have : Fact p.Prime := ⟨hp⟩
  exact (Nat.card_congr e).trans (additive_maps_are_linear p n).2.1

end Arche.Lessons.Astra.LinearGrpLinear1.Count
