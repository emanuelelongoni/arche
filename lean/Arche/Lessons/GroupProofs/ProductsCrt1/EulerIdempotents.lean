import Arche.Lessons.GroupProofs.ProductsCrt1.Shared
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsCrt1.EulerIdempotents

open Shared

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `z i = M / m i`, the product of the other moduli. -/
def others (m : ι → ℕ) (i : ι) : ℕ := ∏ j ∈ Finset.univ.erase i, m j

/-- `y i = z i ^ φ(m i)`. -/
def eulerPower (m : ι → ℕ) (i : ι) : ℕ := others m i ^ (m i).totient

theorem mul_others (m : ι → ℕ) (i : ι) : m i * others m i = ∏ j, m j :=
  Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)

/-- Euler's theorem: `y i ≡ 1` modulo `m i`. -/
theorem eulerPower_self (m : ι → ℕ) (co : Pairwise fun i j => (m i).Coprime (m j)) (i : ι) :
    (eulerPower m i : ℤ) ≡ 1 [ZMOD (m i : ℤ)] := by
  have h : (others m i).Coprime (m i) :=
    Nat.Coprime.prod_left fun j hj => co (Finset.ne_of_mem_erase hj)
  exact_mod_cast Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient h)

/-- `y i ≡ 0` modulo the other moduli, because `φ(m i) ≥ 1`. -/
theorem eulerPower_other (m : ι → ℕ) {i j : ι} (hi : 1 ≤ m i) (ne : j ≠ i) :
    (eulerPower m i : ℤ) ≡ 0 [ZMOD (m j : ℤ)] := by
  apply Int.modEq_zero_iff_dvd.mpr
  apply Int.natCast_dvd_natCast.mpr
  have hd : m j ∣ others m i :=
    Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ j⟩)
  exact hd.trans (dvd_pow_self _ (Nat.totient_pos.mpr hi).ne')

/-- The combination `∑ a i * y i` solves the system. -/
theorem explicit_solution (m : ι → ℕ) (pos : ∀ i, 1 ≤ m i)
    (co : Pairwise fun i j => (m i).Coprime (m j)) (a : ι → ℤ) (i : ι) :
    ∑ j, a j * (eulerPower m j : ℤ) ≡ a i [ZMOD (m i : ℤ)] := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have rest : ∑ j ∈ Finset.univ.erase i, a j * (eulerPower m j : ℤ) ≡ 0 [ZMOD (m i : ℤ)] := by
    apply Int.modEq_zero_iff_dvd.mpr
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _
    exact Int.modEq_zero_iff_dvd.mp
      (eulerPower_other m (pos j) (Finset.ne_of_mem_erase hj).symm)
  simpa using ((eulerPower_self m co i).mul_left (a i)).add rest

/-- Certifies `grp.products.crt-congruences.proof-euler-idempotents`: for pairwise coprime positive
moduli the reduction map is an isomorphism, and every system of congruences has a solution, unique
modulo the product. -/
theorem crt_by_euler_powers (m : ι → ℕ) (pos : ∀ i, 1 ≤ m i)
    (co : Pairwise fun i j => (m i).Coprime (m j)) :
    ReductionIsIso m ∧ SolvableInOneClass m := by
  have solvable : SolvableInOneClass m := by
    intro a
    refine ⟨∑ j, a j * (eulerPower m j : ℤ), fun y => ⟨fun hy => ?_, fun hy i => ?_⟩⟩
    · apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      rw [Nat.cast_prod]
      refine Fintype.prod_dvd_of_coprime (fun i j ne => (co ne).isCoprime) fun i => ?_
      exact Int.modEq_iff_dvd.mp ((explicit_solution m pos co a i).trans (hy i).symm)
    · exact (hy.of_dvd (Int.natCast_dvd_natCast.mpr
        (Finset.dvd_prod_of_mem m (Finset.mem_univ i)))).trans (explicit_solution m pos co a i)
  exact ⟨reductionIsIso_of_solvable m solvable, solvable⟩

end Arche.Lessons.GroupProofs.ProductsCrt1.EulerIdempotents
