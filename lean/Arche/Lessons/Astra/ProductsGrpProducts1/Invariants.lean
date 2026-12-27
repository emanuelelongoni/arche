import Arche.Lessons.Astra.ProductsGrpProducts1.Centre
import Arche.Lessons.Astra.ProductsGrpProducts1.Kernel
import Arche.Lessons.Astra.ProductsGrpProducts1.Projection
import Mathlib
namespace Arche.Lessons.Astra.ProductsGrpProducts1.Invariants
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem certificate (a b : G) (n m d : ℕ) (t : ℤ)
    (hn : 0 < n) (hm : 0 < m) (ha : orderOf a = n) (hb : orderOf b = m)
    (rel : b * a * b⁻¹ = a ^ t)
    (form : ∀ x : G, ∃ i j : ℤ, x = a ^ i * b ^ j)
    (uniq : ∀ i j k l : ℤ, a ^ i * b ^ j = a ^ k * b ^ l →
      (i : ZMod n) = k ∧ (j : ZMod m) = l)
    (hd : IsLeast {r : ℕ | 0 < r ∧ (t : ZMod n)^r = 1} d) :
    let u := Int.gcd n (t-1)
    commutator G = Subgroup.zpowers (a ^ (t-1)) ∧
    Nat.card (commutator G) = n / u ∧
    Nonempty (Group.Abelianization G ≃* Multiplicative (ZMod u) × Multiplicative (ZMod m)) ∧
    (∀ x : G, ∃ (i : ℤ) (j : ℕ), x = a^i * b^j) ∧
    ∀ (i : ℤ) (j : ℕ), a^i * b^j ∈ Subgroup.center G ↔ (n : ℤ) ∣ i*(t-1) ∧ d ∣ j := by
  have conj (j : ℕ) : b^j * a * (b^j)⁻¹ = a ^ (t^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, mul_inv_rev]
      calc
        _ = b^j * (b * a * b⁻¹) * (b^j)⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [rel, ← conj_zpow, ih, ← zpow_mul]
  have mul (i : ℤ) (j : ℕ) (k l : ℤ) :
      a ^ i * b ^ j * (a ^ k * b ^ l) = a ^ (i + t^j*k) * b ^ ((j:ℤ)+l) := by
    rw [zpow_add, zpow_add, zpow_natCast, zpow_mul, ← conj j, conj_zpow]
    simp [mul_assoc]
  obtain ⟨F, onto, coords⟩ := Projection.projection a b n m t hn hm form uniq mul hb
  obtain ⟨hk, he, hc⟩ := Kernel.kernel a b n m t hn hm ha hb form F coords
  have eq : commutator G = F.ker := by
    refine le_antisymm (Group.Abelianization.commutator_le_ker F) ?_
    rw [hk, he, Subgroup.zpowers_le]
    have h : ⁅b,a⁆ = a ^ (t-1) := by
      rw [commutatorElement_def, rel, zpow_sub, zpow_one]
    rw [← h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a)
  have derived := eq.trans (hk.trans he)
  have reps (x : G) : ∃ (i : ℤ) (j : ℕ), x = a^i * b^j := by
    obtain ⟨i,j,rfl⟩ := form x
    refine ⟨i, (j % (orderOf b : ℤ)).toNat, ?_⟩
    have pos : (orderOf b : ℤ) ≠ 0 := by rw [hb]; omega
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ pos), zpow_mod_orderOf]
  refine ⟨derived, by rw [derived]; exact hc, ?_, reps, Centre.centre a b n d t ha form mul hd⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq eq).trans
    (QuotientGroup.quotientKerEquivOfSurjective F onto)⟩
end Arche.Lessons.Astra.ProductsGrpProducts1.Invariants
