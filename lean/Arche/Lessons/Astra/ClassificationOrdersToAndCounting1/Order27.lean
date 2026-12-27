import Arche.Lessons.Astra.PgroupsOrderPCubed1.Classification

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Order27
open Arche.Lessons.PGroups Arche.Lessons.Astra.PgroupsOrderPCubed1
open Subgroup CyclicIndexNormalForm HeisenbergRecognition PSquaredByPRecognition
open scoped commutatorElement

variable {G : Type*} [Group G] {a b : G}

private theorem data (card : Nat.card G = 3 ^ 3) (nab : Shared.NC G)
    (ha : orderOf a = 9) (hb : b ∉ zpowers a) : ∃ r s, IsPair 3 3 a b r s := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; decide)
  have idx := Omega.center_index card nab
  have hz : center G = zpowers (a ^ 3) := by
    symm
    apply eq_of_le_of_card_ge (zpowers_le.mpr (CentralQuotientPSquared.pow_mem idx a))
    rw [Omega.center_card card nab, Nat.card_zpowers,
      orderOf_pow_of_dvd (by decide : 3 ≠ 0) (by rw [ha]; decide), ha]
  have le : center G ≤ zpowers a := hz ▸ zpowers_le.mpr (pow_mem (mem_zpowers _) _)
  have normalA : (zpowers a).Normal := by
    constructor
    intro x hx y
    have h : ⁅y,x⁆ ∈ commutator G := commutator_mem_commutator (mem_top _) (mem_top _)
    have := (zpowers a).mul_mem (le (CentralQuotientPSquared.derived_le idx h)) hx
    simpa [commutatorElement_def] using this
  obtain ⟨r,hr⟩ := mem_zpowers_iff.mp (normalA.conj_mem a (mem_zpowers a) b)
  obtain ⟨s,hs⟩ := mem_zpowers_iff.mp (le (CentralQuotientPSquared.pow_mem idx b))
  exact ⟨r,s,ha,hb,hr.symm,hs.symm⟩

private theorem normalize (card : Nat.card G = 3 ^ 3) (nab : Shared.NC G)
    (ha : orderOf a = 9) (hb : b ∉ zpowers a) :
    ∃ c s, IsPair 3 3 a c 4 s ∧ (c = b ∨ c = b ^ 2) := by
  obtain ⟨r,s,h⟩ := data card nab ha hb
  have hr := admissible h
  have ne := CyclicMaximalSubgroup.not_one (by decide) card nab h
  have cases : ∀ x : ZMod 9, x ^ 3 = 1 → x ≠ 1 → x = 4 ∨ x = 7 := by decide
  have eq : (r : ZMod 9) ^ 3 = 1 := by
    simpa using cast_pow hr
  have ne' : (r : ZMod 9) ≠ 1 := by
    rw [Ne, ← Int.cast_one (R := ZMod 9), ZMod.intCast_eq_intCast_iff]
    exact ne
  rcases cases r eq ne' with t | t
  · have er : r ≡ 4 [ZMOD ((9 : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; norm_num; exact t
    exact ⟨b,s,CyclicMaximalSubgroup.congr_data h er (Int.ModEq.refl _),Or.inl rfl⟩
  · have er : r ≡ 7 [ZMOD ((9 : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; norm_num; exact t
    have sq := power (by decide) card h (j := 2) (by decide)
    exact ⟨b ^ 2,_,CyclicMaximalSubgroup.congr_data sq
      ((er.pow 2).trans (by decide)) (Int.ModEq.refl _),Or.inr rfl⟩

private theorem finish (card : Nat.card G = 3 ^ 3) {s : ℤ}
    (h : IsPair 3 3 a b 4 s) (cube : b ^ 3 = 1) : Nonempty (G ≃* PSquaredByPRecognition.Model 3) := by
  have ob : orderOf b = 3 := orderOf_eq_prime cube fun e => h.out (e ▸ (zpowers a).one_mem)
  have act : b * a * b⁻¹ = a ^ (1 + 3 : ℕ) := by rw [h.act, ← zpow_natCast]; norm_num
  obtain ⟨e,_⟩ := (recognition card h.order ob act).2.2
  exact ⟨e⟩

/-- Shifting on the right by a power of a gives the coefficient
4 + 16 + 64 = 84 on cubing. -/
private theorem correction {s : ℤ} (h : IsPair 3 3 a b 4 s) (i : ℤ) :
    IsPair 3 3 a (b * a ^ i) 4 (84 * i + s) := by
  have e := pow_mul_zpow h.act 1 i
  rw [pow_one,pow_one] at e
  rw [e]
  have h' := shift h (i * 4)
  rw [show i * 4 * ∑ j ∈ Finset.range 3, (4 : ℤ) ^ j + s = 84 * i + s by
      norm_num [Finset.sum_range_succ]; ring] at h'
  exact h'

theorem twist (card : Nat.card G = 27) (nab : ¬ ∀ x y : G, x * y = y * x)
    (elem : ∃ x : G, orderOf x = 9) : Nonempty (G ≃* PSquaredByPRecognition.Model 3) := by
  obtain ⟨a,ha⟩ := elem
  have out : ∃ y : G, y ∉ zpowers a := by
    by_contra! h
    have he : zpowers a = ⊤ := eq_top_iff.mpr fun y _ => h y
    have := Nat.card_zpowers a
    rw [he,card_top,card,ha] at this
    contradiction
  obtain ⟨y,hy⟩ := out
  obtain ⟨b,s,h,-⟩ := normalize card nab ha hy
  have div := (admissible h).2
  change s * 3 % 9 = 0 at div
  obtain ⟨k,rfl⟩ : ∃ k, s = 3 * k := ⟨s / 3, by omega⟩
  have corrected := correction h (-k)
  apply finish card corrected
  rw [corrected.pow, ← zpow_zero a, zpow_eq_iff h.order]
  change (84 * -k + 3 * k) % 9 = 0
  omega
