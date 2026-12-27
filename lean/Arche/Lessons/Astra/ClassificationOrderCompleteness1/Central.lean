import Mathlib

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Central

open Subgroup

variable {G : Type*} [Group G]

lemma sign (N : Subgroup G) [N.Normal] (hN : Nat.card N = 3)
    {a : G} (ha : a ∈ N) (ho : orderOf a = 3) :
    ∃ ε : G →* ℤˣ, (∀ g, g*a*g⁻¹ = a^(ε g : ℤ)) ∧ ε.ker = centralizer {a} := by
  classical
  have ne : a ≠ 1 := by rintro rfl; simp at ho
  have other : a ≠ a⁻¹ := by
    intro h
    have d := orderOf_dvd_of_pow_eq_one (show a^2 = 1 by rw [sq];exact mul_eq_one_iff_eq_inv.mpr h)
    rw [ho] at d
    exact (by decide : ¬ 3 ∣ 2) d
  have all : ({1,a,a⁻¹} : Set G) = N := by
    have : Finite N := Nat.finite_of_card_ne_zero (by omega)
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · simp [Set.insert_subset_iff,ha]
    · change Nat.card N ≤ _
      rw [hN,Set.ncard_insert_of_notMem,Set.ncard_pair other]
      simp [ne,Ne.symm ne]
  have ex (g : G) : ∃ i : ℤˣ, g*a*g⁻¹ = a^(i : ℤ) := by
    have m : g*a*g⁻¹ ∈ ({1,a,a⁻¹} : Set G) := by
      rw [all]; exact (inferInstance : N.Normal).conj_mem a ha g
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with h|h|h
    · exact (ne (by simpa [mul_assoc] using congrArg (fun z => g⁻¹*z*g) h)).elim
    · exact ⟨1,by simpa⟩
    · exact ⟨-1,by simpa⟩
  choose e he using ex
  have inj : Function.Injective (fun i : ℤˣ => a^(i : ℤ)) := by
    intro i j
    rcases Int.units_eq_one_or i with rfl|rfl <;>
      rcases Int.units_eq_one_or j with rfl|rfl <;> simp [other,Ne.symm other]
  have id : e 1 = 1 := inj (by simpa using (he 1).symm)
  have mul (g h : G) : e (g*h) = e g * e h := by
    apply inj
    change a^(e (g*h) : ℤ) = a^((e g : ℤ)*(e h : ℤ))
    rw [← he, mul_inv_rev, zpow_mul,← he]
    calc
      _ = MulAut.conj g (h*a*h⁻¹) := by simp [mul_assoc]
      _ = _ := by rw [he h,map_zpow];rfl
  let ε : G →* ℤˣ := ⟨⟨e,id⟩,mul⟩
  refine ⟨ε,he,?_⟩
  ext g
  rw [MonoidHom.mem_ker,mem_centralizer_singleton_iff,Commute,SemiconjBy,
    ← mul_inv_eq_iff_eq_mul,he]
  change e g = 1 ↔ a^(e g : ℤ) = a
  exact ⟨fun h => by rw [h]; simp,fun h => inj (by simpa using h)⟩

theorem six (hG : Nat.card G = 12) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 3) :
    ∃ c : G, orderOf c = 6 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' 3 (show 3 ∣ Nat.card N by rw [hN])
  have oa : orderOf (a : G) = 3 := by rwa [Subgroup.orderOf_coe]
  obtain ⟨ε,_,hk⟩ := sign N hN a.property oa
  have h := Subgroup.card_ker_mul_card_range ε
  rw [hG,hk] at h
  have bound := Nat.card_le_card_of_injective ε.range.subtype ε.range.subtype_injective
  rw [show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card];decide] at bound
  have pos : 0 < Nat.card ε.range := Nat.card_pos
  have cases : Nat.card (centralizer {(a : G)}) = 12 ∨ Nat.card (centralizer {(a : G)}) = 6 := by
    rcases (show Nat.card ε.range = 1 ∨ Nat.card ε.range = 2 by omega) with e|e <;>
      rw [e] at h <;> omega
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2
    (show 2 ∣ Nat.card (centralizer {(a : G)}) by omega)
  have oz : orderOf (z : G) = 2 := by rwa [Subgroup.orderOf_coe]
  have comm : Commute (a : G) (z : G) := (mem_centralizer_singleton_iff.mp z.property).symm
  exact ⟨(a : G)*(z : G),by rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime,oa,oz]
                            · rw [oa,oz];decide⟩

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Central
