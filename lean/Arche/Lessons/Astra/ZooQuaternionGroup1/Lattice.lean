import Mathlib

namespace Arche.Lessons.Astra.ZooQuaternionGroup1.Lattice
open QuaternionGroup Subgroup

/-- Coordinates as in 'Arche.Lessons.Next.N11Portraits.QuaternionBody.matrixModel'. -/
abbrev Q := QuaternionGroup 2
abbrev z : Q := a 2
abbrev A : Q := a 1
abbrev B : Q := xa 0
abbrev C : Q := xa 3
abbrev Z := zpowers z

lemma size : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card]; exact QuaternionGroup.card

lemma casesQ (x : Q) :
    x = 1 ∨ x = z ∨ x = A ∨ x = A⁻¹ ∨ x = B ∨ x = B⁻¹ ∨ x = C ∨ x = C⁻¹ := by
  rcases x with (i | i) <;> change Fin 4 at i <;> fin_cases i <;> decide

lemma oz : orderOf z = 2 := orderOf_eq_prime (by decide) (by decide)
lemma oa : orderOf A = 4 := orderOf_a_one
lemma ob : orderOf B = 4 := orderOf_xa _
lemma oc : orderOf C = 4 := orderOf_xa _

lemma four {x : Q} (h : x ≠ 1) (hz : x ≠ z) : orderOf x = 4 ∧ x^2 = z := by
  rcases casesQ x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · contradiction
  all_goals exact ⟨by simp only [orderOf_inv,oa,ob,oc], by decide⟩

lemma only_two (x : Q) : orderOf x = 2 ↔ x = z := by
  refine ⟨fun ho => ?_,fun h => h.symm ▸ oz⟩
  by_contra hn
  have one : x ≠ 1 := fun e => by rw [e,orderOf_one] at ho; contradiction
  have := (four one hn).1
  omega

lemma zcard : Nat.card Z = 2 := (Nat.card_zpowers z).trans oz

lemma zmem (H : Subgroup Q) (h : H ≠ ⊥) : z ∈ H := by
  obtain ⟨x,hx,h1⟩ := Subgroup.exists_mem_ne_one_of_ne_bot h
  by_cases hz : x = z
  · exact hz ▸ hx
  rw [← (four h1 hz).2]
  exact H.pow_mem hx 2

lemma zset (x : Q) : x ∈ Z ↔ x = 1 ∨ x = z := by
  rw [mem_zpowers_iff_mem_range_orderOf,oz,Finset.mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [Finset.mem_range] at hk
    interval_cases k <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,pow_zero _⟩
    · exact ⟨1,by decide,pow_one _⟩

lemma fourset {x : Q} (ho : orderOf x = 4) (y : Q) :
    y ∈ zpowers x ↔ y = 1 ∨ y = z ∨ y = x ∨ y = x⁻¹ := by
  have hn : x ≠ 1 := fun h => by rw [h,orderOf_one] at ho; contradiction
  have hz : x ≠ z := fun h => by rw [h,oz] at ho; contradiction
  have sq := (four hn hz).2
  have cube : x^3 = x⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,← pow_succ,← ho,pow_orderOf_eq_one]
  rw [mem_zpowers_iff_mem_range_orderOf,ho,Finset.mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [Finset.mem_range] at hk
    interval_cases k <;> simp [sq,cube]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,by decide,pow_zero _⟩
    · exact ⟨2,by decide,sq⟩
    · exact ⟨1,by decide,pow_one _⟩
    · exact ⟨3,by decide,cube⟩

lemma sizes (H : Subgroup Q) :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨ Nat.card H = 8 := by
  have h := H.card_subgroup_dvd_card
  rw [size] at h
  obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card H ∣ 2^3 from h)
  interval_cases k <;> simp [eq]

lemma middle (H : Subgroup Q) (h : Nat.card H = 4) :
    H = zpowers A ∨ H = zpowers B ∨ H = zpowers C := by
  have hn : ¬ H ≤ Z := fun he => by
    have := card_le_of_le he
    rw [h,zcard] at this
    contradiction
  obtain ⟨x,hx,hz⟩ := Set.not_subset.mp hn
  rw [SetLike.mem_coe,zset,not_or] at hz
  have eq : zpowers x = H := eq_of_le_of_card_ge (zpowers_le.mpr hx)
    (by rw [Nat.card_zpowers,(four hz.1 hz.2).1,h])
  rw [← eq]
  rcases casesQ x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [zpowers_inv,not_true_eq_false,false_and,true_or,or_true]

lemma classify (H : Subgroup Q) :
    H = ⊥ ∨ H = Z ∨ H = zpowers A ∨ H = zpowers B ∨ H = zpowers C ∨ H = ⊤ := by
  rcases sizes H with h | h | h | h
  · exact Or.inl (eq_bot_of_card_eq h)
  · have ne : H ≠ ⊥ := fun e => by rw [e,card_bot] at h; contradiction
    exact Or.inr (Or.inl (eq_of_le_of_card_ge (zpowers_le.mpr (zmem H ne))
      (by rw [h,zcard])).symm)
  · have := middle H h
    tauto
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_top_of_card_eq (h.trans size.symm))))))

end Arche.Lessons.Astra.ZooQuaternionGroup1.Lattice
