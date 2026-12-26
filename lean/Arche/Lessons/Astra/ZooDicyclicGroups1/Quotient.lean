import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations1.DicyclicQuotient
import Arche.Lessons.PGroups.CentralQuotientPSquared

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Quotient

open Arche.Lessons.GroupProofs.FreePresentations1.DicyclicQuotient
open Subgroup SemidirectProduct
variable {n : ℕ}

lemma ox (n : ℕ) : orderOf (x n) = 2*n := by
  rw [x,orderOf_injective _ inl_injective]
  exact ZMod.addOrderOf_one _

lemma oy (n : ℕ) : orderOf (y n) = 4 := by
  rw [y,orderOf_injective _ inr_injective]
  exact ZMod.addOrderOf_one _

lemma forms (hn : 1 ≤ n) : Function.Bijective
    (fun ij : Fin (2*n) × Fin 4 => x n ^ ij.1.val * y n ^ ij.2.val) := by
  apply Function.Surjective.bijective_of_nat_card_le
  · intro k
    obtain ⟨i,j,rfl⟩ := exists_form n hn k
    refine ⟨(⟨i % (2*n), Nat.mod_lt _ (by omega)⟩,⟨j % 4, Nat.mod_lt _ (by decide)⟩),?_⟩
    exact congrArg₂ (· * ·) (by simpa only [ox] using pow_mod_orderOf (x n) i)
      (by simpa only [oy] using pow_mod_orderOf (y n) j)
  · rw [card_K,Nat.card_prod,Nat.card_fin,Nat.card_fin]
    omega

lemma central (hn : 1 ≤ n) {k : K n} (a : Commute (x n) k) (b : Commute (y n) k) :
    k ∈ center (K n) := by
  apply mem_center_iff.mpr
  intro u
  obtain ⟨i,j,rfl⟩ := exists_form n hn u
  exact ((a.pow_left i).mul_left (b.pow_left j)).eq

lemma half (hn : 1 ≤ n) : x n ^ n ∈ center (K n) :=
  central hn ((Commute.refl _).pow_right _) (y_comm n)

lemma square (hn : 1 ≤ n) : y n ^ 2 ∈ center (K n) :=
  central hn (x_comm n) ((Commute.refl _).pow_right _)

lemma half_ne (hn : 1 ≤ n) : x n ^ n ≠ 1 := by
  rw [Ne,← orderOf_dvd_iff_pow_eq_one,ox]
  exact Nat.not_dvd_of_pos_of_lt hn (by omega)

lemma square_ne (n : ℕ) : y n ^ 2 ≠ 1 := by
  rw [Ne,← orderOf_dvd_iff_pow_eq_one,oy]
  decide

lemma sep (n i : ℕ) : x n ^ i ≠ y n ^ 2 := by
  intro e
  apply square_ne n
  have a := congrArg SemidirectProduct.right e
  rw [x,y,← map_pow,← map_pow,right_inl,right_inr] at a
  rw [y,← map_pow,← a,map_one]

lemma centre (hn : 2 ≤ n) :
    (center (K n) : Set (K n)) = {1,x n ^ n,y n ^ 2,z n} := by
  have pos : 1 ≤ n := by omega
  have ny : y n ∉ center (K n) := by
    intro h
    have e := conj_x n
    rw [← mem_center_iff.mp h (x n),mul_inv_cancel_right] at e
    have d := orderOf_dvd_of_pow_eq_one (show x n ^ 2 = 1 by rw [sq]; exact inv_eq_iff_mul_eq_one.mp e.symm)
    rw [ox] at d
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) d
  ext u
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,rfl⟩ := (forms pos).2 u
    change x n ^ i.val * y n ^ j.val ∈ center (K n) at h
    have c := mem_center_iff.mp h (y n)
    rw [← mul_assoc,mul_assoc (x n ^ i.val),← ((Commute.refl (y n)).pow_right j.val).eq,
      ← mul_assoc] at c
    have e : y n * x n ^ i.val * (y n)⁻¹ = x n ^ i.val :=
      mul_inv_eq_iff_eq_mul.mpr (mul_right_cancel c)
    rw [← conj_pow,conj_x,inv_pow,inv_eq_iff_mul_eq_one,← pow_add,← two_mul,
      ← orderOf_dvd_iff_pow_eq_one,ox] at e
    obtain ⟨r,hr⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) e
    have ir : i.val = 0 ∨ i.val = n := by
      have : r < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hr]; omega)
      interval_cases r <;> simp [hr]
    have ci : x n ^ i.val ∈ center (K n) := by
      rcases ir with h|h <;> rw [h]
      · simp
      · exact half pos
    have cj := (center (K n)).mul_mem_cancel_left ci |>.mp h
    have jr : j.val = 0 ∨ j.val = 2 := by
      fin_cases j <;> norm_num at cj ⊢
      · exact ny cj
      · rw [pow_succ] at cj
        exact ny (((center (K n)).mul_mem_cancel_left (square pos)).mp cj)
    change x n ^ i.val * y n ^ j.val ∈ _
    rcases ir with e|e <;> rcases jr with f|f <;> simp [e,f,z]
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact one_mem _
    · exact half pos
    · exact square pos
    · exact mul_mem (half pos) (square pos)

lemma klein (hn : 2 ≤ n) : Nonempty (center (K n) ≃*
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have pos : 1 ≤ n := by omega
  have card : Nat.card (center (K n)) = 2 ^ 2 := by
    change Nat.card ↥(center (K n) : Set (K n)) = _
    rw [Nat.card_coe_set_eq, centre hn]
    have hx := half_ne pos
    have hy := square_ne n
    have hz : z n ≠ 1 := by rw [Ne,← orderOf_eq_one_iff,order_z]; decide
    have xz : x n ^ n ≠ z n := fun h => hy (mul_left_cancel (h.symm.trans (mul_one _).symm))
    have yz : y n ^ 2 ≠ z n := fun h => hx (mul_right_cancel (h.symm.trans (one_mul _).symm))
    rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hx,Ne.symm hy,Ne.symm hz]),
      Set.ncard_insert_of_notMem (by simp [sep,xz]),
      Set.ncard_insert_of_notMem (by simp [yz]),Set.ncard_singleton]
    decide
  let _ : CommGroup (center (K n)) := { (inferInstance : Group (center (K n))) with
    mul_comm := fun a b => Subtype.ext (mem_center_iff.mp b.property a) }
  apply Arche.Lessons.PGroups.CentralQuotientPSquared.plane card
  rintro ⟨u,hu⟩
  apply Subtype.ext
  change u ^ 2 = 1
  change u ∈ (center (K n) : Set (K n)) at hu
  rw [centre hn] at hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact one_pow _
  · rw [← pow_mul,mul_comm n 2,x_pow]
  · exact (pow_mul (y n) 2 2).symm.trans (y_pow _)
  · exact orderOf_dvd_iff_pow_eq_one.mp (order_z n).dvd

lemma small : IsMulCommutative (K 1) := by
  apply center_eq_top_iff.mp
  apply (center (K 1)).eq_top_iff'.mpr
  have a : x 1 ∈ center (K 1) := by simpa using half (n := 1) le_rfl
  have b : y 1 ∈ center (K 1) :=
    central le_rfl (mem_center_iff.mp a _).symm (Commute.refl _)
  intro k
  obtain ⟨i,j,rfl⟩ := exists_form _ le_rfl k
  exact mul_mem (pow_mem a i) (pow_mem b j)

lemma mem_Z (n : ℕ) (u : K n) : u ∈ Z n ↔ u = 1 ∨ u = z n := by
  classical
  constructor
  · intro h
    have hf : IsOfFinOrder (z n) := orderOf_pos_iff.mp (by rw [order_z]; decide)
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (hf.mem_zpowers_iff_mem_range_orderOf.mp h)
    rw [Finset.mem_range,order_z] at hi
    interval_cases i <;> simp [← e]
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact mem_zpowers _

lemma quotientOrder {G : Type*} [Group G] {H : Subgroup G} [H.Normal] (a : G)
    (sep : ∀ i : ℕ, a ^ i ∈ H → a ^ i = 1) :
    orderOf (a : G ⧸ H) = orderOf a := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    exact (QuotientGroup.eq_one_iff _).mpr (show a ^ orderOf a ∈ H by simp)
  · apply orderOf_dvd_of_pow_eq_one
    exact sep _ ((QuotientGroup.eq_one_iff _).mp (pow_orderOf_eq_one (a : G ⧸ H)))

theorem certificate (hn : 1 ≤ n) :
    Nat.card (K n) = 8 * n ∧ orderOf (x n) = 2*n ∧ orderOf (y n) = 4 ∧
    y n * x n * (y n)⁻¹ = (x n)⁻¹ ∧
    Function.Bijective (fun ij : Fin (2*n) × Fin 4 => x n ^ ij.1.val * y n ^ ij.2.val) ∧
    (2 ≤ n → (center (K n) : Set (K n)) = {1,x n ^ n,y n ^ 2,z n} ∧
      Nonempty (center (K n) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (n = 1 → IsMulCommutative (K n)) ∧
    (∀ u, u ∈ Z n ↔ u = 1 ∨ u = z n) ∧ Z n ≤ center (K n) ∧ Nat.card (Z n) = 2 ∧
    (letI := Z_normal n hn
     let a := (x n : K n ⧸ Z n)
     let b := (y n : K n ⧸ Z n)
     Nat.card (K n ⧸ Z n) = 4*n ∧ orderOf a = 2*n ∧ orderOf b = 4 ∧
       b * a * b⁻¹ = a⁻¹ ∧ a ^ n = b ^ 2 ∧ Subgroup.closure {a,b} = ⊤) := by
  refine ⟨card_K n, ox n,oy n,conj_x n,forms hn,fun h => ⟨centre h,klein h⟩,
    fun e => e.symm ▸ small, mem_Z n, zpowers_le.mpr (mul_mem (half hn) (square hn)),
    (Nat.card_zpowers _).trans (order_z n),?_⟩
  letI := Z_normal n hn
  let q := QuotientGroup.mk' (Z n)
  refine ⟨card_quotient n, (quotientOrder (H := Z n) (x n) ?_).trans (ox n),
    (quotientOrder (H := Z n) (y n) ?_).trans (oy n),?_,?_,?_⟩
  · intro i h
    apply ((mem_Z n _).mp h).resolve_right
    intro e
    have a := congrArg SemidirectProduct.right e
    rw [z,x,y,← map_pow,← map_pow,← map_pow,mul_right,right_inl,right_inl,right_inr,one_mul] at a
    apply square_ne n
    rw [y,← map_pow,← a,map_one]
  · intro i h
    apply ((mem_Z n _).mp h).resolve_right
    intro e
    have a := congrArg SemidirectProduct.left e
    rw [z,x,y,← map_pow,← map_pow,← map_pow,mul_left,left_inr,left_inl,left_inr,map_one,mul_one] at a
    apply half_ne hn
    rw [x,← map_pow,← a,map_one]
  · change q (y n) * q (x n) * (q (y n))⁻¹ = (q (x n))⁻¹
    rw [← map_inv,← map_mul,← map_mul,conj_x,map_inv]
  · have eq : q (x n) ^ n * q (y n) ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (mem_zpowers (z n))
    have inv : q (y n) ^ 2 * q (y n) ^ 2 = 1 := by rw [← pow_add,← map_pow,y_pow,map_one]
    exact (eq_inv_of_mul_eq_one_left eq).trans (inv_eq_of_mul_eq_one_left inv)
  · apply (eq_top_iff' _).mpr
    intro u
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (Z n) u
    obtain ⟨i,j,rfl⟩ := exists_form n hn k
    rw [map_mul,map_pow,map_pow]
    exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
      (pow_mem (subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)

end Arche.Lessons.Astra.ZooDicyclicGroups1.Quotient
