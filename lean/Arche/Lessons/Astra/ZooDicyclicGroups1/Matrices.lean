import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Matrices

open Arche.Lessons.GroupProofs
open FreePresentations2.Shared FreePresentations1.Shared FreePresentations1.Dicyclic
open FreePresentations1.DicyclicMatrices Matrix

noncomputable section

variable {n : ℕ}

private lemma enumerate (hn : 1 ≤ n) {G : Type*} [Group G] {x y : G}
    (gen : Subgroup.closure {x,y} = ⊤)
    (hx : x ^ (2*n) = 1) (hy : y ^ 2 = x ^ n) (conj : y * x * y⁻¹ = x⁻¹) :
    Function.Surjective (fun z : Fin (2*n) × Fin 2 => x ^ z.1.val * y ^ z.2.val) := by
  let φ : Fin 2 → G := ![x,y]
  intro g
  obtain ⟨w, rfl⟩ := surjective_val (φ := φ) (by rw [range_two]; exact gen) g
  obtain ⟨i, hi, j, hj, h⟩ := collect hn φ hx hy conj w
  exact ⟨(⟨i,hi⟩,⟨j,hj⟩), h.symm⟩

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def standard (n : ℕ) (y : M n) : Prop :=
  IsDicyclic n (pair n 0) y ∧
  Function.Bijective (fun z : Fin (2*n) × Fin 2 => pair n 0 ^ z.1.val * y ^ z.2.val) ∧
  ∀ i : ℕ, (↑(A n ^ i * y.val) : Mat) 0 0 = 0 ∧ (↑(A n ^ i * y.val) : Mat) 1 1 = 0

set_option maxHeartbeats 600000 in
theorem certificate (hn : 1 ≤ n) :
    IsPrimitiveRoot (ζ n) (2*n) ∧ ζ n ^ n = -1 ∧
    (∀ i : ℕ, (↑(A n ^ i) : Mat) = !![ζ n ^ i, 0; 0, (ζ n ^ i)⁻¹]) ∧
    (∀ g : M n, (g.val.val : Mat).det = 1) ∧
    standard n (pair n 1) ∧ standard n (pair n 1)⁻¹ := by
  let x := pair n 0
  let y := pair n 1
  have gens : Subgroup.closure {x,y} = ⊤ := by simpa only [range_two] using pair_generates n
  have hx : x ^ (2*n) = 1 := Subtype.ext (model hn).1
  have hy : y ^ 2 = x ^ n := Subtype.ext (model hn).2.1
  have conj : y * x * y⁻¹ = x⁻¹ := Subtype.ext (model hn).2.2
  have bij : Function.Bijective (fun z : Fin (2*n) × Fin 2 => x ^ z.1.val * y ^ z.2.val) := by
    refine ⟨fun z w eq => ?_, enumerate hn gens hx hy conj⟩
    obtain ⟨e, f⟩ := different hn z.1.isLt w.1.isLt z.2.isLt w.2.isLt (congrArg Subtype.val eq)
    exact Prod.ext (Fin.ext e) (Fin.ext f)
  have size : Nat.card (M n) = 4*n := by
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, Nat.card_fin, Nat.card_fin]
    ring
  obtain ⟨o, e, ea, eb⟩ := recognised hn
  have ox : orderOf x = 2*n := by
    rw [show x = e (gen (dic n) 0) from Subtype.ext ea.symm, e.orderOf_eq, o.order_a]
  have oy : orderOf y = 4 := by
    rw [show y = e (gen (dic n) 1) from Subtype.ext eb.symm, e.orderOf_eq, o.order_b]
  have gens' : Subgroup.closure {x,y⁻¹} = ⊤ := by
    apply top_unique
    conv_lhs => rw [← gens]
    rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact Subgroup.subset_closure (by simp)
    · have h : y⁻¹ ∈ Subgroup.closure {x,y⁻¹} := Subgroup.subset_closure (by simp)
      rw [Set.mem_singleton_iff] at hg
      rw [hg]
      simpa using inv_mem h
  have conj' : y⁻¹ * x * (y⁻¹)⁻¹ = x⁻¹ := by
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    have := congrArg Inv.inv conj
    simp only [_root_.mul_inv_rev, inv_inv, ← mul_assoc] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  have hy' : (y⁻¹) ^ 2 = x ^ n := by
    rw [inv_pow, ← hy, inv_eq_iff_mul_eq_one, ← pow_add]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [oy])
  have bij' := enumerate hn gens' hx hy' conj'
  have : Finite (M n) := Finite.of_surjective _ bij.2
  refine ⟨ζ_primitive hn, ζ_pow hn, A_pow n, ?_, ⟨⟨size, gens, ox, oy, conj⟩, bij, ?_⟩,
    ⟨⟨size, gens', ox, by rw [orderOf_inv]; exact oy, conj'⟩,
      bij'.bijective_of_nat_card_le (by rw [size, Nat.card_prod, Nat.card_fin, Nat.card_fin]; omega), ?_⟩⟩
  · intro g
    obtain ⟨⟨i,j⟩, rfl⟩ := bij.2 g
    change (↑(A n ^ i.val * B ^ j.val) : Mat).det = 1
    rw [value n i.val j.val j.isLt]
    split <;> simp [Matrix.det_fin_two, ζ_ne]
  · intro i
    change (↑(A n ^ i * B) : Mat) 0 0 = 0 ∧ (↑(A n ^ i * B) : Mat) 1 1 = 0
    rw [Units.val_mul, A_pow]
    simp [B]
  · intro i
    change (↑(A n ^ i * B⁻¹) : Mat) 0 0 = 0 ∧ (↑(A n ^ i * B⁻¹) : Mat) 1 1 = 0
    rw [Units.val_mul, A_pow]
    change (!![ζ n ^ i,0;0,(ζ n ^ i)⁻¹] * (!![0,1;-1,0] : Mat)) 0 0 = 0 ∧
      (!![ζ n ^ i,0;0,(ζ n ^ i)⁻¹] * (!![0,1;-1,0] : Mat)) 1 1 = 0
    simp


end
end Arche.Lessons.Astra.ZooDicyclicGroups1.Matrices
