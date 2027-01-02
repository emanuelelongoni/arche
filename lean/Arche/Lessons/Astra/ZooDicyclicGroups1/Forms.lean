import Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices
import Arche.Lessons.Next.N11Portraits.ReversedHalf

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Forms

open Subgroup Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices
open Arche.Lessons.Next.N11Portraits.ReversedHalf hiding IsDicyclic

variable {G F : Type*} [Group G] [Group F] {n : ℕ} {a b : G} {x y : F}

lemma half (hn : 1 ≤ n) (h : IsDicyclic n a b) :
    (zpowers a).index = 2 ∧ b ∉ zpowers a := by
  have t := (zpowers a).index_mul_card
  rw [Nat.card_zpowers,h.order_a,h.card] at t
  refine ⟨Nat.eq_of_mul_eq_mul_right (show 0 < 2*n by omega) (t.trans (by ring)), fun hb => ?_⟩
  have eq : zpowers a = ⊤ := by
    apply top_unique
    rw [← h.generate, closure_le]
    rintro g (rfl | hg)
    · exact mem_zpowers _
    · exact (Set.mem_singleton_iff.mp hg).symm ▸ hb
  rw [eq,index_top] at t
  omega

def words (n : ℕ) (a b : G) (u : Fin (2*n) × Fin 2) := a ^ u.1.val * b ^ u.2.val

lemma reduce (hn : 1 ≤ n) (h : IsDicyclic n a b) (i : ℤ) :
    a ^ (i % ((2*n : ℕ) : ℤ)).toNat = a ^ i := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    ← h.order_a, zpow_mod_orderOf]

lemma forms (hn : 1 ≤ n) (h : IsDicyclic n a b) : Function.Bijective (words n a b) := by
  obtain ⟨idx,out⟩ := half hn h
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨fun g => ?_, by rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,h.card]; ring⟩
  have rep : ∃ i : ℤ, ∃ j : Fin 2, g = a ^ i * b ^ j.val := by
    by_cases c : g ∈ zpowers a
    · obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp c
      exact ⟨i,0,by simp⟩
    obtain ⟨i,e⟩ := outside idx out c
    exact ⟨i,1,by simpa using e⟩
  obtain ⟨i,j,rfl⟩ := rep
  have lt := Int.emod_lt_of_pos i (show 0 < ((2*n : ℕ) : ℤ) by omega)
  exact ⟨(⟨(i % ((2*n : ℕ) : ℤ)).toNat,by omega⟩,j), congrArg (· * b ^ j.val) (reduce hn h i)⟩

lemma product (hn : 1 ≤ n) (h : IsDicyclic n a b) (i k : ℤ) :
    a ^ i * b * (a ^ k * b) = a ^ (i-k+n) := by
  rw [← mul_assoc, mul_assoc (a ^ i), (mul_inv_eq_iff_eq_mul.mp (conj_power h.invert k)),
    ← mul_assoc, mul_assoc _ b, ← sq, h.square hn, zpow_add, zpow_natCast, sub_eq_add_neg, zpow_add]

lemma matchPairs (hn : 1 ≤ n) (h : IsDicyclic n a b) (u : IsDicyclic n x y) :
    ∃ e : G ≃* F, e a = x ∧ e b = y := by
  let A := Equiv.ofBijective _ (forms hn h)
  let B := Equiv.ofBijective _ (forms hn u)
  let E := A.symm.trans B
  have val (i : ℤ) (j : Fin 2) : E (a ^ i * b ^ j.val) = x ^ i * y ^ j.val := by
    have lt := Int.emod_lt_of_pos i (show 0 < ((2*n : ℕ) : ℤ) by omega)
    let w : Fin (2*n) × Fin 2 := (⟨(i % ((2*n : ℕ) : ℤ)).toNat, by omega⟩, j)
    have t : E (A w) = B w := by simp [E]
    change E (words n a b w) = words n x y w at t
    simpa only [words, w, reduce hn h, reduce hn u] using t
  have v0 (i : ℤ) : E (a ^ i) = x ^ i := by simpa using val i 0
  have v1 (i : ℤ) : E (a ^ i * b) = x ^ i * y := by simpa using val i 1
  have cases' (g : G) : ∃ i : ℤ, g = a ^ i ∨ g = a ^ i * b := by
    by_cases c : g ∈ zpowers a
    · obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp c
      exact ⟨i,Or.inl rfl⟩
    obtain ⟨i,e⟩ := outside (half hn h).1 (half hn h).2 c
    exact ⟨i,Or.inr e⟩
  have mult (g k : G) : E (g*k) = E g * E k := by
    obtain ⟨i,rfl|rfl⟩ := cases' g <;> obtain ⟨j,rfl|rfl⟩ := cases' k
    · rw [← zpow_add,v0,v0,v0,zpow_add]
    · rw [← mul_assoc,← zpow_add,v1,v0,v1,zpow_add,mul_assoc]
    · rw [mul_assoc,mul_inv_eq_iff_eq_mul.mp (conj_power h.invert j),← mul_assoc,
        ← zpow_add,v1,v1,v0,zpow_add,mul_assoc,mul_assoc,
        mul_inv_eq_iff_eq_mul.mp (conj_power u.invert j)]
    · rw [product hn h,v0,v1,v1,product hn u]
  exact ⟨{ E with map_mul' := mult }, by simpa using v0 1, by simpa using v1 0⟩

theorem model (hn : 1 ≤ n) (h : IsDicyclic n a b) :
    ∃ e : G ≃* QuaternionGroup n, e a = QuaternionGroup.a 1 ∧ e b = QuaternionGroup.xa 0 :=
  matchPairs hn h (quaternionGroup hn)

end Arche.Lessons.Astra.ZooDicyclicGroups1.Forms
