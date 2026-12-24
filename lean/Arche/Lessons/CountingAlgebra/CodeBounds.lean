import Mathlib

namespace Arche.Lessons.CountingAlgebra.CodeBounds
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A] {n d : ℕ}
local notation "W" => Fin n → A

private def layer (x : W) (U : Finset (Fin n)) :=
  Fintype.piFinset fun i => if i ∈ U then univ.erase (x i) else {x i}

private lemma membership (x y : W) (U : Finset (Fin n)) :
    y ∈ layer x U ↔ univ.filter (fun i => x i ≠ y i) = U := by
  rw [layer,Fintype.mem_piFinset,Finset.ext_iff]
  apply forall_congr'
  intro i
  by_cases h : i ∈ U <;> simp [h,eq_comm]

private lemma sphere (x : W) (r : ℕ) :
    #{y | hammingDist x y = r} = n.choose r * (Fintype.card A - 1)^r := by
  have E : univ.filter (fun y => hammingDist x y = r) =
      (univ.powersetCard r).biUnion (layer x) := by
    ext y
    simp [membership,hammingDist]
  have dis : (↑((univ : Finset (Fin n)).powersetCard r) : Set (Finset (Fin n))).PairwiseDisjoint (layer x) := by
    intro U _ V _ ne
    exact disjoint_left.mpr fun y hy hz =>
      ne (((membership x y U).mp hy).symm.trans ((membership x y V).mp hz))
  refine (congrArg Finset.card E).trans ?_
  rw [card_biUnion dis]
  calc
    _ = ∑ _U ∈ (univ : Finset (Fin n)).powersetCard r, (Fintype.card A - 1)^r := by
      apply sum_congr rfl
      intro U hU
      rw [layer,Fintype.card_piFinset]
      simp only [apply_ite Finset.card, card_erase_of_mem (mem_univ _),card_univ,card_singleton]
      rw [prod_ite]
      simp [(mem_powersetCard.mp hU).2]
    _ = _ := by simp [card_powersetCard]

private def ball (e : ℕ) (x : W) := univ.filter fun y => hammingDist x y ≤ e

private lemma volume (e : ℕ) (x : W) :
    #(ball e x) = ∑ i ∈ range (e+1), n.choose i * (Fintype.card A - 1)^i := by
  let S (i : ℕ) := univ.filter fun y => hammingDist x y = i
  have eq : ball e x = (range (e+1)).biUnion S := by
    ext y; simp [ball,S]
  have dis : (↑(range (e+1)) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun y hy hz =>
      ne ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
  rw [eq,card_biUnion dis]
  exact sum_congr rfl fun i _ => sphere x i

private lemma position (C : Finset (W)) (hq : Fintype.card A = 2) (i : Fin n) :
    2 * (∑ x ∈ C, ∑ y ∈ C, if x i ≠ y i then 1 else 0) ≤ #C * #C := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (show #(univ : Finset A) = 2 by simpa)
  have cases' (x : W) : x i = a ∨ x i = b := by
    have h := mem_univ (x i); rw [he] at h; simpa using h
  let z := #{x ∈ C | x i = a}
  let w := #{x ∈ C | x i ≠ a}
  have hw : z + w = #C := card_filter_add_card_filter_not ..
  have row (x : W) : (∑ y ∈ C, if x i ≠ y i then 1 else 0) =
      (if x i = a then w else 0) + (if x i ≠ a then z else 0) := by
    rcases cases' x with h|h
    · rw [h,ite_eq_left rfl,ite_eq_right (not_not.mpr rfl),add_zero,sum_boole]; simp [w,eq_comm]
    · have eq (y : W) : b ≠ y i ↔ y i = a := by
        rcases cases' y with hy|hy <;> simp [hy,hab.symm]
      simp [h,eq,hab.symm,z]
  simp_rw [row]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  change 2 * (z*w+w*z) ≤ #C * #C
  rw [← hw]
  nlinarith [sq_nonneg ((z:ℤ)-w)]

/-- comb.algebraic.code-bounds.proof. Puncturing, disjoint balls, and binary pair counting. -/
theorem bounds (C : Finset (W)) (_hq : 2 ≤ Fintype.card A) (hc : 2 ≤ #C) (hd : 1 ≤ d)
    (sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    #C ≤ Fintype.card A ^ (n-d+1) ∧
    (∀ e, 2*e+1 ≤ d → #C * (∑ i ∈ range (e+1), n.choose i * (Fintype.card A-1)^i)
      ≤ Fintype.card A ^ n) ∧
    (Fintype.card A = 2 → n < 2*d → (2*d-n)*#C ≤ 2*d) := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hc
  have dn : d ≤ n := (sep x hx y hy ne).trans (by simpa using
    (hammingDist_le_card_fintype (x := x) (y := y)))
  constructor
  · let cut (u : W) (i : Fin (n-d+1)) := u ⟨i.val,by omega⟩
    have inj : (C : Set (W)).InjOn cut := by
      intro u hu v hv eq
      by_contra h
      have low := sep u hu v hv h
      have strong : univ.filter (fun i => u i ≠ v i) ⊆ Ioi (⟨n-d,by omega⟩ : Fin n) := by
        intro i hi
        by_contra hn
        have le : i.val ≤ n-d := by simpa [Fin.lt_def] using hn
        exact (mem_filter.mp hi).2 (congrFun eq ⟨i.val,by omega⟩)
      have h' := card_le_card strong
      rw [Fin.card_Ioi] at h'
      change hammingDist u v ≤ n - 1 - (n-d) at h'
      omega
    simpa using card_le_card_of_injOn cut (fun _ _ => mem_univ _) inj
  constructor
  · intro e he
    have dis : (C : Set (W)).PairwiseDisjoint (ball e) := by
      intro u hu v hv h
      apply disjoint_left.mpr
      intro z hz hz'
      have h1 := (mem_filter.mp hz).2
      have h2 := (mem_filter.mp hz').2
      have H := hammingDist_triangle u z v
      rw [hammingDist_comm z v] at H
      have := sep u hu v hv h
      omega
    have H := card_le_univ (C.biUnion (ball e))
    rw [card_biUnion dis] at H
    simpa [volume] using H
  intro binary hn
  let D := ∑ u ∈ C, ∑ v ∈ C, hammingDist u v
  have lower : #C*((#C-1)*d) ≤ D := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    calc
      _ = ∑ _v ∈ C.erase u, d := by simp [card_erase_of_mem hu]
      _ ≤ ∑ v ∈ C.erase u, hammingDist u v :=
        sum_le_sum fun v hv => sep u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
      _ ≤ _ := sum_le_sum_of_subset (erase_subset ..)
  have upper : 2*D ≤ n*(#C * #C) := by
    have E (u v : W) : hammingDist u v = ∑ i, if u i ≠ v i then 1 else 0 := by
      rw [sum_boole]; rfl
    unfold D
    simp_rw [E, sum_comm (s := C) (t := univ)]
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i _ => position C binary i)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < #C by omega)
  rw [Nat.sub_mul, mul_tsub, tsub_le_iff_right]
  have eq : #C-1+1 = #C := by omega
  have H := congrArg (fun r => #C*r*d) eq
  nlinarith

end Arche.Lessons.CountingAlgebra.CodeBounds
