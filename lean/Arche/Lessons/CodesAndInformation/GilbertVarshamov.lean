import Mathlib

namespace Arche.Lessons.CodesAndInformation.GilbertVarshamov
open Finset
noncomputable section

abbrev W (K : Type) (n : ℕ) := Fin n → K
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n r : ℕ}

def ball (K : Type) [Field K] [DecidableEq K] [Fintype K] (n t : ℕ) :=
  univ.filter (fun x : W K n => hammingNorm x ≤ t)

lemma volume (K : Type) [Field K] [DecidableEq K] [Fintype K] (n t : ℕ) :
    #(ball K n t) ≤ ∑ i ∈ range (t+1), n.choose i * (Fintype.card K - 1)^i := by
  let extend (s : Finset (Fin n)) (a : s → {x : K // x ≠ 0}) : W K n :=
    fun j => if e : j ∈ s then (a ⟨j,e⟩).val else 0
  let layer (s : Finset (Fin n)) := univ.image (extend s)
  let shell (i : ℕ) := (univ.powersetCard i).biUnion layer
  have cover : ball K n t ⊆ (range (t+1)).biUnion shell := by
    intro x hx
    let s := univ.filter (fun j => x j ≠ 0)
    have hs : s.card ≤ t := (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨s.card, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨s, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩, ?_⟩⟩
    refine mem_image.mpr ⟨fun j => ⟨x j.val,(mem_filter.mp j.property).2⟩,mem_univ _,?_⟩
    ext j
    by_cases h : x j = 0 <;> simp [extend,s,h]
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _s ∈ (univ : Finset (Fin n)).powersetCard i, (Fintype.card K - 1)^i := by
      apply sum_le_sum
      intro s hs
      apply card_image_le.trans
      simp [Fintype.card_subtype_compl,(mem_powersetCard.mp hs).2]
    _ = _ := by simp [card_powersetCard]

omit [Fintype K] in
lemma weight (x : W K (n+1)) :
    hammingNorm x = (if x 0 = 0 then 0 else 1) + hammingNorm (fun i => x (Fin.succ i)) := by
  simp only [hammingNorm, card_filter, Fin.sum_univ_succ]
  split <;> simp_all

lemma greedy (d N : ℕ) (hd : 2 ≤ d)
    (bound : (∑ i ∈ range (d-2+1), N.choose i * (Fintype.card K - 1)^i) <
      Fintype.card K ^ r) (m : ℕ) (hm : m ≤ N+1) :
    ∃ h : Fin m → W K r, ∀ x : W K m, Fintype.linearCombination K h x = 0 →
      hammingNorm x < d → x = 0 := by
  induction m with
  | zero => exact ⟨fun i => Fin.elim0 i, fun x _ _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨h,hh⟩ := ih (by omega)
    let L := Fintype.linearCombination K h
    let bad := (ball K m (d-2)).image L
    have small : bad.card < Fintype.card (W K r) := by
      simp only [W, Fintype.card_fun, Fintype.card_fin]
      apply lt_of_le_of_lt _ bound
      apply card_image_le.trans
      apply (volume K m (d-2)).trans
      exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose i (by omega))
    obtain ⟨v,hv⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset (W K r)).card by simpa only [card_univ] using small)
    refine ⟨Fin.cons v h, ?_⟩
    intro x hx hw
    let z : W K m := fun i => x i.succ
    have rel : x 0 • v + L z = 0 := by
      rw [Fintype.linearCombination_apply, Fin.sum_univ_succ] at hx
      simpa [L,z,Fintype.linearCombination_apply] using hx
    rw [weight] at hw
    by_cases e : x 0 = 0
    · simp [e] at rel hw
      have hz := hh z rel hw
      ext i
      cases i using Fin.cases with
      | zero => exact e
      | succ i => exact congrFun hz i
    simp [e] at hw
    exfalso
    apply hv.2
    refine mem_image.mpr ⟨-(x 0)⁻¹ • z, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · apply hammingNorm_smul_le_hammingNorm.trans
      change hammingNorm z ≤ d-2
      change 1 + hammingNorm z < d at hw
      omega
    · rw [map_smul, eq_neg_of_add_eq_zero_right rel, neg_smul, smul_neg,
        inv_smul_smul₀ e, neg_neg]

/-- prob.codes.gilbert-varshamov.proof. Avoid short combinations and take the kernel. -/
theorem certify (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (n d r : ℕ) (hd : 2 ≤ d) (_hn : d ≤ n) (_hr : 1 ≤ r)
    (bound : (∑ i ∈ range (d-2+1), (n-1).choose i * (Fintype.card K - 1)^i) <
      Fintype.card K ^ r) :
    ∃ C : Submodule K (W K n), n-r ≤ Module.finrank K C ∧
      ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  obtain ⟨h,hh⟩ := greedy d (n-1) hd bound n (by omega)
  let L := Fintype.linearCombination K h
  refine ⟨L.ker, ?_, fun x hx hne => le_of_not_gt fun hw => hne (hh x hx hw)⟩
  have rank := L.finrank_range_add_finrank_ker
  have le := L.range.finrank_le
  simp at rank le ⊢
  exact rank.ge.trans ((Nat.add_le_add_right le _).trans (Nat.add_comm _ _).le)
end
end Arche.Lessons.CodesAndInformation.GilbertVarshamov
