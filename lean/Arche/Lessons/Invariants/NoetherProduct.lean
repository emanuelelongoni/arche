import Arche.Lessons.Invariants.Hilbert
namespace Arche.Lessons.Invariants.NoetherProduct
open Arche.Lessons.Invariants.Invariant
noncomputable section
open MvPolynomial Finset
variable {K G σ : Type*} [Field K] [Group G]
local notation "P" => MvPolynomial σ K
variable (A : Action K G σ)

variable [Fintype G] (hc : (Fintype.card G : K) ≠ 0)
local notation "m" => Fintype.card G

def small : Set P := {p | p ∈ positive A ∧ p.totalDegree ≤ m}

lemma trace_mem (p : P) (hp : constantCoeff p = 0) :
    (∑ g, A.act g p) ∈ Ideal.span (positive A) := by
  have z : homogeneousComponent 0 p = 0 := by
    rw [homogeneousComponent_zero, ← constantCoeff_eq, hp, map_zero]
  rw [← sum_homogeneousComponent (∑ g, A.act g p)]
  apply Ideal.sum_mem
  intro i _
  by_cases e : i = 0
  · subst i
    simp_rw [map_sum, ← commute, z, map_zero, sum_const_zero]
    exact Ideal.zero_mem _
  exact Ideal.subset_span ⟨parts A (orbit A p) i, i, Nat.pos_of_ne_zero e,
    homogeneousComponent_isHomogeneous _ _⟩

include hc in
lemma vanish (f : G → P) (hf : ∀ g, constantCoeff (f g) = 0) :
    (∏ g, f g) ∈ Ideal.span (positive A) := by
  classical
  let I := Ideal.span (positive A)
  let t (s : Finset G) := ∏ g ∈ univ \ s, A.act g (f g)
  let u (s : Finset G) := (-1 : P)^s.card * (∑ h, A.act h (t s)) * ∏ g ∈ s, f g
  have expand : ∑ s ∈ (univ : Finset G).powerset, u s = 0 := by
    dsimp [u]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro h _
    have zero : ∏ g, (A.act h (A.act g (f g)) - f g) = 0 := by
      apply prod_eq_zero (mem_univ h⁻¹)
      rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      exact sub_self _
    rw [prod_sub (fun g => A.act h (A.act g (f g))) f] at zero
    simpa only [t, map_prod] using zero
  have other : ∑ s ∈ (univ : Finset G).powerset.erase univ, u s ∈ I := by
    apply Ideal.sum_mem
    intro s hs
    have ne := (mem_erase.mp hs).1
    have hex : ∃ g : G, g ∉ s := by
      by_contra! h
      exact ne (eq_univ_of_forall h)
    obtain ⟨g,hg⟩ := hex
    have z : homogeneousComponent 0 (f g) = 0 := by
      rw [homogeneousComponent_zero, ← constantCoeff_eq, hf, map_zero]
    have z' : constantCoeff (A.act g (f g)) = 0 := by
      have e := commute A g 0 (f g)
      rw [z, map_zero, homogeneousComponent_zero] at e
      simpa [constantCoeff_eq] using congrArg constantCoeff e.symm
    apply Ideal.mul_mem_right
    apply Ideal.mul_mem_left
    apply trace_mem
    dsimp [t]
    rw [map_prod]
    exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _, hg⟩) z'
  rw [← add_sum_erase _ u (mem_powerset.mpr (Subset.refl _))] at expand
  have last : u univ ∈ I := (eq_neg_of_add_eq_zero_left expand).symm ▸ I.neg_mem other
  simp only [u, t, sdiff_self, bot_eq_empty, prod_empty, map_one, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at last
  have e := I.mul_mem_left (C (m : K)⁻¹ * (-1)^m) last
  rw [← mul_assoc, mul_comm ((-1 : P)^m) (m : P), mul_mul_mul_comm (C _) _ _ _, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, mul_one, ← map_natCast C, ← map_mul,
    inv_mul_cancel₀ hc, map_one, one_mul] at e
  exact e

include hc in
lemma high (a : σ →₀ ℕ) (c : K) (ha : m ≤ a.degree) :
    monomial a c ∈ Ideal.span (small A) := by
  let J := Ideal.span (small A)
  have aux : ∃ d : ℕ, (monomial a c).IsHomogeneous d ∧
      (∃ b : K, ∃ v : Fin d → σ, monomial a c = C b * ∏ i, X (v i)) ∧
      (m ≤ d → monomial a c ∈ J) := by
    refine induction_on_monomial (motive := fun p : P => ∃ d : ℕ, p.IsHomogeneous d ∧
      (∃ b : K, ∃ v : Fin d → σ, p = C b * ∏ i, X (v i)) ∧
      (m ≤ d → p ∈ J)) ?_ ?_ a c
    · intro b
      exact ⟨0, isHomogeneous_C σ b, ⟨b, Fin.elim0, by simp⟩,
        fun h => False.elim ((not_le.mpr Fintype.card_pos) h)⟩
    intro p x ih
    obtain ⟨d,hd,⟨b,v,hv⟩,hm⟩ := ih
    let w : Fin (d+1) → σ := Fin.cons x v
    have hw : p * X x = C b * ∏ i, X (w i) := by
      rw [hv, Fin.prod_univ_succ]
      simp [w, mul_comm, mul_left_comm]
    have h := hd.mul (isHomogeneous_X K x)
    refine ⟨d+1,h,⟨b,w,hw⟩,?_⟩
    intro le
    by_cases lt : m ≤ d
    · exact J.mul_mem_right _ (hm lt)
    have eq : d+1 = m := by omega
    let e : G ≃ Fin (d+1) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, eq])
    have mem : p * X x ∈ Ideal.span (positive A) := by
      rw [hw, ← Equiv.prod_comp e (fun i => (X (w i) : P))]
      exact Ideal.mul_mem_left _ _ (vanish A hc _ (fun g => by simp))
    apply Hilbert.project A (Set.Subset.refl _) mem h J.toAddSubmonoid
    intro f hf k _ hk q i _ hi
    exact J.mul_mem_right _ (Ideal.subset_span ⟨hf, hk.totalDegree_le.trans (by omega)⟩)
  obtain ⟨d,hd,_,hm⟩ := aux
  by_cases z : monomial a c = 0
  · rw [z]; exact J.zero_mem
  exact hm (ha.trans_eq ((isHomogeneous_monomial c rfl).inj_right hd z))

include hc in
/-- ring.invariants.noether.proof-by-a-vanishing-product, including
the extension to every characteristic prime to the group order. -/
theorem bound : Algebra.adjoin K (small A) = fixed A := by
  apply Hilbert.generate (S := small A) A (reynolds A hc) (fun _ h => h.1)
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono fun _ h => h.1)
  intro p hp
  by_cases le : p.totalDegree ≤ m
  · exact Ideal.subset_span ⟨hp,le⟩
  obtain ⟨_,d,_,hd⟩ := hp
  rw [as_sum p]
  apply Ideal.sum_mem
  intro a ha
  apply high A hc
  rw [Finsupp.degree_apply, ← hd.degree_eq_sum_deg_support ha]
  exact (le_of_not_ge le).trans hd.totalDegree_le

end
end Arche.Lessons.Invariants.NoetherProduct
