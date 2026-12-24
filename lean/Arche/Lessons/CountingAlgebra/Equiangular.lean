import Mathlib

open Matrix Finset Module
namespace Arche.Lessons.CountingAlgebra.Equiangular

variable {V I : Type} [Fintype V] [Fintype I]

-- A line is represented by either of its two unit vectors.
private def projector (v : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => v i * v j, fun _ _ => mul_comm _ _⟩

omit [Fintype V] in
private lemma sign (v : V → ℝ) : projector (-v) = projector v := by
  funext p
  induction p using Sym2.ind with
  | _ i j => change (-v i) * (-v j) = v i * v j; ring

private lemma strict (v w : V → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hd : v ≠ w ∧ v ≠ -w) : (v ⬝ᵥ w)^2 < 1 := by
  have pos (x : V → ℝ) (h : x ≠ 0) : 0 < x ⬝ᵥ x := by
    exact lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp h))
  have a := pos (v-w) (sub_ne_zero.mpr hd.1)
  have b := pos (v+w) (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hd.2)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,hw,dotProduct_comm w v] at a
  rw [add_dotProduct,dotProduct_add,dotProduct_add,hv,hw,dotProduct_comm w v] at b
  nlinarith [mul_pos a b]

private lemma sandwich (v : I → V → ℝ) (a : I → ℝ)
    (ha : ∑ i, a i • projector (v i) = 0) (j : I) :
    ∑ i, a i * (v i ⬝ᵥ v j)^2 = 0 := by
  have entry (k l : V) : ∑ i, a i * (v i k * v i l) = 0 := by
    have e := congrFun ha s(k,l)
    rw [Finset.sum_apply] at e
    exact e
  have expand (i) : a i * (v i ⬝ᵥ v j)^2 =
      ∑ k, ∑ l, a i * (v i k * v i l) * (v j k * v j l) := by
    rw [sq,dotProduct,sum_mul,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp_rw [expand]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  rw [sum_comm]
  simp_rw [← sum_mul,entry,zero_mul,sum_const_zero]

/-- comb.algebraic.equiangular.proof — unit representatives modulo sign,
with common angle expressed by equality of squared cosines. -/
theorem bound (_hn : 1 ≤ Fintype.card V) (v : I → V → ℝ)
    (unit : ∀ i, v i ⬝ᵥ v i = 1)
    (distinct : ∀ i j, i ≠ j → v i ≠ v j ∧ v i ≠ -v j)
    (angle : ∀ i j k l, i ≠ j → k ≠ l → (v i ⬝ᵥ v j)^2 = (v k ⬝ᵥ v l)^2) :
    Fintype.card I ≤ Fintype.card V * (Fintype.card V + 1) / 2 := by
  classical
  obtain ⟨c,hc,lt,common⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ i j, i ≠ j → (v i ⬝ᵥ v j)^2 = c := by
    by_cases h : ∃ i j : I, i ≠ j
    · obtain ⟨i,j,hij⟩ := h
      exact ⟨_,sq_nonneg _,strict _ _ (unit i) (unit j) (distinct i j hij),
        fun k l e => angle k l i j e hij⟩
    exact ⟨0,le_rfl,zero_lt_one,fun i j e => (h ⟨i,j,e⟩).elim⟩
  have li : LinearIndependent ℝ (fun i => projector (v i)) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
    have eq (j) : (1-c) * a j + c * ∑ i, a i = 0 := by
      have h := sandwich v a ha j
      have term (i) : a i * (v i ⬝ᵥ v j)^2 =
          (if i = j then (1-c) * a j else 0) + c * a i := by
        by_cases e : i = j
        · subst i; simp [unit]; ring
        simp [e,common i j e,mul_comm]
      simp_rw [term] at h
      simpa [sum_add_distrib, mul_sum] using h
    intro j
    have same (i) : a i = a j := by
      apply mul_left_cancel₀ (sub_pos.mpr lt).ne'
      linarith [eq i,eq j]
    have total : ∑ i, a i = (Fintype.card I : ℝ) * a j := by
      rw [sum_congr rfl (fun i _ => same i),sum_const,card_univ,nsmul_eq_mul]
    have factor : a j * (1-c+c*Fintype.card I) = 0 := by
      have h := eq j
      rw [total] at h
      linarith
    exact (mul_eq_zero.mp factor).resolve_right
      (add_pos_of_pos_of_nonneg (sub_pos.mpr lt) (by positivity)).ne'
  simpa [Sym2.card,Nat.choose_two_right,mul_comm] using li.fintype_card_le_finrank

end Arche.Lessons.CountingAlgebra.Equiangular
