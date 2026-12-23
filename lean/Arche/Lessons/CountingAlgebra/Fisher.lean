import Mathlib

open Matrix Finset Module
namespace Arche.Lessons.CountingAlgebra.Fisher

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

private def incidence (A : I → Finset V) : Matrix V I ℝ :=
  of fun x i => if x ∈ A i then 1 else 0

omit [Fintype I] in
private lemma gram (A : I → Finset V) (i j : I) :
    ((incidence A)ᵀ * incidence A) i j = ((A i ∩ A j).card : ℝ) := by
  rw [Matrix.mul_apply]
  have he : A i ∩ A j = univ.filter (fun x => x ∈ A i ∧ x ∈ A j) := by ext; simp
  rw [he, ← sum_boole]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ A i <;> simp [incidence, h]

/-- comb.algebraic.fisher.proof — positive Gram form and product rank. -/
theorem fisher (A : I → Finset V) (hn : 1 ≤ Fintype.card V)
    (hd : Function.Injective A) (l : ℕ) (hl : 1 ≤ l)
    (hc : ∀ i j, i ≠ j → (A i ∩ A j).card = l) :
    Fintype.card I ≤ Fintype.card V := by
  classical
  by_cases hm : Fintype.card I ≤ 1
  · exact hm.trans hn
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let d (i : I) : ℝ := (A i).card - (l : ℝ)
  have dn (i) : 0 ≤ d i := by
    obtain ⟨j,hj⟩ := exists_ne i
    apply sub_nonneg.mpr
    exact_mod_cast (hc i j hj.symm ▸ card_le_card (inter_subset_left (s₁ := A i) (s₂ := A j)) :
      l ≤ (A i).card)
  have incl (i j) (hi : d i = 0) : A i ⊆ A j := by
    by_cases h : i = j
    · simp [h]
    have e : (A i).card = l := by exact_mod_cast sub_eq_zero.mp hi
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := A i) (s₂ := A j))
      (by rw [hc i j h,e])
    exact inter_eq_left.mp eq
  have unique (i j) (hi : d i = 0) (hj : d j = 0) : i = j :=
    hd (Subset.antisymm (incl i j hi) (incl j i hj))
  let M := incidence A
  let G := Mᵀ * M
  have entry (i j) : G i j = (l : ℝ) + if j = i then d i else 0 := by
    unfold G M
    rw [gram]
    by_cases h : j = i
    · subst j
      simp [d]
    simp [h,hc i j (Ne.symm h)]
  have form (x : I → ℝ) :
      x ⬝ᵥ (G *ᵥ x) = (l : ℝ) * (∑ i, x i)^2 + ∑ i, d i * x i ^ 2 := by
    have row (i) : (G *ᵥ x) i = (l : ℝ) * (∑ j, x j) + d i * x i := by
      simp [mulVec, dotProduct, entry, add_mul, sum_add_distrib, ite_mul, mul_sum]
    change (∑ i, x i * (G *ᵥ x) i) = _
    simp only [row, mul_add, sum_add_distrib, ← sum_mul]
    congr 1
    · ring
    exact sum_congr rfl fun i _ => by ring
  have pos (x : I → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (G *ᵥ x) := by
    rw [form]
    have nonneg (i) (_ : i ∈ (univ : Finset I)) : 0 ≤ d i * x i ^ 2 :=
      mul_nonneg (dn i) (sq_nonneg _)
    have hsum := sum_nonneg nonneg
    have lp : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    have hp := mul_nonneg lp.le (sq_nonneg (∑ i, x i))
    by_contra! h
    have zero := (sum_eq_zero_iff_of_nonneg nonneg).mp (by linarith)
    have total : ∑ i, x i = 0 := by
      have hh : (l : ℝ) * (∑ i, x i)^2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left lp.ne')
    have dz (i) (hi : x i ≠ 0) := (mul_eq_zero.mp (zero i (mem_univ i))).resolve_right
      (pow_ne_zero 2 hi)
    apply hx
    funext i
    change x i = 0
    by_contra hi
    rw [sum_eq_single i] at total
    · exact hi total
    · exact fun j _ hj => by by_contra hj'; exact hj (unique j i (dz j hj') (dz i hi))
    · simp
  have inj : Function.Injective G.mulVec := by
    intro x y he
    by_contra h
    have hz : G *ᵥ (x-y) = 0 := by rw [mulVec_sub, he, sub_self]
    have := pos _ (sub_ne_zero.mpr h)
    simp [hz] at this
  rw [← rank_of_isUnit G (mulVec_injective_iff_isUnit.mp inj)]
  exact (rank_mul_le_right Mᵀ M).trans M.rank_le_card_height

end Arche.Lessons.CountingAlgebra.Fisher
