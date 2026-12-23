import Mathlib
open Polynomial
namespace Arche.Lessons.PolynomialRoots.Newton
noncomputable section

-- Splitting over the reals includes the zero polynomial.
lemma rolle (f : ℝ[X]) (hf : f.Splits) : f.derivative.Splits := by
  have between := f.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
  have total : f.roots.card ≤ f.derivative.roots.card + 1 := by
    let A := f.roots.toFinset
    let B := f.derivative.roots.toFinset
    have old : f.roots.card ≤ (∑ x ∈ A, f.derivative.roots.count x) + A.card := by
      rw [← Multiset.toFinset_sum_count_eq, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x hx
      have root : f.IsRoot x := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
      rw [count_roots, count_roots, derivative_rootMultiplicity_of_root root]
      omega
    have fresh : (B \ A).card ≤ ∑ x ∈ B \ A, f.derivative.roots.count x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)
    have all : (∑ x ∈ A, f.derivative.roots.count x) +
        (∑ x ∈ B \ A, f.derivative.roots.count x) = f.derivative.roots.card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      exact Multiset.sum_count_eq_card fun _ h => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h)
    change A.card ≤ (B \ A).card + 1 at between
    omega
  rw [← hf.natDegree_eq_card_roots] at total
  have lo := natDegree_derivative_le f
  have hi := card_roots' f.derivative
  rw [splits_iff_card_roots]
  omega

lemma reverseGood (f : ℝ[X]) (hf : f.Splits) (n : ℕ) (hn : f.natDegree ≤ n) :
    (reflect n f).Splits := by
  by_cases zero : f = 0
  · simp [zero]
  let i := Complex.ofRealHom
  apply Splits.of_splits_map i (IsAlgClosed.splits _)
  intro z hz
  by_cases h : z = 0
  · exact ⟨0, by simp [h]⟩
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero h)
  have e := (eval₂_reflect_eq_zero_iff i z⁻¹ n f hn).mp
    (by rw [invOf_eq_inv, inv_inv, ← eval_map]; exact isRoot_of_mem_roots hz)
  rw [← eval_map] at e
  obtain ⟨r, hr⟩ := hf.mem_range_of_isRoot zero (i := i) (x := z⁻¹) e
  exact ⟨r⁻¹, by rw [map_inv₀,hr,inv_inv]⟩

def Form (n : ℕ) (p : ℕ → ℝ) (f : ℝ[X]) :=
  ∀ j, f.coeff j = (n.choose j : ℝ)*p j

lemma Form.bound {n p f} (h : Form n p f) : f.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [h, Nat.choose_eq_zero_of_lt hj]
  simp

lemma remove (m n : ℕ) (p : ℕ → ℝ) (f : ℝ[X]) (hf : f.Splits)
    (form : Form (n+m) p f) : ∃ g : ℝ[X], g.Splits ∧ Form n (fun j => p (j+m)) g := by
  induction m generalizing p f with
  | zero => exact ⟨f,hf,form⟩
  | succ m ih =>
    let N := n+m
    let g := C ((N+1 : ℝ)⁻¹) * derivative f
    have step : Form (n+m) (fun j => p (j+1)) g := by
      intro j
      have bin : ((N+1).choose (j+1) : ℝ)*(j+1) = (N+1 : ℝ)*(N.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq N j).symm
      change Form (N+1) p f at form
      unfold g
      rw [coeff_C_mul, coeff_derivative, form]
      change _ = (N.choose j : ℝ) * p (j+1)
      rw [mul_right_comm _ (p _), bin]
      field_simp
    obtain ⟨q,hq,e⟩ := ih _ _ ((rolle f hf).C_mul _) step
    exact ⟨q,hq,by simpa [Nat.add_assoc] using e⟩

lemma reversed {n p f} (h : Form n p f) :
    Form n (fun j => p (n-j)) (reflect n f) := by
  intro j
  rw [coeff_reflect,h]
  by_cases hj : j ≤ n
  · rw [revAt_le hj, Nat.choose_symm hj]
  rw [revAt_eq_self_of_lt (lt_of_not_ge hj), Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
  simp

/-- ring.roots.newton.proof -/
theorem inequality (n k : ℕ) (p : ℕ → ℝ) (f : ℝ[X]) (_deg : f.natDegree = n)
    (form : Form n p f) (realRoots : ∀ z : ℂ, eval₂ Complex.ofRealHom z f = 0 →
      ∃ r : ℝ, (r : ℂ) = z) (hk : 1 ≤ k) (kn : k < n) :
    p (k-1)*p (k+1) ≤ p k ^ 2 := by
  have good : f.Splits := by
    apply Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
    intro z hz
    exact realRoots z (by rw [← eval_map]; exact isRoot_of_mem_roots hz)
  let N := n-k+1
  obtain ⟨g,hg,e⟩ := remove (k-1) N p f good (by rwa [show N+(k-1) = n by unfold N; omega])
  have rev := reverseGood g hg N e.bound
  obtain ⟨q,hq,d⟩ := remove (n-k-1) 2 _ _ rev
    (by rw [show 2+(n-k-1) = N by unfold N; omega]; exact reversed e)
  have cf (j : ℕ) (hj : j ≤ 2) : q.coeff j = (Nat.choose 2 j : ℝ)*p (k+1-j) := by
    rw [d]
    dsimp only
    rw [show N-(j+(n-k-1))+(k-1) = k+1-j by unfold N; omega]
  by_cases a : p (k-1) = 0
  · rw [a,zero_mul]; exact sq_nonneg _
  have top : q.coeff 2 ≠ 0 := by
    rw [cf 2 le_rfl, show k+1-2 = k-1 by omega]
    simpa using a
  have dq := le_natDegree_of_ne_zero top
  obtain ⟨x,hx⟩ := hq.exists_eval_eq_zero (fun h => by
    have : q.natDegree = 0 := natDegree_eq_of_degree_eq_some h
    omega)
  rw [eval_eq_sum_range' (show q.natDegree < 3 from Nat.lt_succ_of_le d.bound)] at hx
  norm_num [Finset.sum_range_succ, cf 0 (by decide), cf 1 (by decide), cf 2 (by decide),
    show k+1-2 = k-1 by omega, Nat.choose] at hx
  have discr : p k ^ 2 - p (k-1)*p (k+1) = (p (k-1)*x+p k)^2 := by
    linear_combination -p (k-1) * hx
  rw [← sub_nonneg, discr]; exact sq_nonneg _

