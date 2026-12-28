import Mathlib
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Balance
open Polynomial
noncomputable section
/-- After changing charts the leading coefficient is b'^(2v) g(1/b'). -/
def other (v : ℕ) (g : ℂ[X]) := g.reverse * X^(2*v-g.natDegree)

lemma transition (v : ℕ) (g : ℂ[X]) (deg : g.natDegree ≤ 2*v) (x : ℂ) (hx : x ≠ 0) :
    (other v g).eval x = x^(2*v) * g.eval x⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ g
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow, ← div_eq_mul_inv] at e
  rw [other, eval_mul, eval_pow, eval_X, (div_eq_iff (pow_ne_zero _ hx)).mp e,
    mul_assoc, ← pow_add, Nat.add_sub_of_le deg, mul_comm]

lemma finiteRoots (g : ℂ[X]) :
    (∑ z ∈ g.roots.toFinset, rootMultiplicity z g) = g.natDegree := by
  simp_rw [← count_roots]
  exact (Multiset.toFinset_sum_count_eq _).trans (IsAlgClosed.splits g).natDegree_eq_card_roots.symm

/-- At the two chart origins remove the order of the adjacent line, zero if absent.
All other finite contacts are unchanged. -/
def contacts (v l r : ℕ) (g : ℂ[X]) :=
  (∑ z ∈ insert 0 g.roots.toFinset, (rootMultiplicity z g - if z = 0 then l else 0)) +
    (rootMultiplicity 0 (other v g) - r)

lemma chain (v l r : ℕ) (g : ℂ[X]) (hg : g ≠ 0) (deg : g.natDegree ≤ 2*v)
    (hl : l ≤ rootMultiplicity 0 g) (hr : r ≤ rootMultiplicity 0 (other v g)) :
    2*v = l + r + contacts v l r g ∧ l+r ≤ 2*v ∧
    (2*v = l+r ↔ contacts v l r g = 0) := by
  have inf : rootMultiplicity 0 (other v g) = 2*v - g.natDegree := by
    rw [other, rootMultiplicity_eq_natTrailingDegree',
      natTrailingDegree_mul_X_pow (mt reverse_eq_zero.mp hg), natTrailingDegree_reverse, zero_add]
  have zeros : (∑ z ∈ insert 0 g.roots.toFinset, rootMultiplicity z g) = g.natDegree := by
    by_cases h : 0 ∈ g.roots.toFinset
    · simpa [Finset.insert_eq_of_mem h] using finiteRoots g
    rw [Finset.sum_insert h, finiteRoots, ← count_roots, Multiset.count_eq_zero.mpr
      (by simpa using h), zero_add]
  have eq : 2*v = l+r+contacts v l r g := by
    unfold contacts
    rw [Finset.sum_tsub_distrib, zeros, Finset.sum_ite_eq', ite_eq_left (Finset.mem_insert_self _ _)]
    · have le : l ≤ g.natDegree := hl.trans (by rw [rootMultiplicity_eq_natTrailingDegree']; exact g.natTrailingDegree_le_natDegree)
      omega
    · intro z _
      split
      · subst z; exact hl
      · exact Nat.zero_le _
  exact ⟨eq, by omega, by omega⟩

/-- The order on the middle curve is the least total degree divided by two.
At a pole the exponents in the b₁-coordinate are increasing in b. -/
lemma minAtPole (n v : ℕ) (hn : 2 ≤ n) (B : Finset ℕ) (hb : B.Nonempty) :
    B.inf' hb (fun b => (((n : ℝ)-1)*v+b)/n) =
      (((n : ℝ)-1)*v+B.min' hb)/n := by
  apply le_antisymm (Finset.inf'_le _ (B.min'_mem hb))
  apply Finset.le_inf'
  intro b h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add_right (by exact_mod_cast B.min'_le b h) _

lemma middle {k : ℕ} (N v c : ℕ) (n e adj contact : Fin k → ℕ)
    (hN : 0 < N) (hn : ∀ i, 2 ≤ n i)
    (pole : (∑ i, (1 - 1 / (n i : ℝ))) = 2 - 2 / N)
    (degree : 2*(v : ℝ) = (∑ i, (e i : ℝ)*N/n i) + c*N)
    (localOrder : ∀ i, (adj i : ℝ) + contact i = (((n i : ℝ)-1)*v + e i)/n i) :
    2*v = (∑ i, adj i) + (c + ∑ i, contact i) ∧ (∑ i, adj i) ≤ 2*v ∧
    (2*v = (∑ i, adj i) ↔ c = 0 ∧ ∀ i, contact i = 0) := by
  have eq (i : Fin k) : (adj i : ℝ) + contact i =
      (1-1/(n i : ℝ))*v + (e i*N/(n i : ℝ))/N := by
    have := hn i
    rw [localOrder]
    field_simp
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, pole,
    ← Finset.sum_div, eq_sub_of_add_eq degree.symm] at total
  have h : 2*v = (∑ i, adj i) + (c + ∑ i, contact i) := by
    have nz : (N : ℝ) ≠ 0 := by positivity
    field_simp at total
    exact_mod_cast (show 2*(v : ℝ) = (∑ i, (adj i : ℝ)) + (c + ∑ i, (contact i : ℝ)) by
      apply mul_left_cancel₀ nz; linarith)
  refine ⟨h,by omega,?_⟩
  rw [h, Nat.add_eq_left, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)]
  simp

/-- The two kinds of line, in the coordinates of chain and three-chains.
For an absent neighbour its order is zero. At a pole B records the exponents
of y in the lowest homogeneous part, so the multiplicity is min B. -/
theorem certificate :
    (∀ (v l r : ℕ) (g : ℂ[X]), g ≠ 0 → g.natDegree ≤ 2*v →
      l ≤ rootMultiplicity 0 g → r ≤ rootMultiplicity 0 (other v g) →
      (∀ x ≠ (0 : ℂ), (other v g).eval x = x^(2*v) * g.eval x⁻¹) ∧
      2*v = l + r + contacts v l r g ∧ l+r ≤ 2*v ∧
      (2*v = l+r ↔ contacts v l r g = 0)) ∧
    (∀ {k : ℕ} (N v c : ℕ) (n adj contact : Fin k → ℕ)
      (B : Fin k → Finset ℕ) (hb : ∀ i, (B i).Nonempty),
      0 < N → (∀ i, 2 ≤ n i) →
      (∑ i, (1 - 1 / (n i : ℝ))) = 2 - 2 / N →
      2*(v : ℝ) = (∑ i, ((B i).min' (hb i) : ℝ)*N/n i) + c*N →
      (∀ i, (adj i : ℝ) + contact i = (B i).inf' (hb i)
        (fun b => (((n i : ℝ)-1)*v+b)/n i)) →
      2*v = (∑ i, adj i) + (c + ∑ i, contact i) ∧ (∑ i, adj i) ≤ 2*v ∧
      (2*v = (∑ i, adj i) ↔ c = 0 ∧ ∀ i, contact i = 0)) := by
  refine ⟨fun v l r g hg hd hl hr =>
    ⟨transition v g hd, chain v l r g hg hd hl hr⟩, ?_⟩
  intro k N v c n adj contact B hb hN hn pole degree localEq
  exact middle N v c n (fun i => (B i).min' (hb i)) adj contact hN hn pole degree
    (fun i => (localEq i).trans (minAtPole _ _ (hn i) _ (hb i)))

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Balance
