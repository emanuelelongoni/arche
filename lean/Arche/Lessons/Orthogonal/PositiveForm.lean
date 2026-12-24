import Mathlib
/-!
Orthogonalisation of `1, x, x², …` for a linear functional `L` on real polynomials with
`L (f²) > 0` for `f ≠ 0`, and the recurrence of the resulting polynomials. No measure is used.
-/
noncomputable section
open Polynomial
namespace Arche.Lessons.Orthogonal.PositiveForm

variable (L : ℝ[X] →ₗ[ℝ] ℝ)

/-- `p n` is monic of degree `n` and orthogonal to all polynomials of smaller degree. -/
def Ortho (p : ℕ → ℝ[X]) : Prop :=
  ∀ n, (p n).Monic ∧ (p n).natDegree = n ∧ ∀ q : ℝ[X], q.degree < n → L (p n * q) = 0

/-- Orthogonalisation of the powers of `x`. -/
def gs (n : ℕ) : ℝ[X] :=
  X^n - ∑ k : Fin n, (L (X^n * gs k) / L (gs k * gs k)) • gs k
termination_by n
decreasing_by exact k.2

lemma gs_eq (n : ℕ) : gs L n =
    X^n - ∑ k ∈ Finset.range n, (L (X^n * gs L k) / L (gs L k * gs L k)) • gs L k := by
  rw [gs, Finset.sum_range (fun k => (L (X^n * gs L k) / L (gs L k * gs L k)) • gs L k)]

lemma gs_monic (n : ℕ) : (gs L n).Monic ∧ (gs L n).degree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have low : (∑ k ∈ Finset.range n,
        (L (X^n * gs L k) / L (gs L k * gs L k)) • gs L k).degree < (n : WithBot ℕ) := by
      apply mem_degreeLT.mp
      apply Submodule.sum_mem
      intro k hk
      apply Submodule.smul_mem
      rw [mem_degreeLT, (ih k (Finset.mem_range.mp hk)).2]
      exact_mod_cast Finset.mem_range.mp hk
    rw [gs_eq]
    refine ⟨monic_X_pow_sub low, ?_⟩
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

/-- A property that passes to linear combinations holds below degree `n` if it holds for `p i`. -/
lemma low_induction {p : ℕ → ℝ[X]} (hp : ∀ n, (p n).Monic ∧ (p n).degree = n) {n : ℕ}
    (W : Submodule ℝ ℝ[X]) (h : ∀ i < n, p i ∈ W) (q : ℝ[X]) (hq : q.degree < n) : q ∈ W := by
  let S : Polynomial.Sequence ℝ := ⟨p, fun i => (hp i).2⟩
  have H := mem_degreeLT.mpr hq
  rw [← S.span_degreeLT (fun i _ => by
    rw [show (S i).leadingCoeff = 1 from (hp i).1]; exact isUnit_one)] at H
  refine Submodule.span_le.mpr ?_ H
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

lemma all_induction {p : ℕ → ℝ[X]} (hp : ∀ n, (p n).Monic ∧ (p n).degree = n)
    (W : Submodule ℝ ℝ[X]) (h : ∀ i, p i ∈ W) (q : ℝ[X]) : q ∈ W :=
  low_induction hp (n := q.natDegree+1) W (fun i _ => h i) q
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))

variable {L}

lemma Ortho.degree {p : ℕ → ℝ[X]} (o : Ortho L p) (n : ℕ) :
    (p n).Monic ∧ (p n).degree = n :=
  ⟨(o n).1, by rw [degree_eq_natDegree (o n).1.ne_zero, (o n).2.1]⟩

/-- Pairwise orthogonal monic polynomials of degrees `0, 1, 2, …` are orthogonal to all
polynomials of smaller degree. -/
lemma ortho_of_pairs {p : ℕ → ℝ[X]} (hp : ∀ n, (p n).Monic ∧ (p n).degree = n)
    (h : ∀ n, ∀ i < n, L (p n * p i) = 0) : Ortho L p := fun n =>
  ⟨(hp n).1, natDegree_eq_of_degree_eq_some (hp n).2, fun q hq =>
    low_induction hp (LinearMap.ker (L ∘ₗ LinearMap.mulLeft ℝ (p n)))
      (fun i hi => by simpa using h n i hi) q hq⟩

variable (pos : ∀ f : ℝ[X], f ≠ 0 → 0 < L (f*f))
include pos

lemma gs_ortho : Ortho L (gs L) := by
  apply ortho_of_pairs (gs_monic L)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    have pair : ∀ k ∈ Finset.range n, k ≠ i → L (gs L k * gs L i) = 0 := by
      intro k hk hne
      rcases lt_or_gt_of_ne hne with l | l
      · rw [mul_comm]; exact ih i hi k l
      · exact ih k (Finset.mem_range.mp hk) i l
    rw [gs_eq, sub_mul, map_sub, Finset.sum_mul, map_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [smul_mul_assoc, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ (pos _ (gs_monic L i).1.ne_zero).ne', sub_self]
    · intro k hk hne
      rw [smul_mul_assoc, map_smul, pair k hk hne, smul_zero]

theorem exists_ortho : ∃ p, Ortho L p := ⟨gs L, gs_ortho pos⟩

theorem ortho_unique {p q : ℕ → ℝ[X]} (hp : Ortho L p) (hq : Ortho L q) : p = q := by
  funext n
  by_contra hne
  have low : (p n - q n).degree < (n : WithBot ℕ) := by
    have := degree_sub_lt_left ((hp.degree n).2.trans (hq.degree n).2.symm)
      (hp n).1.ne_zero ((hp n).1.trans (hq n).1.symm)
    rwa [(hp.degree n).2] at this
  have := pos _ (sub_ne_zero.mpr hne)
  rw [sub_mul, map_sub, (hp n).2.2 _ low, (hq n).2.2 _ low, sub_zero] at this
  exact this.false

/-- The recurrence uses only that `⟨xf,g⟩ = ⟨f,xg⟩` and that the form is positive. -/
theorem Ortho.recurrence {p : ℕ → ℝ[X]} (o : Ortho L p) :
    ∃ a b : ℕ → ℝ, p 0 = 1 ∧ p 1 = X - C (a 0) ∧
      (∀ n, p (n+2) = (X - C (a (n+1))) * p (n+1) - C (b (n+1)) * p n) ∧
      ∀ n, 0 < b (n+1) ∧ b (n+1) = L (p (n+1) * p (n+1)) / L (p n * p n) := by
  have d := o.degree
  have hpos (n : ℕ) : 0 < L (p n * p n) := pos _ (o n).1.ne_zero
  have pair {i j : ℕ} (h : i ≠ j) : L (p i * p j) = 0 := by
    rcases lt_or_gt_of_ne h with l | l
    · rw [mul_comm]; exact (o j).2.2 _ (by rw [(d i).2]; exact_mod_cast l)
    · exact (o i).2.2 _ (by rw [(d j).2]; exact_mod_cast l)
  -- `x p_n - p_{n+1}` has degree at most `n`.
  have tail (n : ℕ) : (X * p n - p (n+1)).degree < ((n+1 : ℕ) : WithBot ℕ) := by
    have e : (X * p n).degree = ((n+1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, (d n).2, add_comm]; rfl
    have := degree_sub_lt_left (e.trans (d (n+1)).2.symm) (monic_X.mul (o n).1).ne_zero
      ((monic_X.mul (o n).1).trans (o (n+1)).1.symm)
    rwa [e] at this
  -- A polynomial of degree at most `n` that is orthogonal to `p_0, …, p_n` is zero.
  have zero (n : ℕ) (r : ℝ[X]) (hr : r.degree < (n : WithBot ℕ))
      (h : ∀ i < n, L (r * p i) = 0) : r = 0 := by
    by_contra hne
    have : r ∈ LinearMap.ker (L ∘ₗ LinearMap.mulLeft ℝ r) :=
      low_induction d _ (fun i hi => by simpa using h i hi) r hr
    exact (pos r hne).ne' (by simpa using this)
  let a (n : ℕ) := L (X * p n * p n) / L (p n * p n)
  let b (n : ℕ) := L (p n * p n) / L (p (n-1) * p (n-1))
  have first : p 0 = 1 := by
    have := (o 0).2.1
    rw [eq_C_of_natDegree_eq_zero this]
    have h := (o 0).1
    rw [Monic, leadingCoeff, this] at h
    rw [h, C_1]
  refine ⟨a, b, first, ?_, ?_, fun n => ⟨div_pos (hpos _) (hpos _), rfl⟩⟩
  · have := zero 1 (X * p 0 - p 1 - a 0 • p 0) (by
      apply mem_degreeLT.mp
      exact Submodule.sub_mem _ (mem_degreeLT.mpr (tail 0))
        (Submodule.smul_mem _ _ (mem_degreeLT.mpr (by rw [(d 0).2]; exact_mod_cast one_pos))))
      (by
        intro i hi
        obtain rfl : i = 0 := by omega
        rw [sub_mul, sub_mul, map_sub, map_sub, pair (by omega : 1 ≠ 0), smul_mul_assoc, map_smul,
          smul_eq_mul, div_mul_cancel₀ _ (hpos 0).ne', sub_zero, sub_self])
    rw [first, smul_eq_C_mul] at this
    linear_combination -this
  · intro n
    have key := zero (n+2) (X * p (n+1) - p (n+2) - a (n+1) • p (n+1) - b (n+1) • p n) (by
      apply mem_degreeLT.mp
      refine Submodule.sub_mem _ (Submodule.sub_mem _ (mem_degreeLT.mpr (tail (n+1)))
        (Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_)))
        (Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_))
      · rw [(d (n+1)).2]; exact_mod_cast Nat.lt_succ_self _
      · rw [(d n).2]; exact_mod_cast (by omega : n < n+2))
      (by
        intro i hi
        have ex : (X * p (n+1) - p (n+2) - a (n+1) • p (n+1) - b (n+1) • p n) * p i =
            X * p (n+1) * p i - p (n+2) * p i - a (n+1) • (p (n+1) * p i)
              - b (n+1) • (p n * p i) := by
          simp only [smul_eq_C_mul]; ring
        rw [ex, map_sub, map_sub, map_sub, map_smul, map_smul, pair (by omega : n+2 ≠ i),
          smul_eq_mul, smul_eq_mul]
        rcases Nat.lt_trichotomy i n with h | h | h
        · rw [pair (by omega : n+1 ≠ i), pair (by omega : n ≠ i),
            show X * p (n+1) * p i = p (n+1) * (X * p i) by ring, (o (n+1)).2.2 _ (by
              rw [degree_mul, degree_X, (d i).2, add_comm]; exact_mod_cast (by omega : i+1 < n+1))]
          ring
        · subst h
          have t := (o (i+1)).2.2 _ (tail i)
          rw [mul_sub, map_sub] at t
          rw [pair (by omega : i+1 ≠ i), show X * p (i+1) * p i = p (i+1) * (X * p i) by ring,
            sub_eq_zero.mp t]
          change _ - 0 - _ * 0 - L (p (i+1) * p (i+1)) / L (p i * p i) * _ = 0
          rw [div_mul_cancel₀ _ (hpos i).ne']; ring
        · obtain rfl : i = n+1 := by omega
          rw [pair (by omega : n ≠ n+1), div_mul_cancel₀ _ (hpos (n+1)).ne']; ring)
    rw [smul_eq_C_mul, smul_eq_C_mul] at key
    linear_combination -key

end Arche.Lessons.Orthogonal.PositiveForm
