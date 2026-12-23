import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Tactic

/-!
Tropical polynomials in one variable, their roots, and valuations with real values.
Shared by the certificates on roots, valuations, the two-adic problem, determinants and
Kapranov's theorem.
-/

namespace Arche.Lessons.TropicalGeometry.Univariate

open Finset

/-- The function `x ↦ min_{0 ≤ i ≤ n} (a i + i x)` of a tropical polynomial. -/
noncomputable def trop {n : ℕ} (a : Fin (n + 1) → WithTop ℝ) (x : ℝ) : WithTop ℝ :=
  univ.inf fun i => a i + (((i : ℕ) * x : ℝ) : WithTop ℝ)

/-- The indices at which the minimum at `x` is attained. -/
noncomputable def minimisers {n : ℕ} (a : Fin (n + 1) → WithTop ℝ) (x : ℝ) :
    Finset (Fin (n + 1)) :=
  univ.filter fun i => a i + (((i : ℕ) * x : ℝ) : WithTop ℝ) = trop a x

theorem minimisers_nonempty {n : ℕ} (a : Fin (n + 1) → WithTop ℝ) (x : ℝ) :
    (minimisers a x).Nonempty := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf univ univ_nonempty
    (fun i : Fin (n + 1) => a i + (((i : ℕ) * x : ℝ) : WithTop ℝ))
  exact ⟨i, mem_filter.2 ⟨mem_univ _, hi.symm⟩⟩

/-- `R` consists of `n` numbers `r_j` with `f(x) = a_n + ∑ min(x, r_j)` for all real `x`. -/
def IsRoots {n : ℕ} (a : Fin (n + 1) → WithTop ℝ) (R : Multiset (WithTop ℝ)) : Prop :=
  R.card = n ∧ ∀ x : ℝ, trop a x = a (Fin.last n) + (R.map fun r => min (x : WithTop ℝ) r).sum

/-- A sum with a single smallest term has the valuation of this term. -/
theorem val_sum_of_lt {K ι : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) (s : Finset ι)
    (f : ι → K) (i₀ : ι) (h₀ : i₀ ∈ s) (h : ∀ i ∈ s, i ≠ i₀ → v (f i₀) < v (f i)) :
    v (∑ i ∈ s, f i) = v (f i₀) := by
  classical
  rw [← add_sum_erase s f h₀]
  rcases (s.erase i₀).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · simp [he]
  · have hj' := h j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
    exact v.map_add_eq_of_lt_left (v.map_lt_sum' (lt_of_lt_of_le hj' le_top)
      fun i hi => h i (mem_of_mem_erase hi) (ne_of_mem_erase hi))

theorem val_prod {K ι : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) (s : Finset ι)
    (f : ι → K) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, v.map_mul, ih]

theorem val_coe {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) :
    ∃ r : ℝ, v x = r := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hx)
  exact ⟨r, hr.symm⟩

theorem coe_untopD {x : WithTop ℝ} (h : x ≠ ⊤) : ((x.untopD 0 : ℝ) : WithTop ℝ) = x := by
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 h
  rfl

theorem shift_le {y : WithTop ℝ} {s t : ℝ} :
    (s : WithTop ℝ) ≤ y + (t : WithTop ℝ) ↔ ((s - t : ℝ) : WithTop ℝ) ≤ y := by
  induction y using WithTop.recTopCoe with
  | top => simp
  | coe y => rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe, sub_le_iff_le_add]

theorem shift_lt {y : WithTop ℝ} {s t : ℝ} :
    (s : WithTop ℝ) < y + (t : WithTop ℝ) ↔ ((s - t : ℝ) : WithTop ℝ) < y := by
  induction y using WithTop.recTopCoe with
  | top => simp only [WithTop.top_add, WithTop.coe_lt_top]
  | coe y => rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe, sub_lt_iff_lt_add]

theorem shift_eq {y : WithTop ℝ} {s t : ℝ} :
    y + (t : WithTop ℝ) = (s : WithTop ℝ) ↔ y = ((s - t : ℝ) : WithTop ℝ) := by
  induction y using WithTop.recTopCoe with
  | top => simp only [WithTop.top_add, WithTop.top_ne_coe]
  | coe y => rw [← WithTop.coe_add, WithTop.coe_inj, WithTop.coe_inj, eq_sub_iff_add_eq]

end Arche.Lessons.TropicalGeometry.Univariate
