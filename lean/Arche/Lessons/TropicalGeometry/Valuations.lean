import Arche.Lessons.TropicalGeometry.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Arche.Lessons.TropicalGeometry.Valuations

open Finset Polynomial Univariate

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

/-- The valuations of the coefficients of `F`. -/
noncomputable def coeffs (F : K[X]) : Fin (F.natDegree + 1) → WithTop ℝ := fun i => v (F.coeff i)

/-- `trop(F)(x) = min_i (v(c_i) + i x)`. -/
noncomputable def tropP (F : K[X]) (x : ℝ) : WithTop ℝ := trop (coeffs v F) x

variable {v}

theorem coeffs_last {F : K[X]} (hF : F ≠ 0) : coeffs v F (Fin.last _) ≠ ⊤ :=
  v.ne_top_iff.2 (by simpa using hF)

theorem tropP_le (F : K[X]) (x : ℝ) (i : ℕ) :
    tropP v F x ≤ v (F.coeff i) + ((i * x : ℝ) : WithTop ℝ) := by
  by_cases h : i < F.natDegree + 1
  · exact Finset.inf_le (f := fun i : Fin (F.natDegree + 1) =>
      coeffs v F i + (((i : ℕ) * x : ℝ) : WithTop ℝ)) (mem_univ ⟨i, h⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), v.map_zero, WithTop.top_add]
    exact le_top

theorem tropP_attained (F : K[X]) (x : ℝ) :
    ∃ i : ℕ, v (F.coeff i) + ((i * x : ℝ) : WithTop ℝ) = tropP v F x := by
  obtain ⟨i, hi⟩ := minimisers_nonempty (coeffs v F) x
  exact ⟨i, (mem_filter.1 hi).2⟩

theorem le_tropP {F : K[X]} {x : ℝ} {s : WithTop ℝ}
    (h : ∀ i : ℕ, s ≤ v (F.coeff i) + ((i * x : ℝ) : WithTop ℝ)) : s ≤ tropP v F x :=
  by unfold tropP trop; exact Finset.le_inf fun i _ => h i

theorem tropP_real {F : K[X]} (hF : F ≠ 0) (x : ℝ) : ∃ μ : ℝ, tropP v F x = μ := by
  have h := tropP_le (v := v) F x F.natDegree
  obtain ⟨r, hr⟩ := val_coe v (leadingCoeff_ne_zero.2 hF)
  rw [coeff_natDegree, hr, ← WithTop.coe_add] at h
  obtain ⟨μ, hμ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  exact ⟨μ, hμ.symm⟩

/-- Step 1. The product of the first smallest terms is not cancelled. -/
theorem trop_mul {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (x : ℝ) :
    tropP v (F * G) x = tropP v F x + tropP v G x := by
  classical
  obtain ⟨μ, hμ⟩ := tropP_real (v := v) hF x
  obtain ⟨ν, hν⟩ := tropP_real (v := v) hG x
  have hc : ∀ i : ℕ, ((μ - i * x : ℝ) : WithTop ℝ) ≤ v (F.coeff i) := fun i =>
    shift_le.1 (hμ ▸ tropP_le F x i)
  have hd : ∀ j : ℕ, ((ν - j * x : ℝ) : WithTop ℝ) ≤ v (G.coeff j) := fun j =>
    shift_le.1 (hν ▸ tropP_le G x j)
  have hi := tropP_attained (v := v) F x
  have hj := tropP_attained (v := v) G x
  rw [hμ] at hi
  rw [hν] at hj
  -- the first smallest terms
  set i₀ := Nat.find hi with hi₀
  set j₀ := Nat.find hj with hj₀
  have ei : v (F.coeff i₀) = ((μ - i₀ * x : ℝ) : WithTop ℝ) := shift_eq.1 (Nat.find_spec hi)
  have ej : v (G.coeff j₀) = ((ν - j₀ * x : ℝ) : WithTop ℝ) := shift_eq.1 (Nat.find_spec hj)
  have li : ∀ i < i₀, ((μ - i * x : ℝ) : WithTop ℝ) < v (F.coeff i) := fun i h =>
    lt_of_le_of_ne (hc i) fun e => Nat.find_min hi h (shift_eq.2 e.symm)
  have lj : ∀ j < j₀, ((ν - j * x : ℝ) : WithTop ℝ) < v (G.coeff j) := fun j h =>
    lt_of_le_of_ne (hd j) fun e => Nat.find_min hj h (shift_eq.2 e.symm)
  have cast : ∀ i j k : ℕ, i + j = k → ((μ + ν - k * x : ℝ) : WithTop ℝ) =
      ((μ - i * x : ℝ) : WithTop ℝ) + ((ν - j * x : ℝ) : WithTop ℝ) := fun i j k h => by
    rw [← WithTop.coe_add, ← h, WithTop.coe_inj]; push_cast; ring
  rw [hμ, hν, ← WithTop.coe_add]
  refine le_antisymm ?_ (le_tropP fun k => shift_le.2 ?_)
  · refine (tropP_le (F * G) x (i₀ + j₀)).trans (le_of_eq (shift_eq.2 ?_))
    have e0 : v (F.coeff i₀ * G.coeff j₀) = ((μ + ν - (i₀ + j₀ : ℕ) * x : ℝ) : WithTop ℝ) := by
      rw [v.map_mul, ei, ej, cast i₀ j₀ _ rfl]
    rw [coeff_mul, val_sum_of_lt v _ (fun p : ℕ × ℕ => F.coeff p.1 * G.coeff p.2) (i₀, j₀)
      (mem_antidiagonal.2 rfl), e0]
    rintro ⟨i, j⟩ hp hne
    have hp := mem_antidiagonal.1 hp
    simp only at hp ⊢
    rw [e0, v.map_mul, cast i j _ hp]
    have : i < i₀ ∨ j < j₀ := by
      by_contra hcon
      push Not at hcon
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
    rcases this with h | h
    · exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top (li i h) (hd j)
    · exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top (hc i) (lj j h)
  · rw [coeff_mul]
    refine v.map_le_sum fun p hp => ?_
    rw [v.map_mul, cast _ _ _ (mem_antidiagonal.1 hp)]
    exact add_le_add (hc _) (hd _)

theorem trop_C (c : K) (x : ℝ) : tropP v (C c) x = v c := by
  refine le_antisymm ((tropP_le (C c) x 0).trans (by simp)) (le_tropP fun i => ?_)
  rcases i with _ | i
  · simp
  · rw [coeff_C_succ, v.map_zero, WithTop.top_add]; exact le_top

theorem trop_X_sub_C (α : K) (x : ℝ) : tropP v (X - C α) x = min (x : WithTop ℝ) (v α) := by
  refine le_antisymm (le_min ?_ ?_) (le_tropP fun i => ?_)
  · exact (tropP_le _ x 1).trans (by simp [coeff_X])
  · exact (tropP_le _ x 0).trans (by simp [v.map_neg])
  · rcases i with _ | _ | i
    · simp [v.map_neg]
    · simp [coeff_X]
    · have : (X - C α).coeff (i + 1 + 1) = 0 := by simp [coeff_X]
      rw [this, v.map_zero, WithTop.top_add]; exact le_top

/-- The polynomial `c (X - α_1) ⋯ (X - α_n)`. -/
noncomputable def split (c : K) (s : Multiset K) : K[X] := C c * (s.map fun α => X - C α).prod

theorem prod_ne (s : Multiset K) : (s.map fun α => X - C α).prod ≠ 0 :=
  (monic_multisetProd_X_sub_C s).ne_zero

theorem split_ne {c : K} (hc : c ≠ 0) (s : Multiset K) : split c s ≠ 0 :=
  mul_ne_zero (C_ne_zero.2 hc) (prod_ne s)

theorem split_natDegree {c : K} (hc : c ≠ 0) (s : Multiset K) :
    (split c s).natDegree = s.card := by
  rw [split, natDegree_C_mul hc, natDegree_multiset_prod_X_sub_C_eq_card]

theorem split_last (c : K) (s : Multiset K) :
    coeffs v (split c s) (Fin.last _) = v c := by
  rw [coeffs, Fin.val_last, coeff_natDegree, split, leadingCoeff_mul, leadingCoeff_C,
    (monic_multisetProd_X_sub_C s).leadingCoeff, mul_one]

/-- Step 2, the function of a product of linear factors. -/
theorem trop_split {c : K} (hc : c ≠ 0) (s : Multiset K) (x : ℝ) :
    tropP v (split c s) x = v c + ((s.map v).map fun r => min (x : WithTop ℝ) r).sum := by
  rw [split, trop_mul (C_ne_zero.2 hc) (prod_ne s), trop_C]
  congr 1
  induction s using Multiset.induction_on with
  | empty => simpa using trop_C (v := v) 1 x
  | cons α s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, trop_mul (X_sub_C_ne_zero α) (prod_ne s), ih,
      trop_X_sub_C, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons]

theorem isRoots_split {c : K} (hc : c ≠ 0) (s : Multiset K) :
    IsRoots (coeffs v (split c s)) (s.map v) := by
  refine ⟨by rw [Multiset.card_map, split_natDegree hc], fun x => ?_⟩
  rw [split_last c]
  exact trop_split hc s x

/-- geo.tropical.valuations.proof. For a field with a real valuation: (a) `trop` turns products
into sums; (b) the tropical roots of `c (X - α_1) ⋯ (X - α_n)` are the `v(α_j)`, as a multiset. -/
theorem valuations (v : AddValuation K (WithTop ℝ)) :
    (∀ F G : K[X], F ≠ 0 → G ≠ 0 → ∀ x : ℝ, tropP v (F * G) x = tropP v F x + tropP v G x) ∧
    ∀ (c : K) (s : Multiset K), c ≠ 0 → ∀ F : K[X], F = C c * (s.map fun α => X - C α).prod →
      ∀ R : Multiset (WithTop ℝ), IsRoots (coeffs v F) R ↔ R = s.map v := by
  refine ⟨fun F G hF hG x => trop_mul hF hG x, ?_⟩
  rintro c s hc F rfl R
  constructor
  · intro hR
    exact (Roots.roots (coeffs_last (split_ne hc s))).1.unique hR (isRoots_split hc s)
  · rintro rfl
    exact isRoots_split hc s

/-- Over an algebraically closed field a corner of `trop(F)` at `x` gives a root of `F` with the
valuation `x`, by the two theorems on tropical roots. -/
theorem exists_root_of_corner [IsAlgClosed K] {F : K[X]} (hF : F ≠ 0) {x μ : ℝ}
    (h : ∀ i : ℕ, (μ : WithTop ℝ) ≤ v (F.coeff i) + ((i * x : ℝ) : WithTop ℝ)) {i j : ℕ}
    (hij : i ≠ j) (hi : v (F.coeff i) + ((i * x : ℝ) : WithTop ℝ) = μ)
    (hj : v (F.coeff j) + ((j * x : ℝ) : WithTop ℝ) = μ) : ∃ α ∈ F.roots, v α = x := by
  have hμ : tropP v F x = μ := le_antisymm (hi ▸ tropP_le F x i) (le_tropP h)
  have hR : IsRoots (coeffs v F) (F.roots.map v) :=
    ((valuations v).2 F.leadingCoeff F.roots (leadingCoeff_ne_zero.2 hF) F
      (IsAlgClosed.splits F).eq_prod_roots _).2 rfl
  have small : ∀ k : ℕ, v (F.coeff k) + ((k * x : ℝ) : WithTop ℝ) = μ → k < F.natDegree + 1 := by
    intro k hk
    by_contra hc
    rw [coeff_eq_zero_of_natDegree_lt (by omega), v.map_zero, WithTop.top_add] at hk
    exact WithTop.top_ne_coe hk
  have := (((Roots.roots (coeffs_last hF)).2 _ hR).2 x).1.2
    ⟨⟨i, small i hi⟩, mem_filter.2 ⟨mem_univ _, hi.trans hμ.symm⟩,
      ⟨j, small j hj⟩, mem_filter.2 ⟨mem_univ _, hj.trans hμ.symm⟩,
      fun e => hij (congrArg Fin.val e)⟩
  exact Multiset.mem_map.1 this

end Arche.Lessons.TropicalGeometry.Valuations
