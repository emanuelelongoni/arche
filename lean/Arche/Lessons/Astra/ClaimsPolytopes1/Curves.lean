import Arche.Lessons.Astra.ClaimsPolytopes1.CurvesCount
import Arche.Lessons.Astra.ClaimsPolytopes1.CurvesFaces

/-! The law "The solid of curves". -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Curves

open Polynomial Arche.Lessons.Polytopes Shared CurvesCount CurvesBase CurvesFaces

variable {n d : ℕ} {t : Fin n → ℝ}

lemma sign_cases (S : Finset (Fin n)) (j : Fin n) :
    polarity S j = 1 ∨ polarity S j = -1 := by
  apply sq_eq_one_iff.mp
  rw [polarity, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by split <;> norm_num

/-- Each factor contributes a minus sign precisely for a root to the right. -/
lemma sign (mono : StrictMono t) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
    0 < polarity S j * ∏ i ∈ S, (t j - t i) := by
  rw [polarity, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i hi => ?_
  split
  · next h => exact mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr (mono h))
  · next h =>
    have lt := lt_of_le_of_ne (not_lt.mp h) (show i ≠ j from fun e => hj (e ▸ hi))
    exact mul_pos zero_lt_one (sub_pos.mpr (mono lt))

lemma pattern_of_corner (mono : StrictMono t) (hn : d < n)
    {x : Coeff d} (hx : x ∈ (solid d t).extremePoints ℝ) : zeros t x ∈ good n d := by
  have size := (corner mono hn hx.1).mp hx
  obtain ⟨a, eq⟩ := Cyclic.only_one mono (zeros t x) size (deg x) fun _ hi => mem_zeros.mp hi
  have same (j) (hj : j ∉ zeros t x) :
      0 < a * ∏ i ∈ zeros t x, (t j - t i) := by
    have pos := lt_of_le_of_ne ((mem.mp hx.1).1 j) (Ne.symm (mt mem_zeros.mpr hj))
    rw [val_eq, eq, eval_mul, eval_C] at pos
    simpa [eval_prod] using pos
  by_cases ha : 0 ≤ a
  · refine Or.inl ⟨size, fun j hj => ?_⟩
    have pos := pos_of_mul_pos_right (same j hj) ha
    exact (sign_cases _ _).resolve_right fun e => by
      have h := sign mono _ _ hj
      rw [e, neg_one_mul] at h
      linarith
  · refine Or.inr ⟨size, fun j hj => ?_⟩
    exact (sign_cases _ _).resolve_left fun e => by
      have h := sign mono _ _ hj
      rw [e, one_mul] at h
      exact ha (pos_of_mul_pos_left (same j hj) h.le).le

lemma corner_of_pattern (mono : StrictMono t) (hn : d < n)
    {S : Finset (Fin n)} {r : ℝ} (h : S ∈ patterns n d r) :
    ∃ x ∈ (solid d t).extremePoints ℝ, zeros t x = S := by
  let p : ℝ[X] := C r * ∏ i ∈ S, (X - C (t i))
  have degp : p.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card, h.1]
  have z (i) (hi : i ∈ S) : p.eval (t i) = 0 := by
    simp [p, eval_prod]
    exact Or.inr (Finset.prod_eq_zero hi (sub_self _))
  have pos (j) (hj : j ∉ S) : 0 < p.eval (t j) := by
    have result := sign mono S j hj
    rw [h.2 j hj] at result
    simpa [p, eval_prod] using result
  obtain ⟨x, hx, hz⟩ := normalize degp (h.1.trans_lt hn) z pos
  exact ⟨x, (corner mono hn hx).mpr (by rw [hz, h.1]), hz⟩

theorem vertices (mono : StrictMono t) (hn : d < n) :
    Set.BijOn (zeros t) ((solid d t).extremePoints ℝ) (good n d) := by
  refine ⟨fun _ h => pattern_of_corner mono hn h, ?_, ?_⟩
  · intro x hx y hy h
    have hxy := self_mem hx.1
    rw [h, section_eq hy.1] at hxy
    exact TwoDescriptions.vertex_unique hy hxy.2
  · rintro S (h|h) <;> exact corner_of_pattern mono hn h

lemma vertex_number (mono : StrictMono t) (hn : d < n) :
    ((solid d t).extremePoints ℝ).ncard = (good n d).ncard := by
  have h := vertices mono hn
  rw [← h.image_eq, h.injOn.ncard_image]

/-- The constant polynomial is in the relative interior of the slice. -/
lemma ball (hn : d < n) :
    ∃ x ∈ solid d t, ∃ ε : ℝ, 0 < ε ∧
      ∀ y, total d t y = 1 → dist y x < ε → y ∈ solid d t := by
  obtain ⟨x, hx, hz⟩ := flat (t := t) hn
  have pos (i) : 0 < value d t i x := by
    refine lt_of_le_of_ne ((mem.mp hx).1 i) fun e => ?_
    have m := mem_zeros.mpr e.symm
    simp [hz] at m
  have each (i) : ∀ᶠ y in nhds x, 0 < value d t i y :=
    ((value d t i).continuous_of_finiteDimensional.tendsto x).eventually (lt_mem_nhds (pos i))
  obtain ⟨ε, p, sub⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr each)
  exact ⟨x, hx, ε, p, fun y h hy => mem.mpr ⟨fun i => (sub hy i).le, h⟩⟩

lemma reindex (d : ℕ) (t : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    solid d (t ∘ e) = solid d t := by
  ext x
  rw [mem, mem, total_eq, total_eq]
  have vals (i) : value d (t ∘ e) i x = value d t (e i) x := rfl
  simp_rw [vals]
  rw [Equiv.sum_comp e (fun i => value d t i x)]
  refine and_congr_left' ⟨fun h i => ?_, fun h i => h (e i)⟩
  simpa using h (e.symm i)

/-- The solid of curves. Points are the d+1 coefficients of the polynomial
in the normalization hyperplane. No ordering of the distinct nodes is assumed. -/
theorem curves_solid (ht : Function.Injective t) (hd : 2 ≤ d) (hn : d < n) :
    IsPolytope (solid d t) ∧ Bornology.IsBounded (solid d t) ∧
    dim (solid d t) = d ∧ faceNumber (solid d t) (d - 1) = n ∧
    (∀ m, d = 2*m → ((solid d t).extremePoints ℝ).ncard =
      (n-m).choose m + (n-m-1).choose (m-1)) ∧
    (∀ m, d = 2*m+1 → ((solid d t).extremePoints ℝ).ncard =
      2 * (n-m-1).choose m) := by
  have mono := (Tuple.monotone_sort t).strictMono_of_injective
    (ht.comp (Tuple.sort t).injective)
  rw [← reindex d t (Tuple.sort t)]
  refine ⟨polytope mono hn, bounded mono hn, solid_dim mono hn, walls mono hd hn, ?_, ?_⟩
  · rintro m rfl
    exact (vertex_number mono hn).trans (even_count m (by omega) hn)
  · rintro m rfl
    exact (vertex_number mono hn).trans (odd_count m hn)

end Arche.Lessons.Astra.ClaimsPolytopes1.Curves
