import Mathlib

open Matrix Finset Module
namespace Arche.Lessons.Positive.Dominant

variable {ι : Type} [Fintype ι]

private lemma bound (b : ι → ℝ) (hb : ∀ j, 0 < b j) (hs : ∑ j, b j = 1)
    (z : ι → ℂ) (M : ℝ) (hm : ∀ j, ‖z j‖ ≤ M) :
    ‖∑ j, (b j : ℂ) * z j‖ ≤ M := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, b j * M := sum_le_sum fun j _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb j).le]
      exact mul_le_mul_of_nonneg_left (hm j) (hb j).le
    _ = M := by rw [← sum_mul, hs, one_mul]

-- The equality case of the maximum-modulus estimate.
private lemma rigid (b : ι → ℝ) (hb : ∀ j, 0 < b j) (hs : ∑ j, b j = 1)
    (z : ι → ℂ) (c : ℂ) (hc : c ≠ 0) (he : ∑ j, (b j : ℂ) * z j = c)
    (hm : ∀ j, ‖z j‖ ≤ ‖c‖) : ∀ j, z j = c := by
  let u := fun j => z j / c
  have hn (j) : ‖u j‖ ≤ 1 := by
    rw [show u j = _ from rfl, norm_div]
    exact div_le_one_of_le₀ (hm j) (norm_nonneg _)
  have avg : ∑ j, (b j : ℂ) * u j = 1 := by
    simp only [u, ← mul_div_assoc, ← sum_div, he, div_self hc]
  have re : ∑ j, b j * (u j).re = ∑ j, b j := by
    simpa [Complex.re_sum, hs] using congrArg Complex.re avg
  have all := (sum_eq_sum_iff_of_le (fun j _ =>
    mul_le_of_le_one_right (hb j).le ((Complex.re_le_norm (u j)).trans (hn j)))).mp re
  intro j
  have hr : (u j).re = 1 := mul_left_cancel₀ (hb j).ne'
    ((all j (mem_univ _)).trans (mul_one _).symm)
  have hi : (u j).im = 0 := by
    have q := pow_le_pow_left₀ (norm_nonneg _) (hn j) 2
    rw [Complex.sq_norm, Complex.normSq_apply, hr] at q
    nlinarith
  exact (div_eq_one_iff_eq hc).mp (Complex.ext hr hi)

variable [Nonempty ι] [DecidableEq ι]

/-- lin.positive.perron-dominant.proof. Eigenvectors, strict dominance and algebraic simplicity. -/
theorem dominant (A : Matrix ι ι ℝ) (ha : ∀ i j, 0 < A i j)
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) (r : ℝ) (hr : 0 < r) (he : A *ᵥ v = r • v) :
    let T : End ℂ (ι → ℂ) := (A.map Complex.ofReal).toLin'
    (∀ μ : ℂ, T.HasEigenvalue μ → μ ≠ r → ‖μ‖ < r) ∧
    (∀ z, T z = (r : ℂ) • z → ∃ c : ℂ, z = c • (fun i => (v i : ℂ))) ∧
    (A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 := by
  intro T
  let V := fun i => (v i : ℂ)
  let R := (r : ℂ)
  have nr : R ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have nv (i) : V i ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  -- Step 1. Apply D inverse in coordinates.
  let b := fun i j => A i j * v j / (r * v i)
  have hb (i j) : 0 < b i j := div_pos (mul_pos (ha i j) (hv j)) (mul_pos hr (hv i))
  have hs (i) : ∑ j, b i j = 1 := by
    unfold b
    rw [← sum_div, div_eq_one_iff_eq (mul_pos hr (hv i)).ne']
    exact congrFun he i
  let U := fun (z : ι → ℂ) i => z i / V i
  have row (z : ι → ℂ) (i) : ∑ j, (b i j : ℂ) * U z j = T z i / (R * V i) := by
    change _ = (∑ j, (A i j : ℂ) * z j) / (R * V i)
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    simp only [b, U, R, V, Complex.ofReal_div, Complex.ofReal_mul]
    have h := Complex.ofReal_ne_zero.mpr (hv j).ne'
    field_simp
  -- Step 2. A peripheral eigenvector becomes constant in these units.
  have peripheral (μ : ℂ) (z : ι → ℂ) (hz : z ≠ 0) (e : T z = μ • z)
      (hm : r ≤ ‖μ‖) : μ = R ∧ ∃ c : ℂ, z = c • V := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => ‖U z k‖) univ_nonempty
    have hp : 0 < ‖U z i‖ := (norm_pos_iff.mpr (div_ne_zero hj (nv j))).trans_le
      (hi j (mem_univ _))
    let c := μ / R * U z i
    have avg : ∑ k, (b i k : ℂ) * U z k = c := by
      rw [row,e,Pi.smul_apply,smul_eq_mul]
      exact (div_mul_div_comm μ R (z i) (V i)).symm
    have hle := bound _ (hb i) (hs i) (U z) _ (fun k => hi k (mem_univ _))
    rw [avg] at hle
    have hge : ‖U z i‖ ≤ ‖c‖ := by
      unfold c
      rw [norm_mul,norm_div μ R, show ‖R‖ = r by simp [R, abs_of_pos hr]]
      exact le_mul_of_one_le_left hp.le ((one_le_div hr).mpr hm)
    have hc := norm_pos_iff.mp (hp.trans_le hge)
    have eq := rigid _ (hb i) (hs i) (U z) c hc avg
      (fun k => (hi k (mem_univ _)).trans (le_antisymm hge hle).le)
    have one : μ / R = 1 := mul_right_cancel₀ (norm_pos_iff.mp hp)
      (show μ / R * U z i = 1 * U z i by rw [one_mul]; exact (eq i).symm)
    exact ⟨(div_eq_one_iff_eq nr).mp one, c, funext fun k => (div_eq_iff (nv k)).mp (eq k)⟩
  have eig (z : ι → ℂ) (e : T z = R • z) : ∃ c : ℂ, z = c • V := by
    by_cases h : z = 0
    · exact ⟨0, by simp [h]⟩
    exact (peripheral R z h e (by simp [R, abs_of_pos hr])).2
  refine ⟨?_,eig,?_⟩
  · intro μ h ne
    obtain ⟨z,hz⟩ := h.exists_hasEigenvector
    exact lt_of_not_ge fun ge => ne (peripheral μ z hz.2 hz.apply_eq_smul ge).1
  -- Step 3. Bounded averages exclude a chain of length two.
  let F := T - R • (1 : End ℂ (ι → ℂ))
  have ker (z) : F z = 0 ↔ T z = R • z := sub_eq_zero
  have stable (z) (h : F (F z) = 0) : F z = 0 := by
    obtain ⟨c,hc⟩ := eig _ ((ker _).mp h)
    have tz : T z = c • V + R • z := sub_eq_iff_eq_add.mp hc
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => ‖U z k‖) univ_nonempty
    let d := c / R
    have power (n : ℕ) (j) : ‖U z j + n * d‖ ≤ ‖U z i‖ := by
      induction n generalizing j with
      | zero => simpa using hi j (mem_univ _)
      | succ n ih =>
        have a := bound _ (hb j) (hs j) (fun k => U z k + n * d) _ ih
        simp only [mul_add, sum_add_distrib, row, ← sum_mul, ← Complex.ofReal_sum,
          hs, Complex.ofReal_one, one_mul, tz, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a
        convert a using 2
        simp only [U,d,Nat.cast_succ]
        have hj := nv j
        field_simp
        ring
    have zero : d = 0 := by
      by_contra hd
      obtain ⟨n,hn⟩ := exists_nat_gt ((‖U z i‖ + ‖U z i‖) / ‖d‖)
      have q := norm_sub_le (U z i + n * d) (U z i)
      rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at q
      exact ((div_lt_iff₀ (norm_pos_iff.mpr hd)).mp hn).not_ge
        (q.trans (add_le_add_left (power n i) _))
    rw [hc, (div_eq_zero_iff.mp zero).resolve_right nr, zero_smul]
  have down (n : ℕ) (z) (h : (F ^ n) z = 0) : F z = 0 := by
    induction n generalizing z with
    | zero => simp at h; simp [h]
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp] at h
      exact stable z (ih _ h)
  have ev : T V = R • V := by
    ext1 i
    have q : ∑ j, A i j * v j = r * v i := congrFun he i
    change ∑ j, (A i j : ℂ) * (v j : ℂ) = (r : ℂ) * (v i : ℂ)
    exact_mod_cast q
  have space : T.maxGenEigenspace R = ℂ ∙ V := by
    ext z
    rw [Module.End.mem_maxGenEigenspace, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨c,hc⟩ := eig z ((ker z).mp (down n z hn))
      exact ⟨c,hc.symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨1, by rw [pow_one, map_smul, show F V = 0 from (ker V).mpr ev, smul_zero]⟩
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq]
  change finrank ℂ (T.maxGenEigenspace R) = 1
  rw [space]
  exact finrank_span_singleton (fun h => nv (Classical.arbitrary ι) (congrFun h _))

end Arche.Lessons.Positive.Dominant
