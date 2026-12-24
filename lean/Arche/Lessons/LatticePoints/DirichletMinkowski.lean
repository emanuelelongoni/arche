import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.DirichletMinkowski

/-- geo.lattice.linear-forms.proof. Apply compact Minkowski to the image lattice. -/
theorem forms {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.det ≠ 0) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hp : |A.det| ≤ ∏ i, c i) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∀ i, |(A *ᵥ fun j => (x j : ℝ)) i| ≤ c i := by
  let e := A.toLinearEquiv' (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr ha))
  let b := (Pi.basisFun ℝ (Fin n)).map e
  have col (i j) : b j i = A i j := by
    rw [Basis.map_apply, Pi.basisFun_apply]
    change (A *ᵥ Pi.single j (1 : ℝ)) i = _
    rw [mulVec_single_one]; rfl
  have mat : of ⇑b = Aᵀ := by ext i j; exact col j i
  let L := Submodule.span ℤ (range b)
  have : Countable L.toAddSubgroup := by
    change Countable (Submodule.span ℤ (range b))
    infer_instance
  have : DiscreteTopology L.toAddSubgroup := by
    change DiscreteTopology (Submodule.span ℤ (range b))
    infer_instance
  have vol := ZSpan.volume_fundamentalDomain b
  rw [mat, det_transpose] at vol
  let C := Icc (-c) c
  have sym : ∀ y ∈ C, -y ∈ C := by
    intro y hy
    exact ⟨neg_le_neg hy.2, neg_le.mp hy.1⟩
  have big : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin n → ℝ) ≤
      volume C := by
    rw [vol, Real.volume_Icc_pi, show finrank ℝ (Fin n → ℝ) = n by simp]
    simp_rw [Pi.neg_apply, sub_neg_eq_add, ← two_mul,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hc i).le), mul_comm]
    norm_num
    gcongr
  obtain ⟨y, hn, hy⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) sym (convex_Icc _ _) isCompact_Icc big
  have mem : y.val ∈ L := y.property
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
  have eq : (A *ᵥ fun j => (x j : ℝ)) = y.val := by
    rw [← hx]
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  refine ⟨x, ?_, fun i => ?_⟩
  · intro h
    apply hn
    apply Subtype.ext
    rw [← eq, h]
    simp
    exact mulVec_zero _
  · rw [eq, abs_le]
    exact ⟨hy.1 i, hy.2 i⟩

variable (α : ℝ) (N : ℤ)

private lemma weak (hn : 1 ≤ N) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ q p : ℤ, 1 ≤ q ∧ q ≤ N ∧ |q * α - p| ≤ 1 / (N + s) := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have ht : 1 < N + s := by linarith [hs.1]
  have pos : 0 < N + s := by linarith
  have small : 1 / (N + s) < 1 := (div_lt_one pos).2 ht
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; α, -1]
  have hd : A.det = -1 := by simp [A, det_fin_two]
  obtain ⟨x, hx, bound⟩ := forms A (by rw [hd]; norm_num) ![N+s, 1/(N+s)]
    (by intro i; fin_cases i <;> simp <;> positivity)
    (by rw [hd]; simp [Fin.prod_univ_two, pos.ne'])
  have hq : |(x 0 : ℝ)| ≤ N + s := by
    simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using bound 0
  have he : |(x 0 : ℝ) * α - x 1| ≤ 1 / (N+s) := by
    simpa [A, mulVec, dotProduct, Fin.sum_univ_two, mul_comm, sub_eq_add_neg] using bound 1
  have hq' : |x 0| < N + 1 := by
    exact_mod_cast (show |(x 0 : ℝ)| < N + 1 by linarith [hs.2])
  have nz : x 0 ≠ 0 := by
    intro hz
    have hl := he.trans_lt small
    simp [hz] at hl
    have : |x 1| < 1 := by exact_mod_cast hl
    have := abs_lt.mp this
    apply hx
    ext i
    fin_cases i <;> simp <;> omega
  have := abs_lt.mp hq'
  rcases lt_or_gt_of_ne nz with h | h
  · exact ⟨-x 0, -x 1, by omega, by omega, by
      push_cast
      rw [show -(x 0 : ℝ) * α - -x 1 = -(x 0 * α - x 1) by ring, abs_neg]
      exact he⟩
  exact ⟨x 0, x 1, by omega, by omega, he⟩

/-- nt.approx.dirichlet.proof-by-minkowski, including the fractional error. -/
theorem cert (hn : 1 ≤ N) :
    ∃ q p : ℤ, 1 ≤ q ∧ q ≤ N ∧ |q * α - p| ≤ 1 / ((N : ℝ)+1) ∧
      |α - p / (q : ℝ)| ≤ 1 / (q * ((N : ℝ)+1)) ∧
      1 / (q * ((N : ℝ)+1)) < 1 / (q : ℝ)^2 := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  let B := ⌊N * |α| + 1⌋
  let T := Icc (1 : ℤ) N ×ˢ Icc (-B) B
  let := ((finite_Icc (1 : ℤ) N).prod (finite_Icc (-B) B)).fintype
  have ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), ∃ z : T,
      |z.val.1 * α - z.val.2| ≤ 1 / (N + s) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    obtain ⟨q,p,hq,hu,he⟩ := weak α N hn s hs
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hu' : (q : ℝ) ≤ N := by exact_mod_cast hu
    have hh : |p| ≤ B := by
      apply Int.le_floor.mpr
      rw [Int.cast_abs]
      have ht : 1 < N + s := by linarith [hs.1]
      have sm := he.trans_lt ((div_lt_one (by linarith : 0 < N + s)).2 ht)
      have := abs_sub_abs_le_abs_sub (p : ℝ) (q * α)
      rw [abs_sub_comm, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q)] at this
      nlinarith [abs_nonneg α]
    exact ⟨⟨(q,p), ⟨hq,hu⟩, abs_le.mp hh⟩, he⟩
  obtain ⟨⟨⟨q,p⟩,⟨hq,hu⟩,_⟩,hf⟩ := frequently_exists.mp ev.frequently
  have he : |q * α - p| ≤ 1 / ((N : ℝ)+1) :=
    isClosed_Ici.mem_of_frequently_of_tendsto hf
      (tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
        (by linarith : (N : ℝ)+1 ≠ 0))
  have qp : (0 : ℝ) < q := by exact_mod_cast (show (0 : ℤ) < q by change 1 ≤ q at hq; omega)
  refine ⟨q,p,hq,hu,he,?_,?_⟩
  · rw [show α - p / (q : ℝ) = (q * α - p) / q by field_simp, abs_div, abs_of_pos qp,
      mul_comm (q : ℝ) ((N : ℝ)+1), ← div_div]
    exact div_le_div_of_nonneg_right he qp.le
  · have qu : (q : ℝ) ≤ N := by exact_mod_cast (show q ≤ N from hu)
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
end Arche.Lessons.LatticePoints.DirichletMinkowski
