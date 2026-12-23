import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.MinkowskiCompact

variable {n : ℕ} [NeZero n]
abbrev E (d : ℕ) := Fin d → ℝ

/-- geo.lattice.minkowski-compact.proof. Enlarge and pass to a recurring point. -/
theorem cert (b : Basis (Fin n) ℝ (E n)) {C : Set (E n)}
    (hc : IsCompact C) (hv : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C)
    (h : volume (ZSpan.fundamentalDomain b) * 2 ^ n ≤ volume C) :
    ∃ x ∈ Submodule.span ℤ (range b), x ≠ 0 ∧ x ∈ C := by
  classical
  let L := Submodule.span ℤ (range b)
  have : Countable L.toAddSubgroup := by
    change Countable L
    unfold L
    infer_instance
  have fund := ZSpan.isAddFundamentalDomain' b volume
  have hp : volume C ≠ 0 := by
    intro he
    have := fund.measure_ne_zero (NeZero.ne volume)
    rw [he, nonpos_iff_eq_zero, mul_eq_zero] at h
    exact h.elim this (pow_ne_zero _ (by norm_num))
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hp
  have hz : (0 : E n) ∈ C := by
    simpa using hv.midpoint_mem hy (hs y hy)
  let a (k : ℕ) : ℝ := 1 + 1 / (k + 1 : ℝ)
  have ha (k) : 1 < a k := by unfold a; simp; positivity
  have step1 (k : ℕ) : ∃ x ∈ L, x ≠ 0 ∧ x ∈ a k • C := by
    have sym : ∀ x ∈ a k • C, -x ∈ a k • C := by
      rintro _ ⟨z, hz', rfl⟩
      exact ⟨-z, hs z hz', by simp⟩
    have big : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (E n) <
        volume (a k • C) := by
      rw [addHaar_smul_of_nonneg _ (zero_le_one.trans (ha k).le),
        show finrank ℝ (E n) = n by simp [E]]
      refine h.trans_lt ?_
      conv_lhs => rw [← one_mul (volume C)]
      gcongr
      · exact hc.measure_ne_top
      · rw [ENNReal.ofReal_pow (zero_le_one.trans (ha k).le)]
        exact one_lt_pow₀ (by simpa using ha k) (NeZero.ne n)
    obtain ⟨x, hx, hm⟩ :=
      exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund sym (hv.smul _) big
    exact ⟨x, x.property, fun e => hx (Subtype.ext e), hm⟩
  let T := ((2 : ℝ) • C) ∩ (L : Set (E n))
  have ft : T.Finite := ZSpan.setFinite_inter b (hc.smul (2 : ℝ)).isBounded
  let := ft.fintype
  have allK (k : ℕ) : ∃ x : T, x.val ≠ 0 ∧ (a k)⁻¹ • x.val ∈ C := by
    obtain ⟨x, hx, hn, z, hz', rfl⟩ := step1 k
    have ap := zero_lt_one.trans (ha k)
    have au : a k ≤ 2 := by
      have : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      unfold a; linarith
    have small : (a k / 2) • z ∈ C := by
      simpa using hv hz' hz (show 0 ≤ a k / 2 by positivity)
        (show 0 ≤ 1 - a k / 2 by linarith) (by ring)
    exact ⟨⟨_, ⟨⟨_, small, by dsimp; rw [smul_smul]; field_simp⟩, hx⟩⟩, hn,
      by simpa [inv_smul_smul₀ ap.ne'] using hz'⟩
  obtain ⟨x, hx⟩ := frequently_exists.mp (Eventually.of_forall (f := atTop) allK).frequently
  refine ⟨x.val, x.property.2, hx.exists.choose_spec.1, ?_⟩
  have lim : Tendsto a atTop (𝓝 1) := by
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply hc.isClosed.mem_of_frequently_of_tendsto (hx.mono fun _ h' => h'.2)
  simpa using (lim.inv₀ one_ne_zero).smul (tendsto_const_nhds (x := x.val))
end Arche.Lessons.LatticePoints.MinkowskiCompact
