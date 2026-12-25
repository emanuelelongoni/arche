import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the problem "Perpendicular twice". The scalars are the real or the complex numbers.
-/

/-- The space of the lists `x_0, x_1, ...` for which the sum of the `|x_i| ^ 2` is finite. -/
abbrev L2 (K : Type*) [RCLike K] := lp (fun _ : ℕ => K) 2

/-- The square of the length is the sum of the squares of the entries. -/
theorem norm_sq {K : Type*} [RCLike K] (x : L2 K) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

/-- The lists with only finitely many entries other than 0 whose entries have the sum 0. For such a
list the infinite sum `∑'` is the ordinary sum of the entries other than 0. -/
def sumZero (K : Type*) [RCLike K] : Submodule K (L2 K) where
  carrier := {x | (Function.support fun i => x i).Finite ∧ ∑' i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    refine ⟨(hx.union hy).subset (Function.support_add _ _), ?_⟩
    have hsx : Summable fun i => x i := summable_of_hasFiniteSupport hx
    have hsy : Summable fun i => y i := summable_of_hasFiniteSupport hy
    have h := hsx.tsum_add hsy
    rw [hx0, hy0, add_zero] at h
    exact h
  smul_mem' := by
    rintro c x ⟨hx, hx0⟩
    refine ⟨hx.subset fun i hi h => hi ?_, ?_⟩
    · simp only at h
      simp [h]
    · have h : ∑' i, c * x i = c * ∑' i, x i := tsum_mul_left
      rw [hx0, mul_zero] at h
      exact h

/-- The entries of the list with first entry 1 and then `n` entries `-1/n`. -/
noncomputable def entries (K : Type*) [RCLike K] (n i : ℕ) : K :=
  if i = 0 then 1 else if i ≤ n then -(1 / (n : K)) else 0

theorem entries_support (K : Type*) [RCLike K] (n : ℕ) :
    Function.support (entries K n) ⊆ Finset.range (n + 1) := by
  intro i hi
  by_contra h
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
  exact hi (by rw [entries, ite_eq_right (by omega), ite_eq_right (by omega)])

/-- The list with first entry 1 and then `n` entries `-1/n`, as a member of the space. -/
noncomputable def near (K : Type*) [RCLike K] (n : ℕ) : L2 K :=
  ⟨entries K n, (memℓp_zero ((Finset.finite_toSet _).subset (entries_support K n))).of_exponent_ge
    zero_le⟩

/-- The claim `m7`. -/
theorem certificate {K : Type*} [RCLike K] :
    -- in every Hilbert space, for every subspace `U`
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace K H] [CompleteSpace H]
      (U : Submodule K H),
      -- perpendicular twice is the closure
      ((Uᗮᗮ : Submodule K H) : Set H) = closure (U : Set H) ∧
      -- a vector is perpendicular to `U` exactly if it is perpendicular to the closure
      (∀ x : H, (∀ u ∈ U, inner K u x = 0) ↔ ∀ u ∈ closure (U : Set H), inner K u x = 0)) ∧
    -- only 0 is perpendicular to all finite lists with the sum 0
    (∀ x : L2 K, (∀ u ∈ sumZero K, inner K u x = 0) ↔ x = 0) ∧
    -- for `n ≥ 1` the list with first entry 1 and then `n` entries `-1/n`
    (∀ n : ℕ, 1 ≤ n → ∀ v : L2 K, v 0 = 1 → (∀ i, 1 ≤ i → i ≤ n → v i = -(1 / (n : K))) →
      (∀ i, n < i → v i = 0) →
      -- is one of these lists and has the distance `1/√n` from `(1, 0, 0, ...)`
      v ∈ sumZero K ∧ dist v (lp.single 2 0 (1 : K)) = 1 / √(n : ℝ)) ∧
    -- and there is such a list in the space
    (∀ n : ℕ, ∃ v : L2 K, v 0 = 1 ∧ (∀ i, 1 ≤ i → i ≤ n → v i = -(1 / (n : K))) ∧
      ∀ i, n < i → v i = 0) := by
  refine ⟨fun H _ _ _ U => ⟨?_, fun x => ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩,
    fun n hn v h0 h1 h2 => ?_, fun n => ⟨near K n, ?_, fun i hi hin => ?_, fun i hi => ?_⟩⟩
  · rw [U.orthogonal_orthogonal_eq_closure, Submodule.topologicalClosure_coe]
  · exact (congrArg (fun V : Submodule K H => x ∈ V) U.orthogonal_closure).to_iff.symm
  · -- all entries are equal to the first
    have hc : ∀ i, x i = x 0 := by
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · rfl
      have hs : ∀ j : ℕ, HasSum (fun k => (lp.single 2 j (1 : K) : L2 K) k) 1 := fun j => by
        have := hasSum_ite_eq j (1 : K)
        refine this.congr_fun fun k => ?_
        simp [lp.single_apply, Pi.single_apply]
      have hm : lp.single 2 i (1 : K) - lp.single 2 0 (1 : K) ∈ sumZero K := by
        refine ⟨(Set.toFinite {i, 0}).subset fun k hk => ?_, ?_⟩
        · by_contra hne
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
          exact hk (by simp [lp.single_apply, hne.1, hne.2])
        · have := ((hs i).sub (hs 0)).tsum_eq
          rw [sub_self] at this
          exact this
      have h := hx _ hm
      rw [inner_sub_left, lp.inner_single_left, lp.inner_single_left] at h
      simpa [sub_eq_zero] using h
    have hsum : Summable fun i => ‖x i‖ ^ 2 := by
      simpa using (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp x)
    simp only [hc] at hsum
    have h00 : ‖x 0‖ ^ 2 = 0 := (summable_const_iff _).1 hsum
    ext i
    change x i = 0
    rw [hc i]
    simpa using h00
  · rintro rfl u _
    exact inner_zero_right u
  · have hn0 : (n : K) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hz : ∀ i ∉ Finset.range (n + 1), v i = 0 := fun i hi =>
      h2 i (by rw [Finset.mem_range] at hi; omega)
    refine ⟨⟨(Finset.finite_toSet (Finset.range (n + 1))).subset fun i hi => ?_, ?_⟩, ?_⟩
    · by_contra h
      exact hi (hz i h)
    · rw [tsum_eq_sum hz, Finset.sum_range_succ', h0,
        Finset.sum_congr rfl fun i hi => h1 (i + 1) (by omega) (Finset.mem_range.1 hi)]
      simp [hn0]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hw : ∀ i, (v - lp.single 2 0 (1 : K) : L2 K) (i + 1) = v (i + 1) := fun i => by
        simp [lp.single_apply]
      have hw0 : (v - lp.single 2 0 (1 : K) : L2 K) 0 = 0 := by simp [h0]
      have hsq : ‖v - lp.single 2 0 (1 : K)‖ ^ 2 = 1 / n := by
        rw [norm_sq, tsum_eq_sum (s := Finset.range (n + 1)), Finset.sum_range_succ', hw0,
          Finset.sum_congr rfl fun i hi => by
            rw [hw, h1 (i + 1) (by omega) (Finset.mem_range.1 hi)]]
        · simp
          field_simp
        · intro i hi
          cases i with
          | zero => simp at hi
          | succ i => rw [hw, hz _ hi]; simp
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div zero_le_one,
        Real.sqrt_one]
  · rfl
  · change entries K n i = _
    rw [entries, ite_eq_right (by omega), ite_eq_left hin]
  · change entries K n i = _
    rw [entries, ite_eq_right (by omega), ite_eq_right (by omega)]

end Arche.Developments.OneEntryForEach.Claim7
