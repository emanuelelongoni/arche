import Arche.Lessons.FredholmOperators.Perturbation

noncomputable section
open Filter Topology Submodule Module
open scoped InnerProductSpace InnerProduct
namespace Arche.Lessons.FredholmOperators.FalseStrong

/-- The space `ℓ²`. The coordinates are numbered from zero. -/
abbrev E := lp (fun _ : ℕ => ℂ) 2

theorem hasSum_sq (a : E) : HasSum (fun k => ‖a k‖ ^ 2) (‖a‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) a

theorem memlp {f : ℕ → ℂ} (h : Summable fun k => ‖f k‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa using h)

/-- The new place of the basis vector `k`: it stays for `k < n` and moves by one otherwise. -/
def move (n k : ℕ) : ℕ := if k < n then k else k + 1

theorem move_injective (n : ℕ) : Function.Injective (move n) := by
  intro i j h
  unfold move at h
  split_ifs at h <;> omega

/-- The components of `T_n a`: the first `n` ones stay, a zero follows, the others are shifted. -/
def comps (n : ℕ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k < n then a k else if k = n then 0 else a (k - 1)

theorem comps_move (n : ℕ) (a : ℕ → ℂ) (k : ℕ) : comps n a (move n k) = a k := by
  unfold comps move
  split_ifs <;> first | rfl | omega

theorem comps_self (n : ℕ) (a : ℕ → ℂ) : comps n a n = 0 := by simp [comps]

theorem off_range {n k : ℕ} (h : k ∉ Set.range (move n)) : k = n := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with l | l
  · exact h ⟨k, by simp [move, l]⟩
  · exact h ⟨k - 1, by unfold move; split_ifs <;> omega⟩

theorem comps_hasSum (n : ℕ) (a : E) :
    HasSum (fun k => ‖comps n a k‖ ^ 2) (‖a‖ ^ 2) := by
  refine ((move_injective n).hasSum_iff fun k hk => ?_).mp ?_
  · rw [off_range hk, comps_self, norm_zero, zero_pow two_ne_zero]
  · simpa only [Function.comp_def, comps_move] using hasSum_sq a

/-- `T_n` as a linear map that preserves the norm. -/
def isometry (n : ℕ) : E →ₗᵢ[ℂ] E where
  toFun a := ⟨comps n a, memlp (comps_hasSum n a).summable⟩
  map_add' a b := by
    ext k
    change comps n (⇑(a + b)) k = comps n a k + comps n b k
    unfold comps
    split_ifs <;> simp
  map_smul' c a := by
    ext k
    change comps n (⇑(c • a)) k = c • comps n a k
    unfold comps
    split_ifs <;> simp
  norm_map' a := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    exact (hasSum_sq _).unique (comps_hasSum n a)

/-- The operator `T_n` of the text. -/
def T (n : ℕ) : E →L[ℂ] E := (isometry n).toContinuousLinearMap

theorem T_apply (n : ℕ) (a : E) (k : ℕ) :
    T n a k = if k < n then a k else if k = n then 0 else a (k - 1) := rfl

theorem T_norm (n : ℕ) (a : E) : ‖T n a‖ = ‖a‖ := (isometry n).norm_map a

theorem T_injective (n : ℕ) : Function.Injective (T n) := (isometry n).injective

/-- The component with the number `n`. -/
def coord (n : ℕ) : E →ₗ[ℂ] ℂ where
  toFun a := a n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The image of `T_n` consists of the sequences whose component with the number `n` is zero. -/
theorem range_eq (n : ℕ) : (T n).range = LinearMap.ker (coord n) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact comps_self n a
  · intro hb
    refine ⟨⟨fun k => b (move n k),
      memlp ((hasSum_sq b).summable.comp_injective (move_injective n))⟩, ?_⟩
    ext k
    by_cases h : k ∈ Set.range (move n)
    · obtain ⟨j, rfl⟩ := h
      exact comps_move n _ j
    · rw [off_range h]
      exact (comps_self n _).trans (show b n = 0 from hb).symm

/-- `T_n` is a Fredholm operator: the kernel is zero and the codimension of the image is one. -/
theorem T_index (n : ℕ) : Fredholm (T n) ∧ finrank ℂ (E ⧸ (T n).range) = 1 ∧
    index (T n) = -1 := by
  have k : (T n).ker = ⊥ := LinearMap.ker_eq_bot.mpr (T_injective n)
  have : Subsingleton (T n).ker := by rw [k]; infer_instance
  have sur : Function.Surjective (coord n) := fun c => ⟨(lp.single 2 n c : E), by
    change (lp.single 2 n c : E) n = c
    simp⟩
  let e : (E ⧸ (T n).range) ≃ₗ[ℂ] ℂ :=
    (quotEquivOfEq _ _ (range_eq n)).trans ((coord n).quotKerEquivOfSurjective sur)
  have c : finrank ℂ (E ⧸ (T n).range) = 1 := by rw [e.finrank_eq, finrank_self]
  refine ⟨⟨inferInstance, e.symm.finiteDimensional⟩, c, ?_⟩
  unfold index
  rw [c, finrank_zero_of_subsingleton]
  norm_num

/-- The rest of a sequence from the number `n` on. -/
def tail (n : ℕ) (x : E) : E := ⟨fun k => if k < n then 0 else x k, memlp (by
  refine (hasSum_sq x).summable.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  split_ifs
  · simp
  · exact le_rfl)⟩

/-- The number `r_n` of the text is the norm of the rest. -/
theorem tail_norm (n : ℕ) (x : E) : ‖tail n x‖ ^ 2 = ∑' k, ‖x (k + n)‖ ^ 2 := by
  have h := hasSum_sq (tail n x)
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add n, Finset.sum_eq_zero, zero_add]
  · refine tsum_congr fun k => ?_
    change ‖if k + n < n then (0 : ℂ) else x (k + n)‖ ^ 2 = _
    rw [ite_eq_right (by omega)]
  · intro k hk
    change ‖if k < n then (0 : ℂ) else x k‖ ^ 2 = 0
    simp [Finset.mem_range.mp hk]

/-- `T_n x` and `x` have the same first `n` components, and their rests have the norm `r_n`. -/
theorem T_sub_le (n : ℕ) (x : E) : ‖T n x - x‖ ≤ 2 * ‖tail n x‖ := by
  have fix : T n (x - tail n x) = x - tail n x := by
    ext k
    have v (j : ℕ) : (x - tail n x) j = if j < n then x j else 0 := by
      change x j - (if j < n then 0 else x j) = _
      split_ifs <;> simp
    rw [T_apply, v, v]
    split_ifs <;> first | rfl | omega
  have e : T n x - x = T n (tail n x) - tail n x := by
    rw [map_sub] at fix
    rw [sub_eq_sub_iff_sub_eq_sub, fix]
  calc ‖T n x - x‖ = ‖T n (tail n x) - tail n x‖ := by rw [e]
    _ ≤ ‖T n (tail n x)‖ + ‖tail n x‖ := norm_sub_le _ _
    _ = 2 * ‖tail n x‖ := by rw [T_norm]; ring

theorem T_tendsto (x : E) : Tendsto (fun n => T n x) atTop (𝓝 x) := by
  have r : Tendsto (fun n => ‖tail n x‖) atTop (𝓝 0) := by
    have h := (tendsto_sum_nat_add fun k => ‖x k‖ ^ 2).sqrt
    simpa only [← tail_norm, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => T_sub_le n x) (by simpa using r.const_mul 2)

/-- The basis vector with the number `k`. -/
def e (k : ℕ) : E := lp.single 2 k 1

theorem e_apply (k j : ℕ) : e k j = if j = k then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

theorem T_e (n k : ℕ) : T n (e k) = e (if k < n then k else k + 1) := by
  ext j
  rw [T_apply]
  simp only [e_apply]
  split_ifs <;> first | rfl | omega

/-- The sequence does not converge for the norm. -/
theorem far (n : ℕ) : ‖e (n + 1) - e n‖ = √2 ∧ √2 ≤ ‖T n - 1‖ := by
  have one (k : ℕ) : ‖e k‖ = 1 := by simp [e, lp.norm_single]
  have h : ‖e (n + 1) - e n‖ = √2 := by
    have o : ⟪e (n + 1), e n⟫_ℂ = 0 := by
      rw [e, lp.inner_single_left, e_apply]
      simp
    have s := norm_sub_sq (𝕜 := ℂ) (e (n + 1)) (e n)
    rw [o, one, one] at s
    rw [← Real.sqrt_sq (norm_nonneg (e (n + 1) - e n)), s]
    norm_num
  refine ⟨h, ?_⟩
  have b := (T n - 1).le_opNorm (e n)
  rw [one, mul_one] at b
  change ‖T n (e n) - e n‖ ≤ _ at b
  rwa [T_e, ite_eq_right (lt_irrefl n), h] at b

/-- The claim ana.fredholm.false-strong. -/
def Claim : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : H →L[ℂ] H) (S : ℕ → H →L[ℂ] H), Fredholm T → (∀ n, Fredholm (S n)) →
  (∀ x, Tendsto (fun n => S n x) atTop (𝓝 (T x))) → ∀ᶠ n in atTop, index (S n) = index T

/-- What is true: the claim holds if the operators converge for the norm. -/
theorem norm_version {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {S : ℕ → H →L[ℂ] H} (hT : Fredholm T)
    (h : Tendsto (fun n => ‖S n - T‖) atTop (𝓝 0)) : ∀ᶠ n in atTop, index (S n) = index T := by
  obtain ⟨ε, hε, r⟩ := (Perturbation.perturbation.1 T hT).2
  filter_upwards [h.eventually_lt_const hε] with n hn
  simpa using (r _ hn).2

/-- ana.fredholm.false-strong.witness. The operators `T_n` have the index `-1` and converge at each
vector to the identity, which has the index 0. So the claim is false. -/
theorem witness :
    (∀ n (a : E) k, T n a k = if k < n then a k else if k = n then 0 else a (k - 1)) ∧
    (∀ n k, T n (e k) = e (if k < n then k else k + 1)) ∧
    (∀ n a, ‖T n a‖ = ‖a‖) ∧
    (∀ n, Fredholm (T n) ∧ finrank ℂ (E ⧸ (T n).range) = 1 ∧ index (T n) = -1) ∧
    (∀ n x, ‖T n x - x‖ ≤ 2 * √(∑' k, ‖x (k + n)‖ ^ 2)) ∧
    (∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) ∧
    Fredholm (1 : E →L[ℂ] E) ∧ index (1 : E →L[ℂ] E) = 0 ∧
    (∀ n, √2 ≤ ‖T n - 1‖) ∧ ¬ Claim := by
  have o := fredholm_of_isUnit (isUnit_one (M := E →L[ℂ] E))
  refine ⟨T_apply, T_e, T_norm, T_index, fun n x => ?_, T_tendsto, o.1, o.2,
    fun n => (far n).2, fun h => ?_⟩
  · rw [← tail_norm, Real.sqrt_sq (norm_nonneg _)]
    exact T_sub_le n x
  · obtain ⟨n, hn⟩ := (h E 1 T o.1 (fun n => (T_index n).1) T_tendsto).exists
    rw [(T_index n).2.2, o.2] at hn
    norm_num at hn

end Arche.Lessons.FredholmOperators.FalseStrong
