import Arche.Lessons.MeasureTheory.MeanErgodic
import Arche.Lessons.Next.N14Ergodic.BoundedSums

/-!
The averages `(x + Ux + ⋯ + U^{n-1}x)/n` for a permutation of finitely many unit vectors and for the
shift of the space `ℓ²(ℤ)`, and the equation `x = y - Uy` in both cases.
-/

open Filter Topology Finset
open scoped ENNReal InnerProductSpace

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.TwoShifts

open Arche.Lessons.MeasureTheory

/-- Von Neumann's theorem with the powers of a linear map in place of the iterates. -/
lemma mean_ergodic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℝ] H) {U : H →ₗ[ℝ] H} (hV : ∀ x, V x = U x) (x p : H) (hp : U p = p)
    (ho : ∀ v, U v = v → ⟪x - p, v⟫_ℝ = 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, (U ^ i) x) atTop (𝓝 p) := by
  have mem (v : H) : v ∈ MeanErgodic.fixed V ↔ U v = v := by
    rw [← hV]; exact sub_eq_zero
  have h := MeanErgodic.convergence V x
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((mem p).2 hp)
    fun w hw => ho w ((mem w).1 hw)] at h
  refine h.congr fun n => ?_
  have e : (V : H → H) = U := funext hV
  simp [MeanErgodic.avg, e, pow_apply_eq_iterate]

/-! ### Part (a) -/

section permutation

variable {m : ℕ} (π : Equiv.Perm (Fin m))

/-- The cycle of `π` through `k`. -/
def cyc (k : Fin m) : Finset (Fin m) := univ.filter (π.SameCycle k)

variable {π}

lemma mem_cyc {k j : Fin m} : j ∈ cyc π k ↔ π.SameCycle k j := by simp [cyc]

lemma cyc_eq {k j : Fin m} (h : π.SameCycle k j) : cyc π j = cyc π k := by
  ext i; rw [mem_cyc, mem_cyc]; exact ⟨h.trans, h.symm.trans⟩

lemma card_pos' (k : Fin m) : (0 : ℝ) < #(cyc π k) := by
  exact_mod_cast card_pos.2 ⟨k, mem_cyc.2 (Equiv.Perm.SameCycle.refl _ _)⟩

/-- The vector whose entry at `k` is the mean of the entries of `x` on the cycle of `k`. -/
def cycleMean (π : Equiv.Perm (Fin m)) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k => (∑ j ∈ cyc π k, x j) / #(cyc π k)

lemma cycleMean_apply (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    cycleMean π x k = (∑ j ∈ cyc π k, x j) / #(cyc π k) := rfl

variable {U : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)}

/-- The isometry behind `U`. -/
lemma isom (hU : ∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1)
    (x : EuclideanSpace ℝ (Fin m)) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toLinearIsometry x = U x := by
  have : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toLinearEquiv.toLinearMap = U := by
    refine (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun k => ?_
    simpa using (EuclideanSpace.piLpCongrLeft_single π k (1 : ℝ)).trans (hU k).symm
  exact congrArg (fun f : _ →ₗ[ℝ] _ => f x) this

/-- `(Ux)_{π(k)} = x_k`. -/
lemma U_apply (hU : ∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) : U x (π k) = x k := by
  rw [← isom hU]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- A vector is fixed exactly if its entries are constant on each cycle. -/
lemma fixed_iff (hU : ∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1)
    (v : EuclideanSpace ℝ (Fin m)) : U v = v ↔ ∀ k j, π.SameCycle k j → v j = v k := by
  constructor
  · intro h
    have one (k : Fin m) : v (π k) = v k := by conv_lhs => rw [← h, U_apply hU]
    rintro k j ⟨i, rfl⟩
    induction i with
    | zero => rfl
    | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, one, ih]
    | pred i ih =>
      rw [← ih, sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        ← one (π⁻¹ _)]
      simp
  · intro h
    ext j
    obtain ⟨k, rfl⟩ := π.surjective j
    rw [U_apply hU]
    exact (h k (π k) ⟨1, by simp⟩).symm

/-- `U` only permutes the entries on a cycle, so it keeps their sum. -/
lemma sum_U (hU : ∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) : ∑ j ∈ cyc π k, U x j = ∑ j ∈ cyc π k, x j := by
  refine (sum_equiv π (fun j => ?_) fun j _ => (U_apply hU x j).symm).symm
  rw [mem_cyc, mem_cyc, Equiv.Perm.sameCycle_apply_right]

/-- The means over the cycles form a fixed vector. -/
lemma mean_fixed (hU : ∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1)
    (x : EuclideanSpace ℝ (Fin m)) : U (cycleMean π x) = cycleMean π x :=
  (fixed_iff hU _).2 fun k j h => by rw [cycleMean_apply, cycleMean_apply, cyc_eq h]

/-- The difference of `x` and its means is perpendicular to the vectors that are constant on the
cycles. -/
lemma mean_perp (x v : EuclideanSpace ℝ (Fin m)) (h : ∀ k j, π.SameCycle k j → v j = v k) :
    ⟪x - cycleMean π x, v⟫_ℝ = 0 := by
  have e : ∑ k, cycleMean π x k * v k = ∑ j, x j * v j := by
    calc ∑ k, cycleMean π x k * v k
        = ∑ k, ∑ j ∈ univ.filter (π.SameCycle k), x j * v k / #(cyc π k) := by
          refine sum_congr rfl fun k _ => ?_
          rw [cycleMean_apply, div_mul_eq_mul_div, sum_mul, sum_div]; rfl
      _ = ∑ j, ∑ k ∈ univ.filter (π.SameCycle j), x j * v k / #(cyc π k) := by
          simp only [sum_filter]
          rw [sum_comm]
          simp only [Equiv.Perm.sameCycle_comm]
      _ = ∑ j, x j * v j := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_congr rfl fun k hk => (by
            rw [cyc_eq (mem_filter.1 hk).2, h j k (mem_filter.1 hk).2] :
            x j * v k / #(cyc π k) = x j * v j / #(cyc π j)), sum_const, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (card_pos' j).ne'
  rw [inner_sub_left, sub_eq_zero]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm (v _)]
  exact e.symm

/-- If the entries of `x` on each cycle have the sum `0` and `U^q = 1`, then `s_q = 0`. -/
lemma sum_period (hU : ∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1)
    {q : ℕ} (hq : U ^ q = 1) (x : EuclideanSpace ℝ (Fin m)) (h : ∀ k, ∑ j ∈ cyc π k, x j = 0) :
    BoundedSums.s U x q = 0 := by
  have fix : U (BoundedSums.s U x q) = BoundedSums.s U x q := by
    have a : x + U (BoundedSums.s U x q) = BoundedSums.s U x (q + 1) := BoundedSums.Φ_s q
    have b : BoundedSums.s U x (q + 1) = BoundedSums.s U x q + x := by
      rw [BoundedSums.s, sum_range_succ, ← BoundedSums.s, hq]; rfl
    rw [b, add_comm] at a
    exact add_right_cancel a
  have const := (fixed_iff hU _).1 fix
  have pow (i : ℕ) (k : Fin m) : ∑ j ∈ cyc π k, (U ^ i) x j = ∑ j ∈ cyc π k, x j := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, sum_U hU, ih]
  ext k
  have tot : ∑ j ∈ cyc π k, BoundedSums.s U x q j = q * ∑ j ∈ cyc π k, x j := by
    simp only [BoundedSums.s, WithLp.ofLp_sum, Finset.sum_apply]
    rw [sum_comm, sum_congr rfl fun i _ => pow i k, sum_const, card_range, nsmul_eq_mul]
  rw [h, mul_zero, sum_congr rfl fun j hj => const k j (mem_cyc.1 hj), sum_const,
    nsmul_eq_mul] at tot
  exact (mul_eq_zero.1 tot).resolve_left (card_pos' k).ne'

/-- Step 1: part (a). -/
theorem part_a (hU : ∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, (U ^ i) x) atTop (𝓝 (cycleMean π x)) ∧
    ((∃ y, x = y - U y) ↔ ∀ k, ∑ j ∈ cyc π k, x j = 0) := by
  have norm (z) : ‖U z‖ = ‖z‖ := by rw [← isom hU, LinearIsometry.norm_map]
  refine ⟨mean_ergodic _ (isom hU) _ _ (mean_fixed hU x)
    fun v hv => mean_perp x v ((fixed_iff hU v).1 hv), ?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩ k
    simp only [PiLp.sub_apply, sum_sub_distrib, sum_U hU, sub_self]
  · -- `q` is a common multiple of the lengths of the cycles
    let q := orderOf π
    have q0 : 0 < q := orderOf_pos π
    have pw (i : ℕ) (z : EuclideanSpace ℝ (Fin m)) (k : Fin m) : (U ^ i) z ((π ^ i) k) = z k := by
      induction i with
      | zero => rfl
      | succ i ih => 
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, mul_apply_eq_comp U, U_apply hU, ih]
    have hq : U ^ q = 1 := by
      ext z k
      simpa [q, pow_orderOf_eq_one] using pw q z k
    have per (n : ℕ) : BoundedSums.s U x (n + q) = BoundedSums.s U x n := by
      have a := sum_period hU hq x h
      rw [BoundedSums.s, add_comm n q, sum_range_add, ← BoundedSums.s, a, zero_add]
      simp [BoundedSums.s, pow_add, hq]
    refine (BoundedSums.bounded_sums U norm x).1 ⟨∑ i ∈ range q, ‖BoundedSums.s U x i‖, fun n _ => ?_⟩
    have red : BoundedSums.s U x n = BoundedSums.s U x (n % q) :=
      (Function.Periodic.map_mod_nat per n).symm
    change ‖BoundedSums.s U x n‖ ≤ _
    rw [red]
    exact single_le_sum (f := fun i => ‖BoundedSums.s U x i‖) (fun _ _ => norm_nonneg _)
      (mem_range.2 (n.mod_lt q0))

end permutation

/-! ### Parts (b) and (c) -/

/-- The space `ℓ²(ℤ)`. -/
abbrev L := lp (fun _ : ℤ => ℝ) 2

/-- The unit vector `e_k`. -/
def e (k : ℤ) : L := lp.single 2 k 1

lemma two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- The shift `(Ux)_k = x_{k-1}`. -/
def shift : L →ₗᵢ[ℝ] L where
  toFun x := ⟨fun k => x (k - 1), (memℓp_gen_iff two_pos).2
    ((Equiv.subRight (1 : ℤ)).summable_iff.2 ((lp.memℓp x).summable two_pos))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow two_pos, lp.norm_eq_tsum_rpow two_pos]
    congr 1
    exact (Equiv.subRight (1 : ℤ)).tsum_eq fun k => ‖x k‖ ^ (2 : ℝ≥0∞).toReal

lemma shift_apply (x : L) (k : ℤ) : shift x k = x (k - 1) := rfl

lemma shift_e (k : ℤ) : shift (e k) = e (k + 1) := by
  ext j
  simp only [shift_apply, e, lp.single_apply, Pi.single_apply, sub_eq_iff_eq_add]

/-- A continuous linear map with `Ue_k = e_{k+1}` is the shift. -/
lemma eq_shift (U : L →L[ℝ] L) (hU : ∀ k, U (e k) = e (k + 1)) (x : L) : U x = shift x := by
  have h := lp.hasSum_single (E := fun _ : ℤ => ℝ) (p := 2) (by norm_num) x
  have t (k : ℤ) : lp.single (E := fun _ : ℤ => ℝ) 2 k (x k) = x k • e k := by
    rw [e, ← lp.single_smul, smul_eq_mul, mul_one]
  simp only [t] at h
  have a := h.mapL U
  have b := h.mapL shift.toContinuousLinearMap
  have c (k : ℤ) : shift.toContinuousLinearMap (x k • e k) = U (x k • e k) := by
    rw [map_smul, map_smul, hU]; exact congrArg _ (shift_e k)
  simp only [c] at b
  exact a.unique b

/-- There is exactly one continuous linear map with `Ue_k = e_{k+1}`. -/
theorem shift_unique : ∃! U : L →L[ℝ] L, ∀ k, U (e k) = e (k + 1) :=
  ⟨shift.toContinuousLinearMap, shift_e, fun U hU => ContinuousLinearMap.ext fun x => eq_shift U hU x⟩

/-- Step 2: only `0` is fixed. -/
lemma fixed_zero (x : L) (h : shift x = x) : x = 0 := by
  have one (k : ℤ) : x (k - 1) = x k := by conv_rhs => rw [← h, shift_apply]
  have const (k : ℤ) : x k = x 0 := by
    induction k with
    | zero => rfl
    | succ i ih => rw [← one, add_sub_cancel_right, ih]
    | pred i ih => rw [one, ih]
  have s := (lp.memℓp x).summable two_pos
  simp only [const] at s
  have z := (summable_const_iff _).1 s
  ext k
  rw [const]
  simpa using z

/-- Step 3: `‖e_0 + ⋯ + e_{n-1}‖ = √n`. -/
lemma norm_sum_e (n : ℕ) : ‖∑ i ∈ range n, e i‖ = √n := by
  have h := lp.norm_sum_single (E := fun _ : ℤ => ℝ) (p := 2) two_pos (fun _ => 1)
    ((range n).map Nat.castEmbedding)
  rw [sum_map] at h
  refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _)).2 ?_ |>.symm
  rw [← pow_two]
  symm
  simpa [e] using h

/-- Steps 2 and 3: parts (b) and (c). -/
theorem parts_bc (U : L →L[ℝ] L) (hU : ∀ k, U (e k) = e (k + 1)) :
    (∀ x, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, (U ^ i) x) atTop (𝓝 0)) ∧
    (¬∃ y, e 0 = y - U y) ∧
    e 0 - e 5 = (e 0 + e 1 + e 2 + e 3 + e 4) - U (e 0 + e 1 + e 2 + e 3 + e 4) := by
  have co (i : ℕ) (x : L) : (U ^ i) x = (U.toLinearMap ^ i) x := by
    rw [← ContinuousLinearMap.toLinearMap_pow]; rfl
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simp only [co]
    exact mean_ergodic shift (fun x => (eq_shift U hU x).symm) x 0 (map_zero U) fun v hv => by
      rw [fixed_zero v ((eq_shift U hU v).symm.trans hv), inner_zero_right]
  · intro h
    obtain ⟨B, hB⟩ := (BoundedSums.bounded_sums U.toLinearMap
      (fun z => by rw [ContinuousLinearMap.coe_coe, eq_shift U hU, LinearIsometry.norm_map]) (e 0)).2 h
    have pw (i : ℕ) : (U ^ i) (e 0) = e i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hU]; push_cast; rfl
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 B ^ 2)
    have n1 : 1 ≤ n := by
      have : (0 : ℝ) < n := (sq_nonneg _).trans_lt hn
      exact_mod_cast this
    have := hB n n1
    simp only [← co, pw, norm_sum_e] at this
    exact absurd (Real.lt_sqrt_of_sq_lt hn) (not_lt.2 (this.trans (le_max_right _ _)))
  · simp only [map_add, hU]
    norm_num
    abel

/-- `x.ana.orbit-means.two-shifts.solution`. (a) For a permutation `π` of `{1, …, m}` the averages
tend to the means over the cycles, and `x = y - Uy` has a solution exactly if the entries of `x` on
each cycle have the sum `0`. (b) and (c) are about the shift of `ℓ²(ℤ)`. -/
theorem two_shifts :
    (∀ (m : ℕ) (π : Equiv.Perm (Fin m))
      (U : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      (∀ k, U (EuclideanSpace.single k 1) = EuclideanSpace.single (π k) 1) →
      ∀ x : EuclideanSpace ℝ (Fin m),
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, (U ^ i) x) atTop (𝓝 (cycleMean π x)) ∧
        ((∃ y, x = y - U y) ↔ ∀ k, ∑ j ∈ cyc π k, x j = 0)) ∧
    (∃! U : L →L[ℝ] L, ∀ k, U (e k) = e (k + 1)) ∧
    ∀ U : L →L[ℝ] L, (∀ k, U (e k) = e (k + 1)) →
      (∀ x, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ range n, (U ^ i) x) atTop (𝓝 0)) ∧
      (¬∃ y, e 0 = y - U y) ∧
      e 0 - e 5 = (e 0 + e 1 + e 2 + e 3 + e 4) - U (e 0 + e 1 + e 2 + e 3 + e 4) :=
  ⟨fun _ _ _ hU x => part_a hU x, shift_unique, parts_bc⟩

end Arche.Lessons.Next.N14Ergodic.TwoShifts
