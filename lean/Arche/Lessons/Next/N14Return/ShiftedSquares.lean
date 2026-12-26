import Arche.Lessons.Ergodic.Squares
import Arche.Lessons.Next.N14Return.Times

/-! The numbers `n² - k²` are unavoidable; the numbers `n² - 2` and `n² - 3` are not. -/

open Filter Topology Finset MeasureTheory
open Arche.Lessons.Ergodic
namespace Arche.Lessons.Next.N14Return.ShiftedSquares

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (U : E →ₗᵢ[ℝ] E)

/-- The space `F_r` of the vectors with `U^r g = g`. -/
def fixed (r : ℕ) : Submodule ℝ E :=
  (U^r).toContinuousLinearMap.eqLocus (1 : E →L[ℝ] E)

omit [CompleteSpace E] in
lemma mem_fixed {r : ℕ} {v : E} : v ∈ fixed U r ↔ (U^r) v = v := Iff.rfl

instance (r : ℕ) : CompleteSpace (fixed U r) :=
  inferInstanceAs (CompleteSpace ((U^r).toContinuousLinearMap.eqLocus (1 : E →L[ℝ] E)))

omit [CompleteSpace E] in
lemma fixed_mono {r s : ℕ} (h : r ∣ s) : fixed U r ≤ fixed U s := fun _ hv =>
  Squares.multiple U hv h

/-- The time `t_m = q²m² + 2kqm`, which is `n² - k²` for `n = qm + k`. -/
def time (k q m : ℕ) : ℕ := q^2*m^2+2*k*q*m

lemma time_eq (k q m : ℕ) : time k q m = (q*m+k)^2-k^2 := by
  rw [time, eq_tsub_iff_add_eq_of_le (Nat.pow_le_pow_left (by omega) 2)]
  ring

lemma dvd_time (k q m : ℕ) : q ∣ time k q m := ⟨q*m^2+2*k*m, by unfold time; ring⟩

/-- Step 1. If `x` is perpendicular to all `F_r`, the means of `U^{t_m} x` tend to `0`. The index `m` of
the sum stands for the member `m + 1`. -/
theorem step1 (k q : ℕ) (hq : 0 < q) (x : E) (hx : ∀ r, 0 < r → ∀ z ∈ fixed U r, inner ℝ z x = 0) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ m ∈ range N, (U^time k q (m+1)) x) atTop (𝓝 0) := by
  let u (m : ℕ) := (U^time k q (m+1)) x
  apply VanDerCorput.vanDerCorput (𝕜 := ℝ) u ⟨‖x‖, fun n => by simp [u]⟩
  intro h hh
  let r := 2*q^2*h
  -- with the index `m + 1` for `m` the constant is `c + r`
  let c := q^2*h^2+2*k*q*h
  have e (m : ℕ) : inner ℝ (u (m+h)) (u m) = inner ℝ (((U^r)^m) ((U^(r+c)) x)) x := by
    have a : time k q (m+h+1) = time k q (m+1)+(r*m+(r+c)) := by unfold time r c; ring
    unfold u
    rw [a, pow_add, pow_add, ← pow_mul]
    exact (U^time k q (m+1)).inner_map_map _ _
  simp_rw [e]
  -- the mean ergodic theorem for `U^r`
  let V := (U^r).toContinuousLinearMap
  have b : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun z => by simp [V]
  let P := (fixed U r).orthogonalProjectionOnto ((U^(r+c)) x)
  have h0 : inner ℝ (P : E) x = 0 := hx r (by unfold r; positivity) P P.property
  have lim : Tendsto (fun N => inner ℝ (birkhoffAverage ℝ V id N ((U^(r+c)) x)) x) atTop
      (𝓝 (inner ℝ (P : E) x)) :=
    (V.tendsto_birkhoffAverage_orthogonalProjection b _).inner tendsto_const_nhds
  rw [h0] at lim
  simpa only [birkhoffAverage, birkhoffSum, id_eq, real_inner_smul_left, sum_inner,
    smul_eq_mul, LinearIsometry.coe_pow, V, LinearIsometry.coe_toContinuousLinearMap] using lim

/-- Step 2 in the Hilbert space. Let `e` be a fixed unit vector (the constant function `1`) with
`⟨f, e⟩ > 0`. For some `q` and `m` the vectors `U^{t_m} f` and `f` have a positive product. -/
theorem step2 (k : ℕ) (f e : E) (hf : ‖f‖ ≤ 1) (he : ‖e‖ = 1) (hu : U e = e)
    (ha : 0 < inner ℝ f e) :
    ∃ q m, 0 < q ∧ 0 < m ∧ 0 < inner ℝ ((U^time k q m) f) f := by
  have up : Monotone fun j : ℕ => fixed U j.factorial := fun i j h =>
    fixed_mono U (Nat.factorial_dvd_factorial h)
  let K := (⨆ j : ℕ, fixed U j.factorial).topologicalClosure
  let y := K.starProjection f
  let x := f-y
  have hx (r : ℕ) (hr : 0 < r) (z : E) (hz : z ∈ fixed U r) : inner ℝ z x = 0 := by
    refine (K.mem_orthogonal x).mp (K.sub_starProjection_mem_orthogonal f) z ?_
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem r
      (fixed_mono U (Nat.dvd_factorial hr le_rfl) hz))
  let a := inner ℝ f e
  let ε := a^2/2
  have hε : 0 < ε := by unfold ε a; positivity
  -- some `P_q f`, with `q` a factorial, is near `y`
  have hy : y ∈ closure ((⨆ j : ℕ, fixed U j.factorial : Submodule ℝ E) : Set E) :=
    (K.orthogonalProjectionOnto f).property
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp hy ε hε
  obtain ⟨j, hv⟩ := (Submodule.mem_iSup_of_directed _ up.directed_le).mp hv
  let q := j.factorial
  have hq : 0 < q := j.factorial_pos
  let p := (fixed U q).starProjection f
  have hp : p ∈ fixed U q := ((fixed U q).orthogonalProjectionOnto f).property
  have same : p = (fixed U q).starProjection y := by
    have : (fixed U q).starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr
        ((Submodule.mem_orthogonal _ _).mpr fun z hz => hx q hq z hz)
    rw [map_sub, sub_eq_zero] at this
    exact this
  have near : ‖y-p‖ ≤ ε := by
    rw [same, Submodule.starProjection_minimal]
    rw [dist_eq_norm] at hd
    exact (ciInf_le (show BddBelow (Set.range fun z : fixed U q => ‖y-(z:E)‖) from
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩) (⟨v, hv⟩ : fixed U q)).trans hd.le
  have project (z : E) (hz : z ∈ fixed U q) : inner ℝ f z = inner ℝ p z := by
    have := Submodule.starProjection_inner_eq_zero f z hz
    rwa [inner_sub_left, sub_eq_zero] at this
  -- `‖P_q f‖ ≥ ⟨P_q f, 1⟩ = ⟨f, 1⟩ = a`
  have large : a ≤ ‖p‖ := by
    have he1 : e ∈ fixed U q := fixed_mono U (one_dvd q) (by rwa [mem_fixed, pow_one])
    have := real_inner_le_norm p e
    rwa [he, mul_one, ← project e he1] at this
  have square : a^2 ≤ inner ℝ p f := by
    rw [real_inner_comm, project p hp, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ ha.le large 2
  -- every member is at least `⟨U^{t_m} x, f⟩ + ‖P_q f‖² - ε`
  have member (m : ℕ) :
      inner ℝ ((U^time k q m) x) f+(a^2-ε) ≤ inner ℝ ((U^time k q m) f) f := by
    have keep : (U^time k q m) p = p := fixed_mono U (dvd_time k q m) hp
    have split : f = x+(y-p)+p := by unfold x; abel
    have b := (abs_le.mp (abs_real_inner_le_norm ((U^time k q m) (y-p)) f)).1
    rw [LinearIsometry.norm_map] at b
    have c : ‖y-p‖*‖f‖ ≤ ε := by
      nlinarith [norm_nonneg (y-p), norm_nonneg f]
    have d : (U^time k q m) f = (U^time k q m) x+(U^time k q m) (y-p)+p := by
      conv_lhs => rw [split, map_add, map_add, keep]
    rw [d, inner_add_left, inner_add_left]
    linarith
  -- the means of the first part tend to `0`
  have small := (step1 U k q hq x hx).inner (𝕜 := ℝ) (tendsto_const_nhds (x := f))
  rw [inner_zero_left] at small
  have gap : a^2-ε = ε := by unfold ε; ring
  obtain ⟨N, hN, hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (small.eventually (lt_mem_nhds (neg_neg_of_pos hε)))).exists
  by_contra! none
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine not_le_of_gt hs ?_
  rw [real_inner_smul_left, sum_inner, inv_mul_le_iff₀ hN']
  have := sum_le_sum (s := range N) (f := fun m => inner ℝ ((U^time k q (m+1)) x) f)
    (g := fun _ => -ε) fun m _ => by
      have := none q (m+1) hq (by omega)
      have := member (m+1)
      linarith
  simpa using this

end Hilbert

/-- Part (a) for a space in any universe: with `U g = g ∘ T` and `f = 1_A`. -/
theorem partA {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (mA : MeasurableSet A) (pos : 0 < μ A) (k : ℕ) :
    ∃ n > k, 0 < μ (A ∩ T^[n^2-k^2] ⁻¹' A) := by
  let U : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  let ind (s : Set X) (h : MeasurableSet s) := indicatorConstLp 2 h (measure_ne_top μ s) (1:ℝ)
  have product (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      inner ℝ (ind s hs) (ind t ht) = μ.real (s ∩ t) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ..
  have it (n : ℕ) : (U^n) (ind A mA) = ind (T^[n] ⁻¹' A) ((hT.measurable.iterate n) mA) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change U ((U^n) _) = _
      rw [ih]
      rfl
  have norm (s : Set X) (h : MeasurableSet s) : ‖ind s h‖^2 = μ.real s := by
    rw [← real_inner_self_eq_norm_sq, product, Set.inter_self]
  have unit : ‖ind Set.univ .univ‖ = 1 := by
    have := norm Set.univ .univ
    rw [probReal_univ] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have bound : ‖ind A mA‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).mp ((norm A mA).trans_le measureReal_le_one)
  obtain ⟨q, m, hq, hm, h⟩ := step2 U k (ind A mA) (ind Set.univ .univ) bound unit rfl (by
    rw [product, Set.inter_univ]
    exact ENNReal.toReal_pos pos.ne' (measure_ne_top μ A))
  have := Nat.mul_pos hq hm
  refine ⟨q*m+k, by omega, ?_⟩
  rw [it, product, Set.inter_comm, time_eq] at h
  exact (ENNReal.toReal_pos_iff.mp h).1

/-- Step 3, the remainders on division by `3`: `n² - 2` is no multiple of `3`. -/
lemma not_three {n : ℕ} (hn : 2 ≤ n) : ¬ 3 ∣ n^2-2 := by
  have : 2^2 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have r : n^2 % 3 = 0 ∨ n^2 % 3 = 1 := by
    have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases n % 3 <;> simp
  omega

/-- Step 3, the remainders on division by `4`: `n² - 3` is no multiple of `4`. -/
lemma not_four {n : ℕ} (hn : 2 ≤ n) : ¬ 4 ∣ n^2-3 := by
  have : 2^2 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have r : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
    have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases n % 4 <;> simp
  omega

/-- `x.ana.recurrence.shifted-squares.solution`. (a) For `k ≥ 1` the numbers `n² - k²` with `n > k` are
unavoidable. (b) The numbers `n² - 2` with `n ≥ 2` can be avoided, and also the numbers `n² - 3` with
`n ≥ 2`. (c) In (a) every `n = qm + k` gives a multiple of `q`; for the two lists no `n` gives a multiple
of `q` when `q` is a multiple of `3`, or of `4`. -/
theorem shifted_squares :
    (∀ k ≥ 1, Times.Unavoidable {t | ∃ n > k, t = n^2-k^2}) ∧
    (¬ Times.Unavoidable {t | ∃ n ≥ 2, t = n^2-2} ∧ ¬ Times.Unavoidable {t | ∃ n ≥ 2, t = n^2-3}) ∧
    (∀ k q m : ℕ, q ∣ (q*m+k)^2-k^2) ∧
    (∀ q, 3 ∣ q → ∀ n ≥ 2, ¬ q ∣ n^2-2) ∧ (∀ q, 4 ∣ q → ∀ n ≥ 2, ¬ q ∣ n^2-3) := by
  refine ⟨fun k _ X _ μ _ T hT A mA pos => ?_, ⟨?_, ?_⟩, fun k q m => time_eq k q m ▸ dvd_time k q m,
    fun q hq n hn h => not_three hn (hq.trans h), fun q hq n hn h => not_four hn (hq.trans h)⟩
  · obtain ⟨n, hn, h⟩ := partA hT mA pos k
    exact ⟨_, ⟨n, hn, rfl⟩, h⟩
  · refine Times.avoided_by_cycle (q := 3) (by norm_num) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact not_three hn
  · refine Times.avoided_by_cycle (q := 4) (by norm_num) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact not_four hn

end Arche.Lessons.Next.N14Return.ShiftedSquares
