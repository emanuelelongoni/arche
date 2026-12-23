import Arche.Lessons.Distributions.Point
import Arche.Lessons.Distributions.Rules
import Arche.Lessons.Distributions.PrincipalValue
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
open Arche.Lessons.Distributions.PrincipalValue Arche.Lessons.Distributions.Higher
open Arche.Lessons.Distributions.Support
namespace Arche.Lessons.Distributions.Division

/-- The derivative `δ^{(k)}` of the delta distribution on `ℝ`. -/
noncomputable def dirac (k : ℕ) : DistrR := (dD 0)^[k] (delta 0)

/-- The value `φ^{(k)}(0)`. -/
noncomputable def jet (k : ℕ) (φ : TestR) : ℂ := ((dT 0)^[k] φ) 0

lemma dirac_apply (k : ℕ) (φ : TestR) : dirac k φ = (-1) ^ k * jet k φ := by
  unfold dirac jet
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dD_apply, ih, Function.iterate_succ_apply, pow_succ]
    ring

lemma iterate_coe (k : ℕ) (φ : TestR) : ((dT 0)^[k] φ : TestR).1 = W (List.replicate k 0) φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', List.replicate_succ, W_cons, ← ih]; rfl

lemma jet_eq_D (α : Fin 1 → ℕ) (φ : TestR) : jet (α 0) φ = D α φ 0 := by
  rw [jet, iterate_coe, D]; simp [word, List.finRange_succ]

/-- `jet k φ` is the usual `k`-th derivative at `0`. -/
lemma jet_eq_iteratedDeriv (k : ℕ) (φ : TestR) : jet k φ = iteratedDeriv k φ 0 := by
  rw [← D_line fun _ => k]; exact jet_eq_D (fun _ => k) φ

lemma order_line (α : Fin 1 → ℕ) : order α = α 0 := by simp [order]

lemma pow_smooth (m : ℕ) : ContDiffOn ℝ ∞ (fun x : ℝ => (x : ℂ) ^ m) (⊤ : Opens ℝ) :=
  id_smooth.pow m

/-- `(xφ)^{(k)} = x φ^{(k)} + k φ^{(k-1)}`. -/
lemma iterate_x (k : ℕ) (φ : TestR) : (dT 0)^[k] (mT _ id_smooth φ) =
    mT _ id_smooth ((dT 0)^[k] φ) + (k : ℂ) • (dT 0)^[k - 1] φ := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, Rules.dT_mT]
    have h1 : mT _ (pd_smoothOn (⊤ : Opens ℝ).isOpen id_smooth 0) ((dT 0)^[k] φ) =
        (dT 0)^[k] φ := by
      ext x
      have hd : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
        simpa using! Complex.ofRealCLM.hasDerivAt (x := x)
      rw [mT_apply, pd_line, hd.deriv, one_mul]
    have h2 : (k : ℂ) • dT 0 ((dT 0)^[k - 1] φ) = (k : ℂ) • (dT 0)^[k] φ := by
      cases k with
      | zero => ext x; simp
      | succ k => rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply' (dT 0) k φ]
    rw [h1, h2, Nat.add_sub_cancel, Function.iterate_succ_apply']
    ext x
    simp only [Test.add_apply, Test.smul_apply]
    push_cast; ring

/-- `(x^m φ)^{(k)}(0)` is `0` for `k < m` and `k!/(k-m)! φ^{(k-m)}(0)` for `k ≥ m`. The factor
`k (k-1) ⋯ (k-m+1)` covers both cases. -/
lemma jet_pow (m : ℕ) : ∀ (k : ℕ) (φ : TestR),
    jet k (mT _ (pow_smooth m) φ) = k.descFactorial m * jet (k - m) φ := by
  induction m with
  | zero =>
    intro k φ
    have : mT _ (pow_smooth 0) φ = φ := by ext x; simp
    rw [this]; simp
  | succ m ih =>
    intro k φ
    have e : mT _ (pow_smooth (m + 1)) φ = mT _ id_smooth (mT _ (pow_smooth m) φ) := by
      ext x; simp only [mT_apply]; ring
    have h : jet k (mT _ (pow_smooth (m + 1)) φ) = k * jet (k - 1) (mT _ (pow_smooth m) φ) := by
      rw [e, jet, iterate_x]; simp [jet]
    rw [h, ih]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
      push_cast; ring

/-- Step 1. If `x^m T = 0`, the support of `T` is contained in `{0}`. For `φ ∈ 𝒟(ℝ \ {0})` the
function `x^{-m} φ` is a test function. -/
theorem support_origin {m : ℕ} {T : DistrR} (hT : mD _ (pow_smooth m) T = 0) : support T ⊆ {0} := by
  rw [support_subset_iff isClosed_singleton]
  intro φ hφ
  have h0 : (0 : ℝ) ∉ tsupport φ := fun h => (hφ h).2 rfl
  have hs : ContDiff ℝ ∞ fun x : ℝ => ((x : ℂ) ^ m)⁻¹ * φ x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · have hx0 : (x : ℂ) ^ m ≠ 0 :=
        pow_ne_zero m (Complex.ofReal_ne_zero.2 fun h => h0 (h ▸ hx))
      exact (((Complex.ofRealCLM.contDiff.pow m).contDiffAt).inv hx0).mul φ.smooth.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  let ψ : TestR := mkTest _ hs.contDiffOn (tsupport φ) φ.compact φ.support fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  have e : mT _ (pow_smooth m) ψ = φ := by
    ext x
    rw [mT_apply]
    change (x : ℂ) ^ m * (((x : ℂ) ^ m)⁻¹ * φ x) = φ x
    by_cases hx : x ∈ tsupport φ
    · rw [mul_inv_cancel_left₀]
      exact pow_ne_zero m (Complex.ofReal_ne_zero.2 fun h => h0 (h ▸ hx))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have : mD _ (pow_smooth m) T ψ = 0 := by rw [hT]; rfl
  rwa [mD_apply, e] at this

/-- The number `k ≤ N` as a multi-index. -/
def single {N k : ℕ} (h : k ≤ N) : {α : Fin 1 → ℕ // order α ≤ N} :=
  ⟨fun _ => k, by rw [order_line]; exact h⟩

/-- A distribution on `ℝ` with support in `{0}` is a combination of the `δ^{(k)}`. -/
lemma point_line {T : DistrR} (h : support T ⊆ {0}) :
    ∃ (N : ℕ) (c : ℕ → ℂ), T = ∑ k ∈ Finset.range N, c k • dirac k := by
  obtain ⟨N, c, hc, -⟩ := Point.point T h
  refine ⟨N + 1, fun k => if h : k ≤ N then c (single h) else 0, ?_⟩
  rw [hc]
  refine Finset.sum_bij' (fun α _ => α.1 0)
    (fun k hk => single (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) ?_ ?_ ?_ ?_ ?_
  · intro α _
    have := α.2
    rw [order_line] at this
    simpa [Nat.lt_succ_iff] using this
  · simp
  · intro α _
    apply Subtype.ext; ext i; rw [Subsingleton.elim i 0]; rfl
  · intro k _; rfl
  · intro α _
    have h1 : α.1 0 ≤ N := by have := α.2; rwa [order_line] at this
    have h2 : single h1 = α := by
      apply Subtype.ext; ext i; rw [Subsingleton.elim i 0]; rfl
    have h3 : (if h : α.1 0 ≤ N then c (single h) else 0) = c α := by rw [dite_eq_left h1, h2]
    simp only [h3]
    congr 1
    ext φ
    rw [DD_apply, dirac_apply, order_line, jet_eq_D]; simp

/-- Step 2. `x^m T = 0` if and only if `T = ∑_{k<m} c_k δ^{(k)}`. -/
theorem power (m : ℕ) (T : DistrR) : mD _ (pow_smooth m) T = 0 ↔
    ∃ c : ℕ → ℂ, T = ∑ k ∈ Finset.range m, c k • dirac k := by
  have val (k : ℕ) (φ : TestR) : dirac k (mT _ (pow_smooth m) φ) =
      (-1) ^ k * (k.descFactorial m * jet (k - m) φ) := by rw [dirac_apply, jet_pow]
  constructor
  · intro hT
    obtain ⟨N, c, rfl⟩ := point_line (support_origin hT)
    -- `c_k = 0` for `m ≤ k < N`, because the values `φ^{(j)}(0)` can be chosen freely.
    have zero (k : ℕ) (hk : k ∈ Finset.range N) (hm : m ≤ k) : c k = 0 := by
      obtain ⟨χ, h1, -⟩ := exists_cutoff (E := ℝ)
      let φ : TestR := cutMono χ fun _ => k - m
      have hφ (i : ℕ) : jet i φ = if i = k - m then 1 else 0 := by
        have := D_cutMono h1 (fun _ => k - m) (fun _ => i)
        rw [← jet_eq_D] at this
        rw [this]; congr 1
        exact propext ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
      have h2 : mD _ (pow_smooth m) (∑ k ∈ Finset.range N, c k • dirac k) φ = 0 := by
        rw [hT]; rfl
      rw [mD_apply, Distr.sum_apply, Finset.sum_eq_single k] at h2
      · rw [Distr.smul_apply, val, hφ, ite_eq_left rfl, mul_one] at h2
        have h3 : (k.descFactorial m : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hm))
        simpa [h3] using h2
      · intro i _ hi
        rw [Distr.smul_apply, val, hφ]
        rcases lt_or_ge i m with h | h
        · simp [Nat.descFactorial_eq_zero_iff_lt.2 h]
        · rw [ite_eq_right (by omega)]; simp
      · exact fun h => absurd hk h
    refine ⟨fun k => if k < N then c k else 0, ?_⟩
    calc ∑ k ∈ Finset.range N, c k • dirac k
        = ∑ k ∈ Finset.range N, (if k < N then c k else 0) • dirac k :=
          Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.1 hk]
      _ = ∑ k ∈ Finset.range (max N m), (if k < N then c k else 0) • dirac k :=
          Finset.sum_subset (by simp) fun k _ hk => by
            simp only [Finset.mem_range] at hk
            simp [hk]
      _ = ∑ k ∈ Finset.range m, (if k < N then c k else 0) • dirac k :=
          (Finset.sum_subset (by simp) fun k _ hk => by
            by_cases h : k < N
            · simp [zero k (by simpa using h) (by simpa using hk)]
            · simp [h]).symm
  · rintro ⟨c, rfl⟩
    ext φ
    rw [mD_apply, Distr.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Distr.smul_apply, val, Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hk)]
    simp

/-- `x T = 0` if and only if `T = c δ`. -/
theorem first (T : DistrR) : mD _ id_smooth T = 0 ↔ ∃ c : ℂ, T = c • delta 0 := by
  have e : mD _ id_smooth T = mD _ (pow_smooth 1) T := by
    ext φ; rw [mD_apply, mD_apply]; congr 1; ext x; simp
  rw [e, power 1]
  constructor
  · rintro ⟨c, h⟩; exact ⟨c 0, by simpa [dirac] using h⟩
  · rintro ⟨c, h⟩; exact ⟨fun _ => c, by simpa [dirac] using h⟩

/-- `x.ana.distributions.division.solution`. For distributions `T` on `ℝ`: `x T = 0` exactly for
`T = c δ`; `x^m T = 0`, with `m ≥ 1`, exactly for `T = ∑_{k<m} c_k δ^{(k)}`; and `x T = 1` exactly for
`T = pv 1/x + c δ`, with arbitrary constants. -/
theorem division :
    (∀ T : DistrR, mD (fun x : ℝ => (x : ℂ)) id_smooth T = 0 ↔ ∃ c : ℂ, T = c • delta 0) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ T : DistrR, mD (fun x : ℝ => (x : ℂ) ^ m) (pow_smooth m) T = 0 ↔
      ∃ c : ℕ → ℂ, T = ∑ k ∈ Finset.range m, c k • (dD 0)^[k] (delta 0)) ∧
    ∀ T : DistrR, mD (fun x : ℝ => (x : ℂ)) id_smooth T = ofFun (fun _ => 1) one_locInt ↔
      ∃ c : ℂ, T = pv + c • delta 0 := by
  refine ⟨first, fun m _ T => power m T, fun T => ?_⟩
  -- Step 3. The difference `S` of two solutions satisfies `x S = 0`.
  rw [← x_mul_pv, ← sub_eq_zero, ← map_sub, first]
  exact exists_congr fun c => sub_eq_iff_eq_add'

end Arche.Lessons.Distributions.Division
