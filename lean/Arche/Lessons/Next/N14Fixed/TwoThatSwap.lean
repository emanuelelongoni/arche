import Arche.Lessons.Next.N14Fixed.Shared
import Arche.Lessons.Next.N14Orbits.WatchedQuantity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Two quantities that take each other's place: the sum of the squares does not increase. -/

namespace Arche.Lessons.Next.N14Fixed.TwoThatSwap

open Filter Topology Set Function Arche.Lessons.Next.N14Fixed.Shared
open Arche.Lessons.Next.N14Orbits.Shared Arche.Lessons.Next.N14Orbits.LimitSetBasics
open Arche.Lessons.Next.N14Orbits.FiniteLimitSet Arche.Lessons.Next.N14Orbits.WatchedQuantity

noncomputable section

/-- The plane with the Euclidean distance. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `F(x, y) = (y/(1+x²), x/(1+y²))`. -/
def F (z : Plane) : Plane := !₂[z 1 / (1 + z 0 ^ 2), z 0 / (1 + z 1 ^ 2)]

/-- `V(x, y) = x² + y²`. -/
def V (z : Plane) : ℝ := z 0 ^ 2 + z 1 ^ 2

@[simp] lemma F_zero (z : Plane) : F z 0 = z 1 / (1 + z 0 ^ 2) := rfl
@[simp] lemma F_one (z : Plane) : F z 1 = z 0 / (1 + z 1 ^ 2) := rfl

lemma plane_ext {z w : Plane} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma V_eq (z : Plane) : V z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [V]

lemma V_continuous : Continuous V := by unfold V; fun_prop

lemma F_continuous : Continuous F := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (by fun_prop : Continuous fun z : Plane => z 1).div (by fun_prop) fun z => by positivity
  · exact (by fun_prop : Continuous fun z : Plane => z 0).div (by fun_prop) fun z => by positivity

lemma F_origin : F 0 = 0 := plane_ext (by simp) (by simp)

/-- One coordinate: `(s/(1+r²))² ≤ s²`, with equality only if `r s = 0`. -/
lemma coord (r s : ℝ) : (s / (1 + r ^ 2)) ^ 2 ≤ s ^ 2 ∧
    ((s / (1 + r ^ 2)) ^ 2 = s ^ 2 → r * s = 0) := by
  have key : s ^ 2 - (s / (1 + r ^ 2)) ^ 2 =
      (r * s) ^ 2 * (2 + r ^ 2) / (1 + r ^ 2) ^ 2 := by
    field_simp
    ring
  constructor
  · have : 0 ≤ (r * s) ^ 2 * (2 + r ^ 2) / (1 + r ^ 2) ^ 2 := by positivity
    linarith
  · intro h
    by_contra hne
    have : 0 < (r * s) ^ 2 * (2 + r ^ 2) / (1 + r ^ 2) ^ 2 := by positivity
    linarith

/-- The sum of the squares does not increase, -/
lemma V_le (z : Plane) : V (F z) ≤ V z := by
  have h1 := (coord (z 0) (z 1)).1
  have h2 := (coord (z 1) (z 0)).1
  simp only [V, F_zero, F_one]
  linarith

/-- and it stands still exactly on the axes. -/
lemma V_eq_iff (z : Plane) : V (F z) = V z ↔ z 0 * z 1 = 0 := by
  constructor
  · intro h
    have h1 := (coord (z 0) (z 1)).1
    have h2 := (coord (z 1) (z 0)).1
    simp only [V, F_zero, F_one] at h
    exact (coord (z 0) (z 1)).2 (by linarith)
  · intro h
    rcases mul_eq_zero.1 h with h | h <;> simp [V, h]

lemma norm_le (z : Plane) : ‖F z‖ ≤ ‖z‖ := by
  have := V_le z
  rw [V_eq, V_eq] at this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- On the axes `F` exchanges the coordinates, so `F²(q) = q`. -/
lemma twice {q : Plane} (h : q 0 * q 1 = 0) : F (F q) = q := by
  rcases mul_eq_zero.1 h with h | h <;> exact plane_ext (by simp [h]) (by simp [h])

lemma swap {q : Plane} (h : q 0 * q 1 = 0) (hq : q ≠ 0) : F q ≠ q := fun hfix => by
  have h0 := congrArg (fun z : Plane => z 0) hfix
  have h1 := congrArg (fun z : Plane => z 1) hfix
  simp only [F_zero, F_one] at h0 h1
  rcases mul_eq_zero.1 h with h | h
  · rw [h] at h0
    exact hq (plane_ext (by simpa using h) (by simpa using h0))
  · rw [h] at h1
    exact hq (plane_ext (by simpa using h1) (by simpa using h))

/-- Step 1. -/
lemma stable : Stable F 0 := fun ε hε => ⟨ε, hε, fun x hx n => by
  rw [dist_zero_right] at hx ⊢
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact (norm_le _).trans_lt ih⟩

/-- Along the even times a point on the axes stands still. -/
lemma even_iterate {q : Plane} (h : F (F q) = q) (n : ℕ) : F^[2 * n] q = q := by
  rw [iterate_mul]
  exact iterate_fixed h n

lemma tendsto_even : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_id.const_mul_atTop' two_pos

/-- Step 2. -/
lemma not_attracting : ¬ Attracting F 0 := by
  rintro ⟨δ, hδ, h⟩
  have hax : (!₂[δ / 2, 0] : Plane) 0 * (!₂[δ / 2, 0] : Plane) 1 = 0 := by simp
  have hnear : dist (!₂[δ / 2, 0] : Plane) 0 < δ := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [abs_of_pos hδ, Real.sqrt_sq (half_pos hδ).le] using hδ
  have h1 := (h _ hnear).comp tendsto_even
  simp only [comp_def, even_iterate (twice hax)] at h1
  have h2 := congrArg (fun z : Plane => z 0) (tendsto_nhds_unique tendsto_const_nhds h1)
  simp at h2
  linarith

/-- Steps 3 and 4. The disc `D` through `z` is compact and mapped into itself; the limit set of `z`
in `D` lies in `{(±ϱ, 0), (0, ±ϱ)}`, so it is finite, and the orbit follows a point `q` of it. -/
lemma follows (z : Plane) : ∃ ϱ : ℝ, 0 ≤ ϱ ∧
    limitSet F z ⊆ {!₂[ϱ, 0], !₂[-ϱ, 0], !₂[0, ϱ], !₂[0, -ϱ]} ∧
    ∃ q ∈ limitSet F z, q 0 * q 1 = 0 ∧
      Tendsto (fun n : ℕ => ‖F^[n] z - F^[n] q‖) atTop (𝓝 0) := by
  have hmaps : MapsTo F (Metric.closedBall 0 ‖z‖) (Metric.closedBall 0 ‖z‖) := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    exact (norm_le w).trans hw
  let D := Metric.closedBall (0 : Plane) ‖z‖
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let G : D → D := hmaps.restrict F D D
  have hG : Continuous G := F_continuous.restrict hmaps
  let z' : D := ⟨z, by simp [D]⟩
  have hiter : ∀ (n : ℕ) (w : D), ((G^[n] w : D) : Plane) = F^[n] w := fun n w => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  -- the limit set in the plane and the limit set in the disc
  have hlim : ∀ w : Plane, w ∈ limitSet F z ↔ ∃ h : w ∈ D, (⟨w, h⟩ : D) ∈ limitSet G z' := by
    intro w
    constructor
    · intro hw
      have hwD : w ∈ D := by
        refine Metric.isClosed_closedBall.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
        obtain ⟨n, -, hn⟩ := hw ε hε 0
        exact ⟨F^[n] z, by rw [← hiter n z']; exact (G^[n] z').2, by rwa [dist_comm]⟩
      refine ⟨hwD, fun ε hε N => ?_⟩
      obtain ⟨n, hN, hn⟩ := hw ε hε N
      exact ⟨n, hN, by rw [Subtype.dist_eq, hiter]; exact hn⟩
    · rintro ⟨h, hw⟩ ε hε N
      obtain ⟨n, hN, hn⟩ := hw ε hε N
      rw [Subtype.dist_eq, hiter] at hn
      exact ⟨n, hN, hn⟩
  obtain ⟨⟨-, -, -⟩, -, hcomp⟩ := limit_set_basics hG z'
  obtain ⟨⟨q₀, hq₀⟩, -, -⟩ := hcomp inferInstance
  have hq₀' : (q₀ : Plane) ∈ limitSet F z := (hlim _).2 ⟨q₀.2, hq₀⟩
  -- `V` is constant on the limit set, so `V(F(w)) = V(w)` there
  have hconst : ∀ w ∈ limitSet F z, V w = ‖(q₀ : Plane)‖ ^ 2 := fun w hw => by
    rw [← V_eq]
    exact tendsto_nhds_unique (tendsto_value V_continuous V_le hw)
      (tendsto_value V_continuous V_le hq₀')
  have haxes : ∀ w ∈ limitSet F z, w 0 * w 1 = 0 := fun w hw =>
    (V_eq_iff w).1 ((hconst _ (map_mem_limitSet F_continuous hw)).trans (hconst w hw).symm)
  have hsub : limitSet F z ⊆ {!₂[‖(q₀ : Plane)‖, 0], !₂[-‖(q₀ : Plane)‖, 0],
      !₂[0, ‖(q₀ : Plane)‖], !₂[0, -‖(q₀ : Plane)‖]} := by
    intro w hw
    have hV := hconst w hw
    generalize ‖(q₀ : Plane)‖ = ϱ at hV
    simp only [mem_insert_iff, mem_singleton_iff]
    unfold V at hV
    rcases mul_eq_zero.1 (haxes w hw) with h | h
    · rw [h] at hV
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show w 1 ^ 2 = ϱ ^ 2 by linarith) with h' | h'
      · exact .inr (.inr (.inl (plane_ext (by simp [h]) (by simp [h']))))
      · exact .inr (.inr (.inr (plane_ext (by simp [h]) (by simp [h']))))
    · rw [h] at hV
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show w 0 ^ 2 = ϱ ^ 2 by linarith) with h' | h'
      · exact .inl (plane_ext (by simp [h']) (by simp [h]))
      · exact .inr (.inl (plane_ext (by simp [h']) (by simp [h])))
  refine ⟨‖(q₀ : Plane)‖, norm_nonneg _, hsub, ?_⟩
  -- Step 4
  have hfin : (limitSet F z).Finite := (by simp : Set.Finite _).subset hsub
  have hfinG : (limitSet G z').Finite :=
    Set.Finite.of_finite_image (f := Subtype.val)
      (hfin.subset (by rintro _ ⟨w, hw, rfl⟩; exact (hlim _).2 ⟨w.2, hw⟩))
      Subtype.val_injective.injOn
  obtain ⟨-, -, ⟨q, hq, hfollow⟩, -⟩ := finite_limit_set hG z' hfinG
  have hq' : (q : Plane) ∈ limitSet F z := (hlim _).2 ⟨q.2, hq⟩
  refine ⟨q, hq', haxes _ hq', ?_⟩
  simpa only [Subtype.dist_eq, hiter, dist_eq_norm] using hfollow

/-- Certifies `x.top.fixed.two-that-swap.solution`: (a) the origin is a stable fixed point of `F`;
(b) it is not attracting; (c) for every `z` there is `q` with `F²(q) = q` and
`|Fⁿ(z) - Fⁿ(q)| → 0`, and `q` is the origin or lies on a cycle with exactly two points. -/
theorem two_that_swap :
    (F 0 = 0 ∧ Stable F 0) ∧ ¬ Attracting F 0 ∧
    ∀ z : Plane, ∃ q : Plane, F (F q) = q ∧
      Tendsto (fun n : ℕ => ‖F^[n] z - F^[n] q‖) atTop (𝓝 0) ∧ (q = 0 ∨ F q ≠ q) := by
  refine ⟨⟨F_origin, stable⟩, not_attracting, fun z => ?_⟩
  obtain ⟨-, -, -, q, -, hax, hq⟩ := follows z
  exact ⟨q, twice hax, hq, or_iff_not_imp_left.2 (swap hax)⟩

/-- The remark, first case: on the diagonal every orbit tends to the origin. -/
theorem remark_diagonal (z : Plane) (hz : z 0 = z 1) :
    Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝 0) := by
  have hdiag : ∀ n : ℕ, (F^[n] z) 0 = (F^[n] z) 1 := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih => rw [iterate_succ_apply', F_zero, F_one, ih]
  obtain ⟨-, -, -, q, hqω, hax, hq⟩ := follows z
  obtain ⟨φ, -, hφ⟩ := mem_limitSet_iff_seq.1 hqω
  have hcl : IsClosed {w : Plane | w 0 = w 1} := isClosed_eq (by fun_prop) (by fun_prop)
  have hqd : q 0 = q 1 := hcl.mem_of_tendsto hφ (Eventually.of_forall fun k => hdiag _)
  have hq0 : q = 0 := by
    rw [← hqd, mul_self_eq_zero] at hax
    exact plane_ext (by simp [hax]) (by simp [← hqd, hax])
  subst hq0
  simp only [iterate_fixed F_origin, sub_zero] at hq
  exact tendsto_zero_iff_norm_tendsto_zero.2 hq

/-- Two steps keep the region `x ≤ 2`, `0 ≤ y ≤ 1/4`, `x - 5y/2 ≥ 5/4`. -/
lemma region {z : Plane} (h : z 0 ≤ 2 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1 / 4 ∧ 5 / 4 ≤ z 0 - 5 / 2 * z 1) :
    F (F z) 0 ≤ 2 ∧ 0 ≤ F (F z) 1 ∧ F (F z) 1 ≤ 1 / 4 ∧
      5 / 4 ≤ F (F z) 0 - 5 / 2 * F (F z) 1 := by
  obtain ⟨hx2, hy0, hy4, hW⟩ := h
  simp only [F_zero, F_one]
  generalize z 0 = x at *
  generalize z 1 = y at *
  have hx1 : 1 ≤ x := by linarith
  -- the second coordinate is at least halved
  have hs0 : 0 ≤ y / (1 + x ^ 2) := by positivity
  have hs : y / (1 + x ^ 2) ≤ y / 2 :=
    div_le_div_of_nonneg_left hy0 two_pos (by nlinarith)
  generalize y / (1 + x ^ 2) = s at *
  have hr0 : 0 ≤ x / (1 + y ^ 2) := by positivity
  have hrx : x / (1 + y ^ 2) ≤ x := div_le_self (by linarith) (by nlinarith)
  have hr : x - x * y ^ 2 ≤ x / (1 + y ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sq_nonneg (y ^ 2))]
  generalize x / (1 + y ^ 2) = r at *
  have h1 : r / (1 + s ^ 2) ≤ r := div_le_self hr0 (by nlinarith)
  have h2 : r - r * s ^ 2 ≤ r / (1 + s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr0 (sq_nonneg (s ^ 2))]
  have h3 : s / (1 + r ^ 2) ≤ s := div_le_self hs0 (by nlinarith)
  have h4 : 0 ≤ s / (1 + r ^ 2) := by positivity
  -- the losses `x y²` and `r s²` of the first coordinate
  have h5 : x * y ^ 2 ≤ 1 / 2 * y := by nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy4), sq_nonneg y]
  have h6 : r * s ^ 2 ≤ 1 / 8 * y := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs), sq_nonneg s]
  exact ⟨by linarith, h4, by linarith, by linarith⟩

/-- The remark, second case: `(2, 1/4)` is not on the axes, and its orbit approaches a cycle with
exactly two points. -/
theorem remark_cycle : ∃ z : Plane, z 0 * z 1 ≠ 0 ∧ ∃ q : Plane, F (F q) = q ∧ F q ≠ q ∧
    Tendsto (fun n : ℕ => ‖F^[n] z - F^[n] q‖) atTop (𝓝 0) := by
  refine ⟨!₂[2, 1 / 4], by simp, ?_⟩
  generalize hz : (!₂[2, 1 / 4] : Plane) = z
  have hreg : ∀ n : ℕ, (F^[2 * n] z) 0 ≤ 2 ∧ 0 ≤ (F^[2 * n] z) 1 ∧ (F^[2 * n] z) 1 ≤ 1 / 4 ∧
      5 / 4 ≤ (F^[2 * n] z) 0 - 5 / 2 * (F^[2 * n] z) 1 := fun n => by
    induction n with
    | zero => rw [← hz]; norm_num
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply']
      exact region ih
  obtain ⟨-, -, -, q, -, hax, hq⟩ := follows z
  refine ⟨q, twice hax, swap hax ?_, hq⟩
  rintro rfl
  simp only [iterate_fixed F_origin, sub_zero] at hq
  have h1 := (tendsto_zero_iff_norm_tendsto_zero.2 hq).comp tendsto_even
  have h2 : Tendsto (fun n : ℕ => (F^[2 * n] z) 0) atTop (𝓝 ((0 : Plane) 0)) :=
    ((by fun_prop : Continuous fun w : Plane => w 0).tendsto 0).comp h1
  have h3 := ge_of_tendsto' h2 fun n => (by linarith [hreg n] : (5 / 4 : ℝ) ≤ (F^[2 * n] z) 0)
  norm_num at h3

end

end Arche.Lessons.Next.N14Fixed.TwoThatSwap
