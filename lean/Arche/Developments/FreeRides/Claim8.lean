import Arche.Developments.FreeRides.Claim6
import Arche.Lessons.First.W5Near.NormMetric
import Arche.Lessons.First.W5Operators.NotAttained

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.operators.quotient.free-rides`, the problem "A class
without a shortest vector".

The real null sequences `c0` and the functional `f` are those of the certificate of the atom
`ana.operators.false-attained`. The entries are numbered from 0, so the weight of `x n` is
`1 / 2 ^ (n + 1)`.
-/

open Filter Topology
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.NotAttained
open Claim6 (U)

/-- The sequence `1, 0, 0, …`. -/
noncomputable def e : c0 := ones 1

/-- Ten entries `512/1023`, and then only 0. -/
noncomputable def v : c0 := (512 / 1023 : ℝ) • ones 10

theorem e_apply (n : ℕ) : e n = if n = 0 then 1 else 0 := by
  rw [e, ones_apply]
  simp only [Nat.lt_one_iff]

theorem v_apply (n : ℕ) : v n = if n < 10 then 512 / 1023 else 0 := by
  change (512 / 1023 : ℝ) * ones 10 n = _
  rw [ones_apply, mul_ite, mul_one, mul_zero]

theorem f_ne_zero : f ≠ 0 := Claim6.ne_zero norm_f one_pos

theorem f_e : f e = 1 / 2 := by
  rw [e, f_ones]; norm_num

theorem f_v : f v = 1 / 2 := by
  rw [v, map_smul, f_ones, smul_eq_mul]; norm_num

theorem norm_v : ‖v‖ = 512 / 1023 := by
  refine le_antisymm (norm_le (by norm_num) fun n => ?_) ?_
  · rw [v_apply]
    split_ifs <;> norm_num
  · have := abs_le_norm v 0
    rw [v_apply] at this
    norm_num at this ⊢
    exact this

/-- In a normed space of finite dimension every class has a shortest vector. -/
theorem shortest {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (x : V) : ∃ u ∈ W, ∀ w ∈ W, ‖x - u‖ ≤ ‖x - w‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨u, hu, h⟩ := W.isClosed_of_finiteDimensional.exists_infDist_eq_dist ⟨0, W.zero_mem⟩ x
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← h]
  exact Metric.infDist_le_dist_of_mem hw

/-- The same for every norm on a vector space of finite dimension, given as a function. -/
theorem shortest_of_isNorm {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {N : V → ℝ} (hN : IsNorm ℝ N) (W : Submodule ℝ V) (x : V) :
    ∃ u ∈ W, ∀ w ∈ W, N (x - u) ≤ N (x - w) := by
  let _ : Norm V := ⟨N⟩
  have core : NormedSpace.Core ℝ V :=
    { norm_nonneg := hN.nonneg
      norm_smul := hN.smul
      norm_triangle := hN.add_le
      norm_eq_zero_iff := fun v => ⟨hN.eq_zero v, fun h => h ▸ hN.zero⟩ }
  let _ : NormedAddCommGroup V := .ofCore core
  let _ : NormedSpace ℝ V := .ofCore core
  exact shortest W x

/-- The claim `m8`. -/
theorem certificate :
    -- `c0` consists of all the null sequences, and the length is the largest `|x n|`
    ((∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ↔ ∃ x : c0, ∀ n, x n = u n) ∧
      ∀ x : c0, IsGreatest (Set.range fun n => |x n|) ‖x‖) ∧
    -- `f` is the sum of the `x n / 2 ^ (n + 1)`
    (∀ x : c0, HasSum (fun n : ℕ => x n / 2 ^ (n + 1)) (f x)) ∧
    -- its norm is 1, and it is not reached
    ‖f‖ = 1 ∧ (∀ y : c0, ‖y‖ = 1 → |f y| < 1) ∧
    -- the distance of `1, 0, 0, …` from the kernel is 1/2, and it is not reached
    ((∀ n, e n = if n = 0 then 1 else 0) ∧ (∀ x : c0, x ∈ U f ↔ f x = 0) ∧
      ⨅ u : U f, ‖e - u‖ = 1 / 2 ∧ ¬ ∃ u ∈ U f, ‖e - u‖ = 1 / 2) ∧
    -- a vector of the class that is nearly the shortest
    ((∀ n, v n = if n < 10 then 512 / 1023 else 0) ∧ e - v ∈ U f ∧
      ‖v‖ = 1 / 2 + 1 / 2046 ∧ ‖v‖ < 1 / 2 + 1 / 1000) ∧
    -- in the plane every class has a shortest vector, for every norm and every subspace
    ∀ N : (Fin 2 → ℝ) → ℝ, IsNorm ℝ N → ∀ (W : Submodule ℝ (Fin 2 → ℝ)) (x : Fin 2 → ℝ),
      ∃ u ∈ W, ∀ w ∈ W, N (x - u) ≤ N (x - w) := by
  have dist : ⨅ u : U f, ‖e - u‖ = 1 / 2 := by
    rw [Claim6.distance f_ne_zero, f_e, norm_f]; norm_num
  have lt (y : c0) (hy : ‖y‖ = 1) : |f y| < 1 := abs_f_lt hy.le
  refine ⟨⟨fun u => ⟨fun h => ⟨ofSeq u h, fun _ => rfl⟩, fun ⟨x, hx⟩ =>
    (tendsto_zero x).congr hx⟩, norm_isGreatest⟩, fun x => ?_, norm_f, lt,
    ⟨e_apply, fun _ => Iff.rfl, dist, fun h => ?_⟩, ⟨v_apply, ?_, ?_, ?_⟩, fun _ hN => shortest_of_isNorm hN⟩
  · refine (summable x).hasSum.congr_fun fun n => ?_
    rw [one_div, inv_pow, div_eq_inv_mul]
  · rw [← dist] at h
    obtain ⟨y, hy, hf⟩ := (Claim6.reached f_ne_zero (by rw [f_e]; norm_num)).1 h
    exact (lt y hy).ne (hf.trans norm_f)
  · rw [Claim6.mem_U, map_sub, f_e, f_v, sub_self]
  · rw [norm_v]; norm_num
  · rw [norm_v]; norm_num

end Arche.Developments.FreeRides.Claim8
