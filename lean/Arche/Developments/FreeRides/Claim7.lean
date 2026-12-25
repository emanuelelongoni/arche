import Arche.Lessons.First.W5Operators.FarFromZero

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.operators.quotient.free-rides`, the problem "What remains
of a list". The proofs are those of the atom `x.ana.operators.far-from-zero`, which the page links.

The entries are numbered from 0, so the entry `x n` is the `x_{n+1}` of the page, and
`⨆ n, |x (N + n)|` is its `s_N`, the least upper bound of `|x_{N+1}|, |x_{N+2}|, …`
-/

open Filter Topology
open Arche.Lessons.First.W5Operators
open NullSequences (Bdd c0 cut)
open Arche.Lessons.First.W5Operators.Quotient (Q q len_q)
open FarFromZero (c c0' lim limsupAbs)

/-- The claim `m7`. -/
theorem certificate :
    -- the bounded lists with their length, the null sequences `c0`, the convergent sequences `c`
    ((∀ x : Bdd ℝ, ‖x‖ = ⨆ n, |x n|) ∧
      (∀ x : Bdd ℝ, x ∈ c0 ℝ ↔ Tendsto (fun n => x n) atTop (𝓝 0)) ∧
      ∀ x : Bdd ℝ, x ∈ c ↔ ∃ a, Tendsto (fun n => x n) atTop (𝓝 a)) ∧
    (∀ x : Bdd ℝ, Antitone (fun N => ⨆ n, |x (N + n)|) ∧ ∃ L : ℝ, 0 ≤ L ∧
      -- the numbers `s_N` converge to `L`
      Tendsto (fun N => ⨆ n, |x (N + n)|) atTop (𝓝 L) ∧
      -- the distance of `x` from the null sequences is `L`
      ⨅ u : c0 ℝ, ‖x - u‖ = L ∧
      -- and it is reached
      (∃ u ∈ c0 ℝ, ‖x - u‖ = L) ∧
      -- if `x` converges to `a`, then `L = |a|`
      ∀ a : ℝ, Tendsto (fun n => x n) atTop (𝓝 a) → L = |a|) ∧
    -- the limit is a linear map on the convergent sequences, onto, with the kernel `c0`
    (∃ l : c →ₗ[ℝ] ℝ, (∀ x : c, Tendsto (fun n => x.1 n) atTop (𝓝 (l x))) ∧
      Function.Surjective l ∧ ∀ x : c, x ∈ LinearMap.ker l ↔ x.1 ∈ c0 ℝ) ∧
    -- so the quotient is the real line, with its length
    ∃ Φ : Q c0' ≃ₗ[ℝ] ℝ, (∀ x : c, Tendsto (fun n => x.1 n) atTop (𝓝 (Φ (q c0' x)))) ∧
      ∀ x : c, |Φ (q c0' x)| = ⨅ u : c0', ‖x - u‖ := by
  refine ⟨⟨fun x => lp.norm_eq_ciSup x, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, fun x => ?_,
    ⟨lim, FarFromZero.lim_spec, FarFromZero.lim_surjective, fun x => ?_⟩, FarFromZero.limIso,
    fun x => ?_, fun x => ?_⟩
  · refine ⟨FarFromZero.tailSup_antitone x, limsupAbs x, FarFromZero.limsupAbs_nonneg x,
      FarFromZero.tendsto_limsupAbs x, ?_, ⟨_, FarFromZero.sub_shaved_mem x, ?_⟩,
      fun a => FarFromZero.limsupAbs_of_tendsto⟩
    · rw [← len_q]; exact FarFromZero.norm_class x
    · rw [FarFromZero.attained, FarFromZero.norm_class]
  · rw [FarFromZero.ker_lim]; rfl
  · rw [FarFromZero.limIso_q]; exact FarFromZero.lim_spec x
  · rw [← len_q, ← Real.norm_eq_abs]; exact FarFromZero.norm_limIso _

end Arche.Developments.FreeRides.Claim7
