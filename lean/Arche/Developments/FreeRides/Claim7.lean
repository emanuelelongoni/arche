import Arche.Lessons.First.W5Operators.FarFromZero

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.operators.quotient.free-rides`, the problem "What remains
of a list", and for what the section "When the beginning does not matter" says about the length of a
class: it is the greatest height to which the sizes come back again and again. The proofs are those of the atom `x.ana.operators.far-from-zero`, which the page links.

The entries are numbered from 0, so the entry `x n` is the `x_{n+1}` of the page, and
`⨆ n, |x (N + n)|` is its `s_N`, the least upper bound of `|x_{N+1}|, |x_{N+2}|, …`
-/

open Filter Topology
open Arche.Lessons.First.W5Operators
open NullSequences (Bdd c0 cut)
open Arche.Lessons.First.W5Operators.Quotient (Q q len_q)
open FarFromZero (c c0' lim limsupAbs)

/-- Again and again the sizes `|x n|` are above `L - ε`, for otherwise some `s_N` would be at most
`L - ε`. -/
theorem often_above (x : Bdd ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n in atTop, limsupAbs x - ε < |x n| := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have low : NullSequences.tailSup x N ≤ limsupAbs x - ε :=
    ciSup_le fun n => not_lt.1 (hN (N + n) (N.le_add_right n))
  linarith [FarFromZero.limsupAbs_le x N]

/-- From some place on the sizes `|x n|` are below `L + ε`, because some `s_N` is. -/
theorem finally_below (x : Bdd ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, |x n| < limsupAbs x + ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((FarFromZero.tendsto_limsupAbs x).eventually
    (gt_mem_nhds (lt_add_of_pos_right (limsupAbs x) hε)))
  exact eventually_atTop.2 ⟨N, fun n hn => (NullSequences.le_tailSup x hn).trans_lt (hN N le_rfl)⟩

/-- The claim `m7`. -/
theorem certificate :
    -- the bounded lists with their length, the null sequences `c0`, the convergent sequences `c`
    ((∀ x : Bdd ℝ, ‖x‖ = ⨆ n, |x n|) ∧
      (∀ x : Bdd ℝ, x ∈ c0 ℝ ↔ Tendsto (fun n => x n) atTop (𝓝 0)) ∧
      ∀ x : Bdd ℝ, x ∈ c ↔ ∃ a, Tendsto (fun n => x n) atTop (𝓝 a)) ∧
    -- every bounded list is in the space, and every convergent list is a member of `c`
    ((∀ u : ℕ → ℝ, (∃ C, ∀ n, |u n| ≤ C) ↔ ∃ x : Bdd ℝ, ∀ n, x n = u n) ∧
      ∀ u : ℕ → ℝ, (∃ a, Tendsto u atTop (𝓝 a)) ↔ ∃ x ∈ c, ∀ n, x n = u n) ∧
    (∀ x : Bdd ℝ, Antitone (fun N => ⨆ n, |x (N + n)|) ∧ ∃ L : ℝ, 0 ≤ L ∧
      -- the numbers `s_N` converge to `L`
      Tendsto (fun N => ⨆ n, |x (N + n)|) atTop (𝓝 L) ∧
      -- the distance of `x` from the null sequences is `L`
      ⨅ u : c0 ℝ, ‖x - u‖ = L ∧
      -- and it is reached
      (∃ u ∈ c0 ℝ, ‖x - u‖ = L) ∧
      -- infinitely many `|x n|` are above `L - ε`, and from some place on all are below `L + ε`
      (∀ ε > 0, {n | L - ε < |x n|}.Infinite ∧ ∃ N, ∀ n ≥ N, |x n| < L + ε) ∧
      -- so `L` is the greatest height to which they come back again and again, as closely as one likes
      IsGreatest {t : ℝ | ∀ ε > 0, {n | |(|x n| - t)| < ε}.Infinite} L ∧
      -- if `x` converges to `a`, then `L = |a|`
      ∀ a : ℝ, Tendsto (fun n => x n) atTop (𝓝 a) → L = |a|) ∧
    -- the limit is a linear map on the convergent sequences, onto, with the kernel `c0`
    (∃ l : c →ₗ[ℝ] ℝ, (∀ x : c, Tendsto (fun n => x.1 n) atTop (𝓝 (l x))) ∧
      Function.Surjective l ∧ ∀ x : c, x ∈ LinearMap.ker l ↔ x.1 ∈ c0 ℝ) ∧
    -- so the quotient is the real line, with its length
    ∃ Φ : Q c0' ≃ₗ[ℝ] ℝ, (∀ x : c, Tendsto (fun n => x.1 n) atTop (𝓝 (Φ (q c0' x)))) ∧
      ∀ x : c, |Φ (q c0' x)| = ⨅ u : c0', ‖x - u‖ := by
  have bounded (u : ℕ → ℝ) : (∃ C, ∀ n, |u n| ≤ C) ↔ ∃ x : Bdd ℝ, ∀ n, x n = u n :=
    ⟨fun ⟨C, hC⟩ => ⟨⟨u, memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩, fun _ => rfl⟩,
      fun ⟨x, hx⟩ => ⟨‖x‖, fun n => hx n ▸ NullSequences.apply_le x n⟩⟩
  refine ⟨⟨fun x => lp.norm_eq_ciSup x, fun _ => Iff.rfl, fun _ => Iff.rfl⟩, ⟨bounded, fun u => ?_⟩,
    fun x => ?_, ⟨lim, FarFromZero.lim_spec, FarFromZero.lim_surjective, fun x => ?_⟩, FarFromZero.limIso,
    fun x => ?_, fun x => ?_⟩
  · constructor
    · rintro ⟨a, ha⟩
      obtain ⟨C, hC⟩ := ha.abs.bddAbove_range
      obtain ⟨x, hx⟩ := (bounded u).1 ⟨C, fun n => hC ⟨n, rfl⟩⟩
      exact ⟨x, ⟨a, ha.congr fun n => (hx n).symm⟩, hx⟩
    · rintro ⟨x, ⟨a, ha⟩, hx⟩
      exact ⟨a, ha.congr hx⟩
  · refine ⟨FarFromZero.tailSup_antitone x, limsupAbs x, FarFromZero.limsupAbs_nonneg x,
      FarFromZero.tendsto_limsupAbs x, ?_, ⟨_, FarFromZero.sub_shaved_mem x, ?_⟩,
      fun ε hε => ⟨Nat.frequently_atTop_iff_infinite.1 (often_above x hε),
        eventually_atTop.1 (finally_below x hε)⟩, ⟨fun ε hε => ?_, fun t ht => ?_⟩,
      fun a => FarFromZero.limsupAbs_of_tendsto⟩
    · rw [← len_q]; exact FarFromZero.norm_class x
    · rw [FarFromZero.attained, FarFromZero.norm_class]
    · refine Nat.frequently_atTop_iff_infinite.1 ?_
      refine ((often_above x hε).and_eventually (finally_below x hε)).mono fun n hn => ?_
      exact abs_sub_lt_iff.2 ⟨by linarith [hn.2], by linarith [hn.1]⟩
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, h1, h2⟩ := ((Nat.frequently_atTop_iff_infinite.2
        (ht (ε / 2) (half_pos hε))).and_eventually (finally_below x (half_pos hε))).exists
      linarith [(abs_lt.1 h1).1]
  · rw [FarFromZero.ker_lim]; rfl
  · rw [FarFromZero.limIso_q]; exact FarFromZero.lim_spec x
  · rw [← len_q, ← Real.norm_eq_abs]; exact FarFromZero.norm_limIso _

end Arche.Developments.FreeRides.Claim7
