import Arche.Developments.DoublingForEver.Claim4
import Arche.Developments.DoublingForEver.Claim5

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim11

open Filter Finset Topology
open Claim6 (partialSum)

/-!
Certificate for the claim `m11` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"To the other side": the table `y n = 2 x n - x (n + 1)` keeps every limit, makes `-1` of the partial sums
of `1 + 2 + 4 + ⋯`, and gives a method in the sense of the claim `m1` (`DoublingForEver.Method`).

The numbers are real or complex (`K` is `ℝ` or `ℂ`). `partialSum a n` is `a_0 + ... + a_n`.
-/

variable {K : Type*} [RCLike K]

/-- What the table makes of a sequence: `y n = 2 x n - x (n + 1)`. -/
def table (x : ℕ → K) (n : ℕ) : K := 2 * x n - x (n + 1)

/-- The table keeps every limit. -/
theorem keeps {x : ℕ → K} {l : K} (h : Tendsto x atTop (𝓝 l)) : Tendsto (table x) atTop (𝓝 l) := by
  have := (h.const_mul 2).sub ((tendsto_add_atTop_iff_nat 1).2 h)
  rwa [two_mul, add_sub_cancel_right] at this

/-- With the first term `a 0` put in front, everything moves by one place and grows by `a 0`. -/
theorem table_shift (a : ℕ → K) (n : ℕ) :
    table (partialSum a) (n + 1) = a 0 + table (partialSum (shift a)) n := by
  rw [table, table, Claim5.partialSum_shift, Claim5.partialSum_shift]
  ring

/-- The rule "the number of a series is the limit of `2 s_n - s_(n+1)`" as a method. -/
noncomputable def method : Method K :=
  Claim5.ofRelation (fun a s => Tendsto (table (partialSum a)) atTop (𝓝 s))
    (fun _ _ _ => tendsto_nhds_unique)
    (tendsto_const_nhds.congr fun n => by simp [table, partialSum])
    (fun a b s t ha hb => (ha.add hb).congr fun n => by
      simp only [table, Claim5.partialSum_add]; ring)
    (fun c a s h => (h.const_mul c).congr fun n => by
      simp only [table, Claim5.partialSum_smul]; ring)
    (fun a s => by
      rw [← tendsto_add_atTop_iff_nat 1]
      simp only [table_shift]
      exact tendsto_const_add_iff (a 0))

/-- The claim `m11`. -/
theorem certificate (K : Type*) [RCLike K] :
    -- the table keeps every limit
    (∀ (x : ℕ → K) (l : K), Tendsto x atTop (𝓝 l) →
      Tendsto (fun n => 2 * x n - x (n + 1)) atTop (𝓝 l)) ∧
    -- it has the three properties of the theorem on tables: fading places, sums `1`, sizes with the sum `3`
    (∃ w : ℕ → ℕ → K, (∀ (x : ℕ → K) n, HasSum (fun k => w n k * x k) (2 * x n - x (n + 1))) ∧
      (∀ k, Tendsto (fun n => w n k) atTop (𝓝 0)) ∧
      ∀ n, HasSum (w n) 1 ∧ HasSum (fun k => ‖w n k‖) 3) ∧
    -- `2 ^ (n + 1) - 1` are the partial sums of `1 + 2 + 4 + ⋯`, and the table makes `-1` of them
    (∀ n : ℕ, partialSum (fun k => (2 : K) ^ k) n = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 2 * ((2 : K) ^ (n + 1) - 1) - (2 ^ (n + 1 + 1) - 1) = -1) ∧
    -- the rule "the limit of `2 s_n - s_(n+1)`" is a method; it gives `-1` to `1 + 2 + 4 + ⋯`, and to
    -- every series that has a value this value
    ∃ T : Method K,
      (∀ (a : ℕ → K) (s : K), T.Gives a s ↔
        Tendsto (fun n => 2 * partialSum a n - partialSum a (n + 1)) atTop (𝓝 s)) ∧
      T.Gives (fun n => 2 ^ n) (-1) ∧
      ∀ (a : ℕ → K) (s : K), Tendsto (partialSum a) atTop (𝓝 s) → T.Gives a s := by
  have sums : ∀ n : ℕ, partialSum (fun k => (2 : K) ^ k) n = 2 ^ (n + 1) - 1 := fun n => by
    induction n with
    | zero => norm_num [partialSum]
    | succ n ih => rw [partialSum, sum_range_succ, ← partialSum, ih]; ring
  have minus : ∀ n : ℕ, 2 * ((2 : K) ^ (n + 1) - 1) - (2 ^ (n + 1 + 1) - 1) = -1 := fun n => by ring
  have gives : ∀ (a : ℕ → K) (s : K), (method (K := K)).Gives a s ↔
      Tendsto (table (partialSum a)) atTop (𝓝 s) := fun a s => Claim5.ofRelation_gives a s
  refine ⟨fun x l h => keeps h, ⟨Claim4.pair (fun _ => 2) (fun _ => -1), fun x n => ?_,
    Claim4.pair_fades _ _, fun n => ⟨?_, ?_⟩⟩, sums, minus, method, gives, (gives _ _).2 ?_,
    fun a s h => (gives a s).2 (keeps h)⟩
  · convert Claim4.pair_hasSum _ _ x n using 1; ring
  · convert Claim4.pair_sum _ _ n using 1; norm_num
  · convert Claim4.pair_sizes _ _ n using 1; norm_num
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [table, sums, sums, minus]

end Arche.Developments.DoublingForEver.Claim11
