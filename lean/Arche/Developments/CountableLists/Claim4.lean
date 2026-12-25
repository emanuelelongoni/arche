import Arche.Developments.CountableLists.Claim1

set_option autoImplicit false

open Set

namespace Arche.Developments.CountableLists

/-!
Certificate for the claim `m4` of `dev.top.base.construct.countable-lists`, stated in "A list around
one point". The countable local base is a sequence `V 0, V 1, ...`; members may be repeated, so a
finite local base is included.
-/

/-- The balls `B(p, 1/n)`, `n = 1, 2, 3, ...` -/
def unitBalls {X : Type*} [PseudoMetricSpace X] (p : X) : Set (Set X) :=
  {V | ∃ n : ℕ, 1 ≤ n ∧ V = Metric.ball p (1 / n)}

theorem unitBalls_countable {X : Type*} [PseudoMetricSpace X] (p : X) :
    (unitBalls p).Countable :=
  (countable_range fun n : ℕ => Metric.ball p (1 / n)).mono <| by
    rintro _ ⟨n, _, h⟩
    exact ⟨n, h.symm⟩

theorem unitBalls_localBase {X : Type*} [PseudoMetricSpace X] (p : X) :
    IsLocalBase p (unitBalls p) := by
  constructor
  · rintro V ⟨n, hn, rfl⟩
    exact ⟨Metric.isOpen_ball, Metric.mem_ball_self (one_div_pos.2 (by exact_mod_cast hn))⟩
  · intro U hU hp
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU p hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine ⟨_, ⟨n + 1, by omega, rfl⟩, (Metric.ball_subset_ball ?_).trans h⟩
    push_cast
    exact hn.le

theorem dust_localBase (x : Dust) : IsLocalBase x {{x}} :=
  ⟨by rintro V rfl; exact ⟨dust_singleton_open x, rfl⟩,
    fun _ _ hx => ⟨{x}, rfl, singleton_subset_iff.2 hx⟩⟩

namespace Claim4

/-- `x` converges to `p`: every open set that contains `p` contains all terms from some place on. -/
def ConvergesTo {X : Type*} [TopologicalSpace X] (x : ℕ → X) (p : X) : Prop :=
  ∀ U, IsOpen U → p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U

/-- This is the convergence of Mathlib. -/
theorem convergesTo_iff {X : Type*} [TopologicalSpace X] (x : ℕ → X) (p : X) :
    ConvergesTo x p ↔ Filter.Tendsto x Filter.atTop (nhds p) := by
  rw [tendsto_atTop_nhds]
  exact ⟨fun h U hp hU => h U hU hp, fun h U hU hp => h U hp hU⟩

/-- The claim `m4`. -/
theorem certificate :
    -- a countable local base at `p`, and a set `A` that meets every open set that contains `p`:
    (∀ (X : Type*) [TopologicalSpace X] (p : X) (V : ℕ → Set X), IsLocalBase p (range V) →
      ∀ A : Set X, (∀ U, IsOpen U → p ∈ U → (A ∩ U).Nonempty) →
      -- if `x n` lies in `A` and in all `V k` up to `V n`, the sequence converges to `p`
      (∀ x : ℕ → X, (∀ n, x n ∈ A ∧ ∀ k ≤ n, x n ∈ V k) → ConvergesTo x p) ∧
      -- and there is such a sequence
      ∃ x : ℕ → X, ∀ n, x n ∈ A ∧ ∀ k ≤ n, x n ∈ V k) ∧
    -- in a space with a distance the balls `B(p, 1/n)` are a countable local base at `p`
    (∀ (X : Type*) [MetricSpace X] (p : X), (unitBalls p).Countable ∧
      IsLocalBase p (unitBalls p)) ∧
    -- the members of a countable base that contain `p` are a countable local base at `p`
    (∀ (X : Type*) [TopologicalSpace X] (B : Set (Set X)), B.Countable → IsBase B → ∀ p : X,
      {V ∈ B | p ∈ V}.Countable ∧ IsLocalBase p {V ∈ B | p ∈ V}) ∧
    -- the dust: `{{x}}` is a local base at `x`, every base contains every `{x}`, and there is no
    -- countable base
    ((∀ x : Dust, IsLocalBase x {{x}}) ∧
      (∀ B : Set (Set Dust), IsBase B → ∀ x : Dust, {x} ∈ B) ∧
      ¬ ∃ B : Set (Set Dust), B.Countable ∧ IsBase B) := by
  refine ⟨fun X _ p V hV A hA => ⟨fun x hx U hU hp => ?_, ?_⟩,
    fun X _ p => ⟨unitBalls_countable p, unitBalls_localBase p⟩,
    fun X _ B hc hB p => ⟨hc.mono fun V hV => hV.1, hB.localBase p⟩,
    dust_localBase, fun B hB => dust_base hB, fun ⟨B, hc, hB⟩ => dust_no_countable_base hB hc⟩
  · obtain ⟨_, ⟨k, rfl⟩, h⟩ := hV.2 U hU hp
    exact ⟨k, fun n hn => h ((hx n).2 k hn)⟩
  · have step (n : ℕ) : ∃ y, y ∈ A ∧ ∀ k ≤ n, y ∈ V k := by
      obtain ⟨y, hyA, hy⟩ := hA (⋂ k ∈ Iic n, V k)
        ((finite_Iic n).isOpen_biInter fun k _ => (hV.1 _ ⟨k, rfl⟩).1)
        (mem_iInter₂.2 fun k _ => (hV.1 _ ⟨k, rfl⟩).2)
      exact ⟨y, hyA, fun k hk => mem_iInter₂.1 hy k hk⟩
    choose x hx using step
    exact ⟨x, hx⟩

end Claim4

end Arche.Developments.CountableLists
