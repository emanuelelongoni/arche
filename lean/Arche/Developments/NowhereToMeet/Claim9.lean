import Arche.Drills.Items.NowhereToMeet

set_option autoImplicit false

namespace Arche.Developments.NowhereToMeet.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.near.nested.nowhere-to-meet`, stated in the exercise
"A point inside all fences".

The sets are `A 1, A 2, …`; `A 0` plays no part. The diameter is `Metric.ediam`, which has the value
`⊤` for a set without a bound (`Metric.diam` would give such a set the value `0`).
-/

open Filter Topology Set Bornology

section Conditions

variable {X : Type*} [MetricSpace X]

/-- Each set contains the next one. -/
def Nested (A : ℕ → Set X) : Prop := ∀ n ≥ 1, A (n + 1) ⊆ A n

/-- All sets are closed in the space. -/
def AllClosed (A : ℕ → Set X) : Prop := ∀ n ≥ 1, IsClosed (A n)

/-- None of the sets is empty. -/
def NoneEmpty (A : ℕ → Set X) : Prop := ∀ n ≥ 1, (A n).Nonempty

/-- The diameters go to `0`. -/
def Shrinking (A : ℕ → Set X) : Prop := Tendsto (fun n => Metric.ediam (A n)) atTop (𝓝 0)

/-- Some point lies in all sets. -/
def Meet (A : ℕ → Set X) : Prop := ∃ p, ∀ n ≥ 1, p ∈ A n

/-- If any two points of `A n` have a distance of at most `2/n`, the diameters go to `0`. -/
theorem shrinking_of_le {A : ℕ → Set X}
    (h : ∀ n ≥ 1, ∀ x ∈ A n, ∀ y ∈ A n, dist x y ≤ 2 / n) : Shrinking A := by
  have l : Tendsto (fun n : ℕ => ENNReal.ofReal (2 / n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h n hn x hx y hy)

end Conditions

/-- The fractions `x` with `|x - √2| ≤ 1/n`. -/
def aroundRoot (n : ℕ) : Set ℚ := {x | |(x : ℝ) - √2| ≤ 1 / n}

/-- The single number `n`. -/
def single (n : ℕ) : Set ℝ := {(n : ℝ)}

/-- The numbers strictly between `0` and `1/n`. -/
def openFence (n : ℕ) : Set ℝ := {x | 0 < x ∧ x < 1 / n}

/-- The empty set, for every `n`. -/
def nothing (_ : ℕ) : Set ℝ := ∅

/-- The numbers from `n` on. -/
def fromOn (n : ℕ) : Set ℝ := {x | (n : ℝ) ≤ x}

/-- The claim `m9`. In each of the five examples the condition with `¬` fails, the four others hold,
and no point lies in all sets. -/
theorem certificate :
    -- only the completeness of the space fails
    (¬ CompleteSpace ℚ ∧ Nested aroundRoot ∧ AllClosed aroundRoot ∧ NoneEmpty aroundRoot ∧
      Shrinking aroundRoot ∧ ¬ Meet aroundRoot) ∧
    -- the sets do not lie inside each other
    (CompleteSpace ℝ ∧ ¬ Nested single ∧ AllClosed single ∧ NoneEmpty single ∧
      Shrinking single ∧ ¬ Meet single) ∧
    -- the sets are not closed
    (CompleteSpace ℝ ∧ Nested openFence ∧ ¬ AllClosed openFence ∧ NoneEmpty openFence ∧
      Shrinking openFence ∧ ¬ Meet openFence) ∧
    -- the sets are empty
    (CompleteSpace ℝ ∧ Nested nothing ∧ AllClosed nothing ∧ ¬ NoneEmpty nothing ∧
      Shrinking nothing ∧ ¬ Meet nothing) ∧
    -- the diameters do not go to `0`
    (CompleteSpace ℝ ∧ Nested fromOn ∧ AllClosed fromOn ∧ NoneEmpty fromOn ∧
      ¬ Shrinking fromOn ∧ ¬ Meet fromOn) ∧
    -- in the last example they are infinite: the sets have no bound
    ∀ n, ¬ IsBounded (fromOn n) ∧ Metric.ediam (fromOn n) = ⊤ := by
  obtain ⟨⟨-, noOpen, noRoot, -⟩, -, -, notClosed, -, root, notComplete⟩ :=
    Arche.Drills.Items.NowhereToMeet.who_is_inside
  have pos : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) < n := fun n hn => by exact_mod_cast hn
  have unbounded : ∀ n, ¬ IsBounded (fromOn n) := fun n h =>
    not_bddAbove_Ici (a := (n : ℝ)) h.bddAbove
  have infinite : ∀ n, Metric.ediam (fromOn n) = ⊤ := fun n => by
    by_contra h
    exact unbounded n (Metric.isBounded_iff_ediam_ne_top.2 h)
  refine ⟨⟨notComplete, fun n hn => (root n hn).2.1, fun n hn => (root n hn).2.2.1,
      fun n hn => (root n hn).1, shrinking_of_le fun n hn => (root n hn).2.2.2, noRoot⟩,
    ⟨inferInstance, fun h => ?_, fun n _ => isClosed_singleton, fun n _ => singleton_nonempty _,
      ?_, ?_⟩,
    ⟨inferInstance, fun n hn x hx => ⟨hx.1, hx.2.trans_le ?_⟩, fun h => (notClosed 1 le_rfl).1
      (h 1 le_rfl), fun n hn => ?_, shrinking_of_le fun n hn x hx y hy => ?_, noOpen⟩,
    ⟨inferInstance, fun _ _ => Subset.rfl, fun _ _ => isClosed_empty,
      fun h => not_nonempty_empty (h 1 le_rfl), ?_, fun ⟨_, h⟩ => h 1 le_rfl⟩,
    ⟨inferInstance, fun n _ x hx => ?_, fun n _ => isClosed_Ici, fun n _ => ⟨n, le_refl (n : ℝ)⟩,
      fun h => ?_, ?_⟩, fun n => ⟨unbounded n, infinite n⟩⟩
  · have : ((1 + 1 : ℕ) : ℝ) = (1 : ℕ) := h 1 le_rfl rfl
    norm_num at this
  · simp only [Shrinking, single, Metric.ediam_singleton]
    exact tendsto_const_nhds
  · rintro ⟨p, h⟩
    have h1 : p = (1 : ℕ) := h 1 le_rfl
    have h2 : p = (2 : ℕ) := h 2 one_le_two
    rw [h1] at h2
    norm_num at h2
  · exact one_div_le_one_div_of_le (pos n hn) (by push_cast; linarith)
  · have := one_div_pos.2 (pos n hn)
    exact ⟨1 / n / 2, by linarith, by linarith⟩
  · have := one_div_pos.2 (pos n hn)
    have e : (2 : ℝ) / n = 1 / n + 1 / n := by ring
    rw [Real.dist_eq, abs_le, e]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · simp only [Shrinking, nothing, Metric.ediam_empty]
    exact tendsto_const_nhds
  · have hx' : ((n + 1 : ℕ) : ℝ) ≤ x := hx
    push_cast at hx'
    change (n : ℝ) ≤ x
    linarith
  · simp only [Shrinking, infinite] at h
    exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · rintro ⟨p, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max p 1)
    have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_right p 1).trans_lt hn).le
    exact absurd (h n hn1) (not_le.2 ((le_max_left p 1).trans_lt hn))

end Arche.Developments.NowhereToMeet.Claim9
