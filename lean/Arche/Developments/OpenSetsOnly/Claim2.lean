import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.OpenSetsOnly.Claim2

/-!
Certificate for the claim `m2` of `dev.top.limits.continuity.open-sets-only`, stated in
the sections "What arriving asks", "Continuity without epsilon" and "What do we have to keep?".

A metric space is a type `X` with a function `d` that satisfies the axioms `IsMetric d`.
-/

/-- The axioms of a distance: `d x y ≥ 0`, it is 0 exactly when `x = y`, it is symmetric, and the
triangle inequality holds. -/
structure IsMetric {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ d x z + d z y

/-- The ball `B(p, r)`: all points `x` with `d x p < r`. -/
def ball {X : Type*} (d : X → X → ℝ) (p : X) (r : ℝ) : Set X := {x | d x p < r}

/-- A set is open for `d` if it contains with each of its points a ball around it. -/
def IsOpenFor {X : Type*} (d : X → X → ℝ) (U : Set X) : Prop :=
  ∀ p ∈ U, ∃ r > 0, ball d p r ⊆ U

/-- `x` converges to `p` for `d`: each ball around `p` contains all terms from some place on. -/
def ConvergesFor {X : Type*} (d : X → X → ℝ) (x : ℕ → X) (p : X) : Prop :=
  ∀ r > 0, ∃ N, ∀ n ≥ N, x n ∈ ball d p r

/-- `f` is continuous at every point, in the sense of epsilon and delta. -/
def ContinuousFor {X Y : Type*} (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ p, ∀ ε > 0, ∃ δ > 0, ∀ x, d x p < δ → e (f x) (f p) < ε

section
variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}

theorem centre_mem (hd : IsMetric d) (p : X) {r : ℝ} (hr : 0 < r) : p ∈ ball d p r := by
  change d p p < r
  rwa [(hd.eq_zero p p).2 rfl]

theorem ball_open (hd : IsMetric d) (p : X) (r : ℝ) : IsOpenFor d (ball d p r) := by
  intro q hq
  have hq' : d q p < r := hq
  refine ⟨r - d q p, by linarith, fun x hx => ?_⟩
  have hx' : d x q < r - d q p := hx
  change d x p < r
  linarith [hd.triangle x p q]

theorem finite_inter {F : Set (Set X)} (hF : F.Finite) :
    (∀ U ∈ F, IsOpenFor d U) → IsOpenFor d (⋂₀ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact fun _ p _ => ⟨1, one_pos, fun x _ => by simp⟩
  | insert _ _ ih =>
    intro h p hp
    rw [Set.sInter_insert] at hp ⊢
    obtain ⟨r, hr, h1⟩ := h _ (Set.mem_insert _ _) p hp.1
    obtain ⟨s, hs, h2⟩ := ih (fun U hU => h U (Set.mem_insert_of_mem _ hU)) p hp.2
    exact ⟨min r s, lt_min hr hs, fun x hx =>
      ⟨h1 (lt_of_lt_of_le hx (min_le_left r s)), h2 (lt_of_lt_of_le hx (min_le_right r s))⟩⟩

end

/-- The claim `m2`. -/
theorem certificate :
    -- in every metric space `X`:
    (∀ (X : Type*) (d : X → X → ℝ), IsMetric d →
      -- every ball is open
      (∀ p, ∀ r > 0, IsOpenFor d (ball d p r)) ∧
      -- a sequence converges to `p` iff every open set that contains `p` contains all terms from
      -- some place on
      (∀ (x : ℕ → X) (p : X), ConvergesFor d x p ↔
        ∀ U, IsOpenFor d U → p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U) ∧
      -- the empty set and the whole space are open
      IsOpenFor d ∅ ∧ IsOpenFor d Set.univ ∧
      -- all unions of open sets are open
      (∀ F : Set (Set X), (∀ U ∈ F, IsOpenFor d U) → IsOpenFor d (⋃₀ F)) ∧
      -- all finite intersections of open sets are open
      (∀ F : Set (Set X), F.Finite → (∀ U ∈ F, IsOpenFor d U) → IsOpenFor d (⋂₀ F))) ∧
    -- a map between metric spaces is continuous at every point iff the inverse image of every open
    -- set is open
    (∀ (X Y : Type*) (d : X → X → ℝ) (e : Y → Y → ℝ), IsMetric d → IsMetric e →
      ∀ f : X → Y, ContinuousFor d e f ↔ ∀ V, IsOpenFor e V → IsOpenFor d (f ⁻¹' V)) ∧
    -- the real line with its usual distance: the intervals from `-1/n` to `1/n` for `n = 1, 2, ...`
    -- are open, their intersection is `{0}`, and `{0}` is not open
    ((∀ n : ℕ, 1 ≤ n → IsOpenFor (fun x y : ℝ => |x - y|) (Set.Ioo (-1 / (n : ℝ)) (1 / n))) ∧
      {x : ℝ | ∀ n : ℕ, 1 ≤ n → x ∈ Set.Ioo (-1 / (n : ℝ)) (1 / n)} = {0} ∧
      ¬ IsOpenFor (fun x y : ℝ => |x - y|) {0}) := by
  refine ⟨fun X d hd => ⟨fun p r _ => ball_open hd p r, fun x p => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    fun X Y d e hd he f => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h U hU hp
    obtain ⟨r, hr, hs⟩ := hU p hp
    obtain ⟨N, hN⟩ := h r hr
    exact ⟨N, fun n hn => hs (hN n hn)⟩
  · exact fun h r hr => h _ (ball_open hd p r) (centre_mem hd p hr)
  · exact fun p hp => absurd hp (Set.notMem_empty p)
  · exact fun p _ => ⟨1, one_pos, Set.subset_univ _⟩
  · rintro F hF p ⟨U, hU, hp⟩
    obtain ⟨r, hr, hs⟩ := hF U hU p hp
    exact ⟨r, hr, fun x hx => ⟨U, hU, hs hx⟩⟩
  · exact fun F hF => finite_inter hF
  · intro h V hV p hp
    obtain ⟨ε, hε, hs⟩ := hV (f p) hp
    obtain ⟨δ, hδ, hf⟩ := h p ε hε
    exact ⟨δ, hδ, fun x hx => hs (hf x hx)⟩
  · intro h p ε hε
    obtain ⟨δ, hδ, hs⟩ := h _ (ball_open he (f p) ε) p (centre_mem he (f p) hε)
    exact ⟨δ, hδ, fun x hx => hs hx⟩
  · rintro n - p ⟨h1, h2⟩
    refine ⟨min (p - -1 / (n : ℝ)) (1 / n - p), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
    have hx' : |x - p| < min (p - -1 / (n : ℝ)) (1 / n - p) := hx
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hx'
    constructor
    · linarith [(abs_lt.1 h3).1]
    · linarith [(abs_lt.1 h4).2]
  · ext x
    constructor
    · intro h
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      obtain ⟨h1, h2⟩ := h (n + 1) (by omega)
      push_cast at h1 h2
      rw [neg_div] at h1
      exact lt_asymm hn (abs_lt.2 ⟨h1, h2⟩)
    · rintro rfl n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have h : (0 : ℝ) < 1 / n := by positivity
      exact ⟨by rw [neg_div]; linarith, h⟩
  · intro h
    obtain ⟨r, hr, hs⟩ := h 0 rfl
    have : r / 2 ∈ ({0} : Set ℝ) := hs (by
      change |r / 2 - 0| < r
      rw [sub_zero, abs_of_pos (by positivity)]
      linarith)
    have : r / 2 = 0 := this
    linarith

end Arche.Developments.OpenSetsOnly.Claim2
