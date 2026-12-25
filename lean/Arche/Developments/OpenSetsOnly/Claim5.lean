import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.OpenSetsOnly.Claim5

/-!
Certificate for the claim `m5` of `dev.top.limits.continuity.open-sets-only`, stated in
the problems "A clerk who never lies" and "How many limits?".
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

/-- A family `O` of subsets of `X` is a topology: the empty set and `X` belong to it, and so do all
unions and all finite intersections of its members. -/
structure IsTopology {X : Type*} (O : Set (Set X)) : Prop where
  empty : ∅ ∈ O
  whole : Set.univ ∈ O
  union : ∀ F : Set (Set X), F ⊆ O → ⋃₀ F ∈ O
  inter : ∀ F : Set (Set X), F.Finite → F ⊆ O → ⋂₀ F ∈ O

/-- `x` converges to `p` for the family `O` of open sets: every open set that contains `p` contains
all terms from some place on. -/
def ConvergesIn {X : Type*} (O : Set (Set X)) (x : ℕ → X) (p : X) : Prop :=
  ∀ U ∈ O, p ∈ U → ∃ N, ∀ n ≥ N, x n ∈ U

section
variable {X : Type*} {d : X → X → ℝ}

theorem frac_lt {t r : ℝ} (ht : 0 ≤ t) (hr : r < 1) : t / (1 + t) < r ↔ t < r / (1 - r) := by
  rw [div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem frac_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem clerk_metric (hd : IsMetric d) : IsMetric fun x y => d x y / (1 + d x y) where
  nonneg x y := div_nonneg (hd.nonneg x y) (by linarith [hd.nonneg x y])
  eq_zero x y := by
    have : 1 + d x y ≠ 0 := by linarith [hd.nonneg x y]
    rw [div_eq_zero_iff, or_iff_left this, hd.eq_zero]
  symm x y := by rw [hd.symm]
  triangle x y z := by
    have b := hd.nonneg x z
    have c := hd.nonneg z y
    calc d x y / (1 + d x y)
        ≤ (d x z + d z y) / (1 + (d x z + d z y)) := frac_mono (hd.nonneg x y) (hd.triangle x y z)
      _ = d x z / (1 + (d x z + d z y)) + d z y / (1 + (d x z + d z y)) := add_div _ _ _
      _ ≤ d x z / (1 + d x z) + d z y / (1 + d z y) :=
        add_le_add (div_le_div_of_nonneg_left b (by linarith) (by linarith))
          (div_le_div_of_nonneg_left c (by linarith) (by linarith))

theorem clerk_ball (hd : IsMetric d) (p : X) {r : ℝ} (hr : r < 1) :
    ball (fun x y => d x y / (1 + d x y)) p r = ball d p (r / (1 - r)) :=
  Set.ext fun x => frac_lt (hd.nonneg x p) hr

theorem clerk_open (hd : IsMetric d) (U : Set X) :
    IsOpenFor (fun x y => d x y / (1 + d x y)) U ↔ IsOpenFor d U := by
  constructor
  · intro h p hp
    obtain ⟨r, hr, H⟩ := h p hp
    -- a radius below 1
    have pos : 0 < min r (1 / 2) := by positivity
    have lt : min r (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨min r (1 / 2) / (1 - min r (1 / 2)), div_pos pos (by linarith), ?_⟩
    rw [← clerk_ball hd p lt]
    exact fun x hx => H (show d x p / (1 + d x p) < r from lt_of_lt_of_le hx (min_le_left _ _))
  · intro h p hp
    obtain ⟨t, ht, H⟩ := h p hp
    have lt : t / (1 + t) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨t / (1 + t), by positivity, ?_⟩
    rw [clerk_ball hd p lt]
    have e : t / (1 + t) / (1 - t / (1 + t)) = t := by
      have : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
      rw [this]
      field_simp
    rwa [e]

theorem cofinite_topology (X : Type*) : IsTopology {U : Set X | U = ∅ ∨ Uᶜ.Finite} where
  empty := Or.inl rfl
  whole := Or.inr (by simp)
  union F hF := by
    by_cases h : ∃ U ∈ F, Uᶜ.Finite
    · obtain ⟨U, hU, hf⟩ := h
      exact Or.inr (hf.subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hU)))
    · refine Or.inl (Set.sUnion_eq_empty.2 fun U hU => ?_)
      exact (hF hU).resolve_right fun hf => h ⟨U, hU, hf⟩
  inter F fin hF := by
    by_cases h : ∅ ∈ F
    · exact Or.inl (Set.subset_empty_iff.1 (Set.sInter_subset_of_mem h))
    · refine Or.inr ?_
      rw [Set.compl_sInter]
      refine (fin.image _).sUnion ?_
      rintro _ ⟨U, hU, rfl⟩
      exact (hF hU).resolve_left fun e => h (e ▸ hU)

end

/-- The claim `m5`. -/
theorem certificate :
    -- for every metric `d`:
    (∀ (X : Type*) (d : X → X → ℝ), IsMetric d →
      -- `d / (1 + d)` is a metric
      IsMetric (fun x y => d x y / (1 + d x y)) ∧
      -- with the same open sets
      (∀ U : Set X, IsOpenFor (fun x y => d x y / (1 + d x y)) U ↔ IsOpenFor d U) ∧
      -- and for `0 < r < 1` its ball of radius `r` is the ball of radius `r / (1 - r)` for `d`
      (∀ (p : X) (r : ℝ), 0 < r → r < 1 →
        ball (fun x y => d x y / (1 + d x y)) p r = ball d p (r / (1 - r)))) ∧
    -- if any two different points of a topological space lie in disjoint open sets, a sequence
    -- converges to at most one point
    (∀ (X : Type*) (O : Set (Set X)), IsTopology O →
      (∀ p q : X, p ≠ q → ∃ U ∈ O, ∃ V ∈ O, p ∈ U ∧ q ∈ V ∧ U ∩ V = ∅) →
      ∀ (x : ℕ → X) (p q : X), ConvergesIn O x p → ConvergesIn O x q → p = q) ∧
    -- on an infinite set the empty set and the sets with finite complement form a topology, and
    -- there a sequence of points that are all different converges to every point
    (∀ X : Type*, Infinite X →
      IsTopology {U : Set X | U = ∅ ∨ Uᶜ.Finite} ∧
      ∀ x : ℕ → X, (∀ m n, m ≠ n → x m ≠ x n) →
        ∀ p : X, ConvergesIn {U : Set X | U = ∅ ∨ Uᶜ.Finite} x p) := by
  refine ⟨fun X d hd => ⟨clerk_metric hd, clerk_open hd, fun p r _ hr => clerk_ball hd p hr⟩,
    fun X O _ sep x p q hp hq => ?_, fun X _ => ⟨cofinite_topology X, fun x hx p U hU hp => ?_⟩⟩
  · by_contra hne
    obtain ⟨U, hU, V, hV, pU, qV, dis⟩ := sep p q hne
    obtain ⟨N, hN⟩ := hp U hU pU
    obtain ⟨M, hM⟩ := hq V hV qV
    have : x (max N M) ∈ U ∩ V := ⟨hN _ (le_max_left N M), hM _ (le_max_right N M)⟩
    rw [dis] at this
    exact this
  · have fin : Uᶜ.Finite := hU.resolve_left fun e => by rw [e] at hp; exact hp
    -- only finitely many indices `n` have `x n` outside `U`
    have inj : Function.Injective x := fun m n e => by_contra fun hne => hx m n hne e
    obtain ⟨B, hB⟩ := (fin.preimage inj.injOn).bddAbove
    refine ⟨B + 1, fun n hn => by_contra fun hout => ?_⟩
    have : n ≤ B := hB hout
    omega

end Arche.Developments.OpenSetsOnly.Claim5
