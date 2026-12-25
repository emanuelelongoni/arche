import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-! A space whose pieces are single points and that is not their disjoint union. -/

namespace Arche.Lessons.Next.N4Pieces.FalseSum

open Set Topology Filter

/-- The set of `0, 1, 1/2, 1/3, …`. -/
def X : Set ℝ := {x | x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n}

/-- The point `0`. -/
def zero : X := ⟨0, Or.inl rfl⟩

/-- The point `1/(n+1)`. -/
noncomputable def pt (n : ℕ) : X := ⟨1 / ((n + 1 : ℕ) : ℝ), Or.inr ⟨n + 1, by omega, rfl⟩⟩

lemma pt_ne (n : ℕ) : pt n ≠ zero := fun h => by
  have : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 0 := congrArg Subtype.val h
  have h2 : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  exact h2.ne' this

lemma cases_X (x : X) : x = zero ∨ ∃ n, x = pt n := by
  obtain ⟨x, rfl | ⟨n, hn, rfl⟩⟩ := x
  · exact Or.inl rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Or.inr ⟨m, rfl⟩

lemma pt_tendsto : Tendsto pt atTop (𝓝 zero) := by
  rw [tendsto_subtype_rng]
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [pt, zero] using this

lemma X_countable : X.Countable := by
  have : X ⊆ insert 0 (range fun n : ℕ => (1 : ℝ) / n) := by
    rintro x (rfl | ⟨n, -, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩
  exact ((countable_range _).insert _).mono this

/-- Between two points of a countable set lies a number outside. So by the theorem on the subsets of
the line no subset with two different points is connected. -/
lemma single {E : Set ℝ} (hE : E.Countable) {A : Set ℝ} (hA : IsPreconnected A) (hAE : A ⊆ E) :
    A.Subsingleton := by
  have key : ∀ a ∈ A, ∀ b ∈ A, ¬ a < b := fun a ha b hb hab => by
    obtain ⟨c, hc, hcE⟩ : ∃ c ∈ Ioo a b, c ∉ E := by
      by_contra! h
      have h1 : (Ioo a b).Countable := hE.mono h
      exact (Cardinal.Real.Ioo_countable_iff.1 h1).not_gt hab
    exact hcE (hAE ((isPreconnected_iff_ordConnected.1 hA).out ha hb ⟨hc.1.le, hc.2.le⟩))
  exact fun a ha b hb => le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

lemma single_X {A : Set X} (hA : IsPreconnected A) : A.Subsingleton := by
  have h := single X_countable (hA.image _ continuous_subtypeVal.continuousOn)
    (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  exact fun a ha b hb => Subtype.ext (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

lemma single_Q {A : Set ℚ} (hA : IsPreconnected A) : A.Subsingleton := by
  have h := single (countable_range ((↑) : ℚ → ℝ)) (hA.image _ Rat.continuous_coe_real.continuousOn)
    (image_subset_range _ _)
  exact fun a ha b hb => Rat.cast_injective (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

/-- The points `1/n` are isolated: only finitely many points of `X` are as large. -/
lemma pt_open (n : ℕ) : IsOpen ({pt n} : Set X) := by
  have hlt : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have hop : IsOpen {x : X | (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < x} :=
    isOpen_lt continuous_const continuous_subtypeVal
  refine isOpen_singleton_of_finite_mem_nhds _ (hop.mem_nhds hlt) ?_
  refine ((finite_Iio (n + 1)).image pt).subset fun x hx => ?_
  rcases cases_X x with rfl | ⟨m, rfl⟩
  · have h0 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < 0 := hx
    have : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    exact absurd h0 this.not_gt
  · refine ⟨m, ?_, rfl⟩
    have h1 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := hx
    have h2 := (one_div_lt_one_div (by positivity) (by positivity)).1 h1
    have h3 : m + 1 < n + 2 := by exact_mod_cast h2
    exact mem_Iio.2 (by omega)

open Classical in
/-- The value `1` at `0` and the value `0` at all `1/n`. -/
noncomputable def f (x : X) : ℝ := if x = zero then 1 else 0

/-- top.connected.false-sum.witness. In `X = {0, 1, 1/2, 1/3, …}` the components are the single
points, so every function is constant on each of them; the function `f` is not continuous; the
component of `0` is closed and not open, the others are open, and `0` has no path connected
neighbourhood. The components of the rational numbers are single points, and none is open. -/
theorem witness :
    -- the pieces are single points
    ((∀ A : Set X, (∃ a ∈ A, ∃ b ∈ A, a < b) → ¬ IsConnected A) ∧
      (∀ x : X, connectedComponent x = {x}) ∧
      ∀ g : X → ℝ, ∀ x, ∀ y ∈ connectedComponent x, g y = g x) ∧
    -- a function that is not continuous
    (f zero = 1 ∧ (∀ n, f (pt n) = 0) ∧ Tendsto pt atTop (𝓝 zero) ∧
      ¬ Tendsto (fun n => f (pt n)) atTop (𝓝 (f zero)) ∧ ¬ Continuous f) ∧
    -- so the claim is false
    (¬ ∀ (Y : Type) [TopologicalSpace Y] (g : Y → ℝ),
      (∀ x, ∀ y ∈ connectedComponent x, g y = g x) → Continuous g) ∧
    -- what fails
    (IsClosed (connectedComponent zero) ∧ ¬ IsOpen (connectedComponent zero) ∧
      (∀ x : X, x ≠ zero → IsOpen (connectedComponent x)) ∧
      ¬ ∃ W ∈ 𝓝 zero, IsPathConnected W) ∧
    ∀ q : ℚ, connectedComponent q = {q} ∧ ¬ IsOpen (connectedComponent q) := by
  have hX : ∀ x : X, connectedComponent x = {x} := fun x =>
    (single_X isPreconnected_connectedComponent).eq_singleton_of_mem mem_connectedComponent
  have hg : ∀ g : X → ℝ, ∀ x, ∀ y ∈ connectedComponent x, g y = g x := fun g x y hy => by
    rw [hX, mem_singleton_iff] at hy
    rw [hy]
  have f0 : f zero = 1 := ite_eq_left rfl
  have f1 : ∀ n, f (pt n) = 0 := fun n => ite_eq_right (pt_ne n)
  have ht : ¬ Tendsto (fun n => f (pt n)) atTop (𝓝 (f zero)) := fun h => by
    simp only [f1, f0] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  have hc : ¬ Continuous f := fun h => ht ((h.tendsto zero).comp pt_tendsto)
  have near : ∀ W ∈ 𝓝 zero, ∃ n, pt n ∈ W := fun W hW => (pt_tendsto.eventually hW).exists
  refine ⟨⟨?_, hX, hg⟩, ⟨f0, f1, pt_tendsto, ht, hc⟩, fun h => hc (h X f (hg f)), ⟨?_, ?_, ?_, ?_⟩,
    fun q => ?_⟩
  · rintro A ⟨a, ha, b, hb, hab⟩ hA
    exact hab.ne (single_X hA.isPreconnected ha hb)
  · exact isClosed_connectedComponent
  · intro h
    obtain ⟨n, hn⟩ := near _ (h.mem_nhds mem_connectedComponent)
    rw [hX] at hn
    exact pt_ne n hn
  · intro x hx
    rcases cases_X x with rfl | ⟨n, rfl⟩
    · exact absurd rfl hx
    · rw [hX]
      exact pt_open n
  · rintro ⟨W, hW, hp⟩
    obtain ⟨n, hn⟩ := near W hW
    exact pt_ne n (single_X hp.isConnected.isPreconnected hn (mem_of_mem_nhds hW))
  · have h : connectedComponent q = {q} :=
      (single_Q isPreconnected_connectedComponent).eq_singleton_of_mem mem_connectedComponent
    rw [h]
    exact ⟨rfl, not_isOpen_singleton q⟩

end Arche.Lessons.Next.N4Pieces.FalseSum
