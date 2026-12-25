import Arche.Developments.TwoPointMaps.Claim2
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.TwoPointMaps

/-!
Certificate for the claim `m5` of `dev.top.sierpinski.restore.two-point-maps`, stated in "Sets that
move", in its margin note and in its pause.
-/

/-- The continuous maps from `X` to `S`. -/
abbrev Maps (X : Type*) [t : TopologicalSpace X] : Type _ := {f : X → Fin 2 // Continuous[t, S] f}

/-- The topology on the continuous maps from `X` to `S` with the fewest open sets for which each
evaluation `f ↦ f x` is continuous. -/
@[instance_reducible]
def pointwise (X : Type*) [TopologicalSpace X] : TopologicalSpace (Maps X) :=
  ⨅ x : X, .induced (fun f : Maps X => f.1 x) S

/-- The map of an open set. -/
noncomputable def markMap {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U) : Maps X :=
  ⟨mark U, (continuous_mark U).2 hU⟩

/-- The points `(1/n, 1/n)`, `n = 1, 2, 3, ...`. -/
def missing : Set (ℝ × ℝ) := {p | ∃ n : ℕ, 1 ≤ n ∧ p = (1 / (n : ℝ), 1 / (n : ℝ))}

theorem missing_diagonal {p : ℝ × ℝ} (h : p ∈ missing) : p.1 = p.2 := by
  obtain ⟨n, -, rfl⟩ := h
  rfl

theorem origin_mem : (0, 0) ∈ missingᶜ := by
  rintro ⟨n, hn, h⟩
  have h1 : (0 : ℝ) = 1 / n := congrArg Prod.fst h
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

theorem ball_missing (r : ℝ) (hr : 0 < r) : ∃ p ∈ missing, dist p (0, 0) < r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  refine ⟨_, ⟨n + 1, by omega, rfl⟩, ?_⟩
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  push_cast
  rw [Prod.dist_eq, Real.dist_eq, sub_zero, max_self, abs_of_pos this]
  exact hn

theorem Claim5.certificate :
    (∀ (X Z : Type*) [TopologicalSpace X] [s : TopologicalSpace Z] (A : Z → Set X)
      (hA : ∀ z, IsOpen (A z)),
      -- one point at a time
      (∀ x, Continuous[s, S] (fun z => mark (A z) x) ↔ IsOpen {z | x ∈ A z}) ∧
      -- all points together
      ((∀ x, Continuous[s, S] (fun z => mark (A z) x)) ↔
        Continuous[s, pointwise X] (fun z => markMap (A z) (hA z)))) ∧
    -- `pointwise` has the fewest open sets for which the evaluations are continuous
    (∀ (X : Type*) [TopologicalSpace X],
      (∀ x : X, Continuous[pointwise X, S] (fun f : Maps X => f.1 x)) ∧
      ∀ t : TopologicalSpace (Maps X), (∀ x : X, Continuous[t, S] (fun f : Maps X => f.1 x)) →
        ∀ U, IsOpen[pointwise X] U → IsOpen[t] U) ∧
    -- the set of all `x < z`
    ((∀ z : ℝ, IsOpen {x : ℝ | x < z}) ∧ ∀ x : ℝ, IsOpen {z : ℝ | x ∈ {x : ℝ | x < z}}) ∧
    -- the plane without the points `(1/n, 1/n)`
    ((∀ u : ℝ, {p ∈ missing | p.1 = u}.Subsingleton ∧ IsOpen {v : ℝ | (u, v) ∈ missingᶜ}) ∧
      (∀ v : ℝ, {p ∈ missing | p.2 = v}.Subsingleton ∧ IsOpen {u : ℝ | (u, v) ∈ missingᶜ}) ∧
      (0, 0) ∈ missingᶜ ∧ ¬ IsOpen missingᶜ) := by
  refine ⟨fun X Z t s A hA => ⟨fun x => ?_, ?_⟩, fun X _ => ⟨fun x => ?_, fun t h => ?_⟩,
    ⟨fun z => isOpen_Iio, fun x => isOpen_Ioi⟩, fun u => ⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩, origin_mem,
    fun h => ?_⟩
  · simp only [continuous_S, mark_one]
  · unfold pointwise
    simp only [continuous_iInf_rng, continuous_induced_rng]
    rfl
  · exact continuous_iInf_dom continuous_induced_dom
  · exact le_iInf fun x => continuous_iff_le_induced.1 (h x)
  · rintro p ⟨hp, rfl⟩ q ⟨hq, h⟩
    exact Prod.ext h.symm (by rw [← missing_diagonal hp, ← missing_diagonal hq, h])
  · have : {v : ℝ | (u, v) ∈ missing}.Subsingleton := fun v hv w hw =>
      (missing_diagonal hv).symm.trans (missing_diagonal hw)
    exact this.isClosed.isOpen_compl
  · rintro p ⟨hp, rfl⟩ q ⟨hq, h⟩
    exact Prod.ext (by rw [missing_diagonal hp, missing_diagonal hq, h]) h.symm
  · have : {u : ℝ | (u, v) ∈ missing}.Subsingleton := fun u hu w hw =>
      (missing_diagonal hu).trans (missing_diagonal hw).symm
    exact this.isClosed.isOpen_compl
  · obtain ⟨r, hr, k⟩ := Metric.isOpen_iff.1 h _ origin_mem
    obtain ⟨p, hp, l⟩ := ball_missing r hr
    exact k l hp

end Arche.Developments.TwoPointMaps
