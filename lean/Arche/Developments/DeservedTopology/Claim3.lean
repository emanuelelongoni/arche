import Arche.Lessons.First.W4Topology.InitialFinal
import Arche.Lessons.First.W4Topology.ProductFailures

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.top.built.initial.every-open-set-has-a-price`, stated in the
section "Known through roads". The file also holds the topology of the ants for `Claim6` and for the
drills.
-/

namespace Arche.Developments.DeservedTopology.Claim3

open Set Topology
open Arche.Lessons.First.W4Topology.InitialFinal
open Arche.Lessons.First.W4Topology.ProductFailures

universe u v w t

/-! ### The plane of the ants -/

/-- The roads: `.inl c` is the horizontal line `y = c`, and `.inr c` is the vertical line
`x = c`. Each is a copy of the line. -/
def road : ℝ ⊕ ℝ → ℝ → ℝ × ℝ
  | .inl c => fun x => (x, c)
  | .inr c => fun y => (c, y)

/-- The topology of the ants: the final topology for all roads. -/
@[instance_reducible]
def ants : TopologicalSpace (ℝ × ℝ) := finalTop road

/-- A set is open for the ants if its part on every road is open. -/
theorem isOpen_ants (U : Set (ℝ × ℝ)) : IsOpen[ants] U ↔
    (∀ c, IsOpen {x : ℝ | (x, c) ∈ U}) ∧ ∀ c, IsOpen {y : ℝ | (c, y) ∈ U} :=
  ⟨fun h => ⟨fun c => h (.inl c), fun c => h (.inr c)⟩,
    fun h j => match j with
      | .inl c => h.1 c
      | .inr c => h.2 c⟩

/-- The roads are continuous in the usual plane, so usual open sets are open for the ants. -/
theorem ants_of_usual {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen[ants] U :=
  (isOpen_ants U).2 ⟨fun _ => hU.preimage (continuous_id.prodMk continuous_const),
    fun _ => hU.preimage (continuous_const.prodMk continuous_id)⟩

/-- A function is continuous for the ants if it is continuous on each road. -/
theorem continuous_ants {Z : Type u} [TZ : TopologicalSpace Z] (k : ℝ × ℝ → Z) :
    Continuous[ants, TZ] k ↔
      (∀ c, Continuous fun x => k (x, c)) ∧ ∀ c, Continuous fun y => k (c, y) := by
  rw [ants, final_tests road Z k]
  exact ⟨fun h => ⟨fun c => h (.inl c), fun c => h (.inr c)⟩,
    fun h j => match j with
      | .inl c => h.1 c
      | .inr c => h.2 c⟩

/-- The points `(1/n, 1/n)` for `n = 1, 2, 3, …` -/
def points : Set (ℝ × ℝ) := {p | ∃ n : ℕ, 1 ≤ n ∧ p = (1 / (n : ℝ), 1 / (n : ℝ))}

theorem points_diagonal {p : ℝ × ℝ} (hp : p ∈ points) : p.1 = p.2 := by
  obtain ⟨n, _, rfl⟩ := hp
  rfl

theorem zero_not_mem : ((0 : ℝ), (0 : ℝ)) ∉ points := by
  rintro ⟨n, hn, e⟩
  exact (one_div_pos.2 (Nat.cast_pos.2 hn)).ne (Prod.mk.inj e).1

/-- On each road at most one point is missing. -/
theorem isOpen_without : IsOpen[ants] pointsᶜ := by
  have h : ∀ (c : ℝ) (S : Set ℝ), S ⊆ {c} → IsOpen Sᶜ := fun c S hS =>
    ((finite_singleton c).subset hS).isClosed.isOpen_compl
  exact (isOpen_ants _).2 ⟨fun c => h c {x | (x, c) ∈ points} fun _ hx => points_diagonal hx,
    fun c => h c {y | (c, y) ∈ points} fun _ hy => (points_diagonal hy).symm⟩

/-- In every ball around `0` lies one of the numbers `1/n`. -/
theorem exists_small {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : ℝ) ∈ Metric.ball 0 r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  refine ⟨n + 1, by omega, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact_mod_cast hn

/-- The set of all `t` with `(t, t)` outside the points is not open: it contains `0`, and none of
the numbers `1/n`. -/
theorem not_isOpen_pullback : ¬ IsOpen ((fun t : ℝ => (t, t)) ⁻¹' pointsᶜ) := by
  intro h
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 h 0 zero_not_mem
  obtain ⟨n, hn, hb⟩ := exists_small hr
  exact hs hb ⟨n, hn, rfl⟩

/-- Certifies the claim. The sets `U` with all `g_j⁻¹(U)` open are the open sets of a topology; it is
the finest one for which all `g_j` are continuous, and maps out of it are tested by the `g_j`. The
topology of a disjoint union and that of a quotient by an equivalence relation are of this kind, and
a surjective map is a quotient map if and only if its target has the final topology.
For the ants: the open sets are those with an open part on every horizontal and every vertical line;
each such line contains at most one of the points `(1/n, 1/n)`; the plane without these points is
open for the ants and not in the usual topology; `t ↦ (t, t)` is not continuous into the plane of the
ants, and the points do not converge to `(0, 0)` there; the function `xy/(x² + y²)` is continuous for
the ants and not in the usual topology, and it is `1/2` on the diagonal outside the origin. -/
theorem certificate :
    (∀ (X : Type u) (J : Type v) (Y : J → Type w) [∀ j, TopologicalSpace (Y j)]
      (g : ∀ j, Y j → X),
      ∃ σ : TopologicalSpace X, (∀ U, IsOpen[σ] U ↔ ∀ j, IsOpen (g j ⁻¹' U)) ∧
        (∀ j, Continuous[inferInstance, σ] (g j)) ∧
        (∀ τ : TopologicalSpace X, (∀ j, Continuous[inferInstance, τ] (g j)) → Coarser τ σ) ∧
        ∀ (Z : Type t) [TZ : TopologicalSpace Z] (k : X → Z),
          Continuous[σ, TZ] k ↔ ∀ j, Continuous (k ∘ g j)) ∧
    (∀ (K : Type v) (Z : K → Type w) [∀ j, TopologicalSpace (Z j)],
      (inferInstance : TopologicalSpace (Σ j, Z j)) = finalTop fun j (z : Z j) => ⟨j, z⟩) ∧
    (∀ (Z : Type u) [TopologicalSpace Z] (s : Setoid Z),
      (inferInstance : TopologicalSpace (Quotient s)) =
        finalTop fun _ : Unit => (Quotient.mk s : Z → Quotient s)) ∧
    (∀ (Z : Type w) (S : Type u) [TopologicalSpace Z] [T : TopologicalSpace S] (q : Z → S),
      Function.Surjective q → (IsQuotientMap q ↔ T = finalTop fun _ : Unit => q)) ∧
    ((∀ U, IsOpen[ants] U ↔
        (∀ c, IsOpen {x : ℝ | (x, c) ∈ U}) ∧ ∀ c, IsOpen {y : ℝ | (c, y) ∈ U}) ∧
      (∀ j, (range (road j) ∩ points).Subsingleton) ∧
      IsOpen[ants] pointsᶜ ∧ ¬ IsOpen pointsᶜ ∧
      ¬ Continuous[inferInstance, ants] (fun t : ℝ => (t, t)) ∧
      ¬ ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n → (1 / (n : ℝ), 1 / (n : ℝ)) ∈ pointsᶜ) ∧
    ∃ k : ℝ × ℝ → ℝ, k (0, 0) = 0 ∧
      (∀ x y, (x, y) ≠ (0, 0) → k (x, y) = x * y / (x ^ 2 + y ^ 2)) ∧
      Continuous[ants, inferInstance] k ∧ ¬ Continuous k ∧ ∀ t ≠ 0, k (t, t) = 1 / 2 := by
  refine ⟨fun X J Y _ g => ⟨finalTop g, fun _ => Iff.rfl, (final_finest g).1, (final_finest g).2,
      final_tests g⟩, fun _ Z _ => sum_final Z,
    fun Z _ s => (quotient_final Quotient.mk_surjective).1 isQuotientMap_quotient_mk',
    fun _ _ _ _ _ hq => quotient_final hq,
    ⟨isOpen_ants, ?_, isOpen_without, fun h => ?_, fun h => ?_, ?_⟩,
    quot, quot_zero, fun _ _ h => quot_of_ne h,
    (continuous_ants quot).2 ⟨continuous_horizontal, continuous_vertical⟩,
    fun h => not_continuousAt_quot h.continuousAt, fun _ => quot_diagonal⟩
  · rintro (c | c) _ ⟨⟨a, rfl⟩, ha⟩ _ ⟨⟨b, rfl⟩, hb⟩
    · have h1 : a = c := points_diagonal ha
      have h2 : b = c := points_diagonal hb
      rw [h1, h2]
    · have h1 : c = a := points_diagonal ha
      have h2 : c = b := points_diagonal hb
      rw [← h1, ← h2]
  · exact not_isOpen_pullback (h.preimage (continuous_id.prodMk continuous_id))
  · exact not_isOpen_pullback ((@continuous_def _ _ _ ants _).1 h _ isOpen_without)
  · rintro ⟨N, hN⟩
    exact hN (N + 1) (Nat.le_succ N) (Nat.succ_pos N) ⟨N + 1, Nat.succ_pos N, rfl⟩

end Arche.Developments.DeservedTopology.Claim3
