import Arche.Lessons.First.W4Topology.RiemannSums

set_option autoImplicit false

namespace Arche.Developments.NoFirstTerm.Claim3

/-!
Certificate for the claim `m3` of `dev.top.filters.unordered-sums.no-first-term`: the section "The
integral is a limit of the same kind" with its pause.

Tagged partitions (`Tagged a b`, with the points `x 0 < ⋯ < x n` and the tags `t 0, …, t (n-1)`),
their order (`T ≤ T'` if all points of `T` are points of `T'`), the sums `lower`, `upper` and
`riemann` are those of `Arche.Lessons.First.W4Topology.RiemannSums`.
-/

open Set Arche.FilterNet Arche.Lessons.First.W4Topology NumberNets RiemannSums

/-- `J` lies between all lower and all upper sums of `f`. -/
def Between (f : ℝ → ℝ) (a b J : ℝ) : Prop :=
  (∀ P : Partition a b, lower f P ≤ J) ∧ ∀ P : Partition a b, J ≤ upper f P

/-- `f` is integrable with the integral `J`: `J` is the only number between all lower and all upper
sums. -/
def IsIntegral (f : ℝ → ℝ) (a b J : ℝ) : Prop :=
  Between f a b J ∧ ∀ J', Between f a b J' → J' = J

/-- `f` is integrable. -/
def Integrable (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ J, IsIntegral f a b J

/-- `f` is bounded on the interval from `a` to `b`. -/
def Bounded (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ M, ∀ y ∈ Icc a b, |f y| ≤ M

/-- For bounded `f` the integral is the common value of the least upper bound of the lower sums and
the greatest lower bound of the upper sums. -/
theorem isIntegral_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Bounded f a b) (J : ℝ) :
    IsIntegral f a b J ↔ HasIntegral f a b J := by
  obtain ⟨T₀⟩ := (RiemannSums.directed hab).1
  constructor
  · rintro ⟨⟨h1, h2⟩, hu⟩
    constructor
    · refine ⟨by rintro _ ⟨P, rfl⟩; exact h1 P, fun c hc => ?_⟩
      by_contra! hlt
      have := hu (max c (lower f T₀.toPartition))
        ⟨fun P => (hc (mem_range_self P)).trans (le_max_left _ _),
          fun P => max_le (hlt.le.trans (h2 P)) (lower_le_upper hf _ _)⟩
      have h3 : lower f T₀.toPartition ≤ c := hc (mem_range_self _)
      rw [max_eq_left h3] at this
      exact hlt.ne this
    · refine ⟨by rintro _ ⟨P, rfl⟩; exact h2 P, fun c hc => ?_⟩
      by_contra! hlt
      exact hlt.ne' (hu c ⟨fun P => (h1 P).trans hlt.le, fun P => hc (mem_range_self P)⟩)
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun P => h1.1 (mem_range_self P), fun P => h2.1 (mem_range_self P)⟩, fun J' h =>
      le_antisymm (h2.2 (by rintro _ ⟨P, rfl⟩; exact h.2 P))
        (h1.2 (by rintro _ ⟨P, rfl⟩; exact h.1 P))⟩

/-- The function that is `1` at the rational and `0` at the irrational points. -/
noncomputable def rat (t : ℝ) : ℝ := by
  classical exact if Irrational t then 0 else 1

theorem rat_irrational {t : ℝ} (h : Irrational t) : rat t = 0 := ite_eq_left h

theorem rat_rational (q : ℚ) : rat q = 1 := ite_eq_right q.not_irrational

/-- The partition into `n + 1` equal pieces, with the right end of each piece as its tag. -/
noncomputable def equal (n : ℕ) : Tagged 0 1 where
  n := n + 1
  x k := k / (n + 1)
  first := by simp
  last := by push_cast; exact div_self (by positivity)
  step k _ := by
    push_cast
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  t k := (k + 1) / (n + 1)
  tag k _ := by
    push_cast
    exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity), le_rfl⟩

/-- If all tags have the value `c`, the Riemann sum is `c (b - a)`. -/
theorem riemann_const {f : ℝ → ℝ} {a b c : ℝ} (T : Tagged a b) (h : ∀ k < T.n, f (T.t k) = c) :
    riemann f T = c * (b - a) := by
  have h1 : riemann f T = ∑ k ∈ Finset.range T.n, c * (T.x (k + 1) - T.x k) := by
    unfold riemann Partition.sum
    exact Finset.sum_congr rfl fun k hk => congrArg (· * _) (h k (Finset.mem_range.1 hk))
  rw [h1, ← Finset.mul_sum, Finset.sum_range_sub, T.first, T.last]

/-- The cutting points of `T` may be given tags with any property that some point between any two
numbers has. -/
theorem retag {a b : ℝ} (T : Tagged a b) (p : ℝ → Prop) (hp : ∀ x y : ℝ, x < y →
    ∃ t, p t ∧ x < t ∧ t < y) : ∃ T' : Tagged a b, T'.toPartition = T.toPartition ∧
      ∀ k < T'.n, p (T'.t k) := by
  have h : ∀ k, ∃ t, k < T.n → p t ∧ t ∈ Icc (T.x k) (T.x (k + 1)) := by
    intro k
    by_cases hk : k < T.n
    · obtain ⟨t, h1, h2, h3⟩ := hp _ _ (T.step k hk)
      exact ⟨t, fun _ => ⟨h1, h2.le, h3.le⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose t ht using h
  exact ⟨⟨T.toPartition, t, fun k hk => (ht k hk).2⟩, rfl, fun k hk => (ht k hk).1⟩

/-- After each stage there are stages with the sum `1` and stages with the sum `0`. -/
theorem both (T : Tagged 0 1) :
    (∃ T', T ≤ T' ∧ riemann rat T' = 1) ∧ ∃ T', T ≤ T' ∧ riemann rat T' = 0 := by
  constructor
  · obtain ⟨T', h, ht⟩ := retag T (fun t => rat t = 1) fun x y hxy => by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
      exact ⟨q, rat_rational q, h1, h2⟩
    refine ⟨T', (le_iff _ _).2 (by rw [h]), ?_⟩
    rw [riemann_const T' ht]
    norm_num
  · obtain ⟨T', h, ht⟩ := retag T (fun t => rat t = 0) fun x y hxy => by
      obtain ⟨r, h, h1, h2⟩ := exists_irrational_btwn hxy
      exact ⟨r, rat_irrational h, h1, h2⟩
    refine ⟨T', (le_iff _ _).2 (by rw [h]), ?_⟩
    rw [riemann_const T' ht]
    norm_num

theorem rat_diverges : ¬ ∃ J, Converges (riemann rat : Tagged 0 1 → ℝ) J := by
  rintro ⟨J, hJ⟩
  obtain ⟨T, hT⟩ := (converges_iff _ _).1 hJ (1 / 2) (by norm_num)
  obtain ⟨⟨T₁, h1, e1⟩, T₀, h0, e0⟩ := both T
  have h1 := abs_lt.1 (hT T₁ h1)
  have h0 := abs_lt.1 (hT T₀ h0)
  rw [e1] at h1
  rw [e0] at h0
  linarith [h1.2, h0.1]

theorem rat_bounded : Bounded rat 0 1 := by
  refine ⟨1, fun y _ => ?_⟩
  by_cases h : Irrational y
  · rw [rat_irrational h]; norm_num
  · rw [show rat y = 1 from ite_eq_right h]; norm_num

/-- The claim `m3`. Let `a < b`.
1. The tagged partitions form a directed set.
2. Two with the same cutting points are each later than the other.
3. For bounded `f` the Riemann sums converge to `J` if and only if `f` is integrable with the
   integral `J`.
4. A bounded `f` is integrable if and only if the net of the Riemann sums converges.
5. For the function `rat` on the interval from `0` to `1`, the sum for `n + 1` equal pieces with the
   right ends as tags is `1`.
6. After each stage there are stages with the sum `1` and stages with the sum `0`.
7. The net of its Riemann sums does not converge, and it is not integrable. -/
theorem certificate :
    (∀ a b : ℝ, a < b →
      Stages (Tagged a b) ∧
      (∀ T T' : Tagged a b, T.points = T'.points → T ≤ T' ∧ T' ≤ T) ∧
      ∀ f : ℝ → ℝ, Bounded f a b →
        (∀ J, IsIntegral f a b J ↔ Converges (riemann f : Tagged a b → ℝ) J) ∧
        (Integrable f a b ↔ ∃ J, Converges (riemann f : Tagged a b → ℝ) J)) ∧
    (∀ t : ℝ, rat t = 1 ∧ t ∈ range ((↑) : ℚ → ℝ) ∨ rat t = 0 ∧ t ∉ range ((↑) : ℚ → ℝ)) ∧
    (∀ n : ℕ, (equal n).n = n + 1 ∧ (∀ k : ℕ, (equal n).x k = k / (n + 1)) ∧
      (∀ k : ℕ, (equal n).t k = (equal n).x (k + 1)) ∧ riemann rat (equal n) = 1) ∧
    (∀ T : Tagged 0 1,
      (∃ T', T ≤ T' ∧ riemann rat T' = 1) ∧ ∃ T', T ≤ T' ∧ riemann rat T' = 0) ∧
    (¬ ∃ J, Converges (riemann rat : Tagged 0 1 → ℝ) J) ∧ ¬ Integrable rat 0 1 := by
  have main : ∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, Bounded f a b → ∀ J,
      IsIntegral f a b J ↔ Converges (riemann f : Tagged a b → ℝ) J := fun a b hab f hf J =>
    (isIntegral_iff hab hf J).trans ((riemann_sums hab).2 f hf J)
  refine ⟨fun a b hab => ⟨RiemannSums.directed hab, fun T T' h => ⟨h.subset, h.superset⟩,
    fun f hf => ⟨main a b hab f hf, exists_congr (main a b hab f hf)⟩⟩, fun t => ?_,
    fun n => ⟨rfl, fun k => rfl, fun k => ?_, ?_⟩, both, rat_diverges, fun ⟨J, hJ⟩ =>
      rat_diverges ⟨J, (main 0 1 one_pos rat rat_bounded J).1 hJ⟩⟩
  · by_cases h : Irrational t
    · exact Or.inr ⟨rat_irrational h, h⟩
    · exact Or.inl ⟨ite_eq_right h, not_not.1 h⟩
  · change ((k : ℝ) + 1) / (n + 1) = ((k + 1 : ℕ) : ℝ) / (n + 1)
    push_cast
    rfl
  · rw [riemann_const (c := 1) (equal n) fun k _ => ?_]
    · norm_num
    · change rat (((k : ℝ) + 1) / (n + 1)) = 1
      have h := rat_rational (((k : ℚ) + 1) / (n + 1))
      push_cast at h
      exact h

end Arche.Developments.NoFirstTerm.Claim3
