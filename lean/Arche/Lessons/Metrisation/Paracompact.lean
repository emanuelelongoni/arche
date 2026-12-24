import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic

/-! Metric spaces are paracompact, by the construction of M. E. Rudin. Mathlib's instance for
metric spaces is not used; only the definition of a paracompact space is. -/
namespace Arche.Lessons.Metrisation.Paracompact
open Set Metric Topology
universe u v
variable {X : Type u} [MetricSpace X] {I : Type v} [LinearOrder I]

/-- The set `D α n`: the union of the balls `B(x, 2⁻ⁿ)` for the points `x` with the properties
(1), (2) and (3) of the text. The recursion on `n` uses the stages `1 ≤ j < n`. -/
def D (C : I → Set X) (n : ℕ) (α : I) : Set X :=
  {p | ∃ x, (x ∈ C α ∧ ∀ β < α, x ∉ C β) ∧
    (∀ j, ∀ _ : j < n, 1 ≤ j → ∀ β, x ∉ D C j β) ∧
    ball x (3 * (1 / 2) ^ n) ⊆ C α ∧ p ∈ ball x ((1 / 2) ^ n)}
termination_by n

lemma mem_D {C : I → Set X} {n : ℕ} {α : I} {p : X} : p ∈ D C n α ↔
    ∃ x, (x ∈ C α ∧ ∀ β < α, x ∉ C β) ∧ (∀ j < n, 1 ≤ j → ∀ β, x ∉ D C j β) ∧
      ball x (3 * (1 / 2) ^ n) ⊆ C α ∧ p ∈ ball x ((1 / 2) ^ n) := by
  rw [D]; rfl

variable {C : I → Set X}

/-- Step 1. -/
lemma isOpen_D (n : ℕ) (α : I) : IsOpen (D C n α) := by
  refine isOpen_iff.mpr fun p hp => ?_
  obtain ⟨x, h1, h2, h3, h4⟩ := mem_D.mp hp
  obtain ⟨ε, he, sub⟩ := isOpen_iff.mp isOpen_ball p h4
  exact ⟨ε, he, fun q hq => mem_D.mpr ⟨x, h1, h2, h3, sub hq⟩⟩

lemma D_subset (n : ℕ) (α : I) : D C n α ⊆ C α := by
  intro p hp
  obtain ⟨x, -, -, h3, h4⟩ := mem_D.mp hp
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  exact h3 (ball_subset_ball (by linarith) h4)

/-- Powers of `1/2` below a given positive number, with an exponent at least `1`. -/
lemma power {ε : ℝ} (he : 0 < ε) : ∃ n : ℕ, 1 ≤ n ∧ ((1 : ℝ) / 2) ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 : ℝ) / 2 < 1)
  exact ⟨n + 1, by omega, (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ).trans_lt hn⟩

lemma cover_D [WellFoundedLT I] (hC : ∀ α, IsOpen (C α)) (cover : ⋃ α, C α = univ) (x : X) :
    ∃ n, 1 ≤ n ∧ ∃ α, x ∈ D C n α := by
  have ne : {α | x ∈ C α}.Nonempty := mem_iUnion.mp (cover ▸ mem_univ x)
  let α := wellFounded_lt.min {α | x ∈ C α} ne
  have hα : x ∈ C α := wellFounded_lt.min_mem _ ne
  have least (β : I) (hb : β < α) : x ∉ C β := fun h =>
    wellFounded_lt.not_lt_min {α | x ∈ C α} h hb
  obtain ⟨ε, he, sub⟩ := isOpen_iff.mp (hC α) x hα
  obtain ⟨n, n1, hn⟩ := power (show 0 < ε / 3 by positivity)
  by_cases h2 : ∀ j < n, 1 ≤ j → ∀ β, x ∉ D C j β
  · exact ⟨n, n1, α, mem_D.mpr ⟨x, ⟨hα, least⟩, h2,
      (ball_subset_ball (by linarith)).trans sub, mem_ball_self (by positivity)⟩⟩
  · push Not at h2
    obtain ⟨j, -, j1, β, h⟩ := h2
    exact ⟨j, j1, β, h⟩

/-- Step 2, for `α < β`. -/
lemma apart_lt {n : ℕ} {α β : I} (h : α < β) {p q : X} (hp : p ∈ D C n α) (hq : q ∈ D C n β) :
    (1 / 2) ^ n < dist p q := by
  obtain ⟨x, -, -, x3, xp⟩ := mem_D.mp hp
  obtain ⟨y, ⟨-, y1⟩, -, -, yq⟩ := mem_D.mp hq
  have far : 3 * (1 / 2) ^ n ≤ dist y x := by
    by_contra! k
    exact y1 α h (x3 k)
  rw [mem_ball] at xp yq
  linarith [dist_triangle4 y q p x, dist_comm y q, dist_comm q p]

lemma apart {n : ℕ} {α β : I} (h : α ≠ β) {p q : X} (hp : p ∈ D C n α) (hq : q ∈ D C n β) :
    (1 / 2) ^ n < dist p q := by
  rcases h.lt_or_gt with h | h
  · exact apart_lt h hp hq
  · exact dist_comm p q ▸ apart_lt h hq hp

/-- Step 3. The ball `B(x, 2^(-j-k))` meets no `D α n` with `n ≥ j + k`, and for each smaller `n`
at most one. -/
lemma finite_D [WellFoundedLT I] (hC : ∀ α, IsOpen (C α)) (cover : ⋃ α, C α = univ) (x : X) :
    ∃ r > 0, {p : I × ℕ | 1 ≤ p.2 ∧ (D C p.2 p.1 ∩ ball x r).Nonempty}.Finite := by
  obtain ⟨j, j1, β, hx⟩ := cover_D hC cover x
  obtain ⟨ε, he, sub⟩ := isOpen_iff.mp (isOpen_D j β) x hx
  obtain ⟨k, k1, hk⟩ := power he
  have inside : ball x ((1 / 2) ^ k) ⊆ D C j β := (ball_subset_ball hk.le).trans sub
  have half {a b : ℕ} (h : a + 1 ≤ b) : ((1 : ℝ) / 2) ^ b ≤ (1 / 2) ^ a / 2 := by
    calc ((1 : ℝ) / 2) ^ b ≤ (1 / 2) ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      _ = _ := by ring
  refine ⟨(1 / 2) ^ (j + k), by positivity, ?_⟩
  have none (n : ℕ) (hn : j + k ≤ n) (α : I) : ¬ (D C n α ∩ ball x ((1 / 2) ^ (j + k))).Nonempty := by
    rintro ⟨p, hp, px⟩
    obtain ⟨y, -, y2, -, yp⟩ := mem_D.mp hp
    have far : (1 / 2) ^ k ≤ dist y x := by
      by_contra! h
      exact y2 j (by omega) j1 β (inside h)
    rw [mem_ball] at px yp
    linarith [dist_triangle_left y x p, half (show k + 1 ≤ j + k by omega),
      half (show k + 1 ≤ n by omega)]
  have one (n : ℕ) (hn : n < j + k) :
      {α | (D C n α ∩ ball x ((1 / 2) ^ (j + k))).Nonempty}.Subsingleton := by
    rintro α ⟨p, hp, px⟩ α' ⟨q, hq, qx⟩
    by_contra ne
    have := apart ne hp hq
    rw [mem_ball] at px qx
    linarith [dist_triangle_right p q x, half (show n + 1 ≤ j + k by omega)]
  refine ((finite_lt_nat (j + k)).biUnion fun n hn =>
    ((one n hn).finite.image fun α => (α, n))).subset ?_
  rintro ⟨α, n⟩ ⟨-, h⟩
  have hn : n < j + k := by
    by_contra! k
    exact none n k α h
  exact mem_iUnion₂.mpr ⟨n, hn, α, h, rfl⟩

omit [LinearOrder I] in
/-- The sets `D α n` for `n = 1, 2, …` are open, they are
subsets of `C α`, they cover `X`, and they have the properties (a) and (b). -/
theorem stone (C : I → Set X) (hC : ∀ α, IsOpen (C α)) (cover : ⋃ α, C α = univ) :
    ∃ D : I → ℕ+ → Set X, (∀ α n, IsOpen (D α n)) ∧ (∀ α n, D α n ⊆ C α) ∧
      (⋃ α, ⋃ n, D α n = univ) ∧
      (∀ x, ∃ U ∈ 𝓝 x, {p : I × ℕ+ | (D p.1 p.2 ∩ U).Nonempty}.Finite) ∧
      ∀ n : ℕ+, ∀ α β, α ≠ β → ∀ p ∈ D α n, ∀ q ∈ D β n, (1 / 2 : ℝ) ^ (n : ℕ) ≤ dist p q := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT I
  refine ⟨fun α n => D C n α, fun α n => isOpen_D n α, fun α n => D_subset n α,
    eq_univ_of_forall fun x => ?_, fun x => ?_, fun n α β h p hp q hq => (apart h hp hq).le⟩
  · obtain ⟨n, n1, α, h⟩ := cover_D hC cover x
    exact mem_iUnion₂.mpr ⟨α, ⟨n, n1⟩, h⟩
  · obtain ⟨r, r0, fin⟩ := finite_D hC cover x
    refine ⟨ball x r, ball_mem_nhds x r0, ?_⟩
    refine Finite.of_finite_image (f := fun p : I × ℕ+ => (p.1, (p.2 : ℕ))) (fin.subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.2.pos, hp⟩
    · rintro ⟨a, m⟩ _ ⟨b, n⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (PNat.coe_injective h2)

omit [LinearOrder I] in
/-- The same sets as one locally finite family with the pairs `(α, n)` as indices. -/
theorem refinement (C : I → Set X) (hC : ∀ α, IsOpen (C α)) (cover : ⋃ α, C α = univ) :
    ∃ D : I × ℕ+ → Set X, (∀ p, IsOpen (D p)) ∧ (⋃ p, D p = univ) ∧ LocallyFinite D ∧
      ∀ p, D p ⊆ C p.1 := by
  obtain ⟨D, h1, h2, h3, h4, -⟩ := stone C hC cover
  exact ⟨fun p => D p.1 p.2, fun p => h1 _ _, by rw [iUnion_prod', h3], h4, fun p => h2 _ _⟩

omit [MetricSpace X] in
/-- The conclusion: a metric space is paracompact. -/
theorem paracompact (X : Type u) [MetricSpace X] : ParacompactSpace X where
  locallyFinite_refinement I C hC cover := by
    obtain ⟨D, h1, h2, h3, h4⟩ := refinement C hC cover
    exact ⟨_, D, h1, h2, h3, fun p => ⟨p.1, h4 p⟩⟩

omit [MetricSpace X] in
/-- `top.metrisation.paracompact.proof`. The sets `D α n` for every covering, and the conclusion. -/
theorem metricParacompact (X : Type u) [MetricSpace X] :
    (∀ (I : Type v) (C : I → Set X), (∀ α, IsOpen (C α)) → ⋃ α, C α = univ →
      ∃ D : I → ℕ+ → Set X, (∀ α n, IsOpen (D α n)) ∧ (∀ α n, D α n ⊆ C α) ∧
        (⋃ α, ⋃ n, D α n = univ) ∧
        (∀ x, ∃ U ∈ 𝓝 x, {p : I × ℕ+ | (D p.1 p.2 ∩ U).Nonempty}.Finite) ∧
        ∀ n : ℕ+, ∀ α β, α ≠ β → ∀ p ∈ D α n, ∀ q ∈ D β n,
          (1 / 2 : ℝ) ^ (n : ℕ) ≤ dist p q) ∧
    ParacompactSpace X :=
  ⟨fun _ => stone, paracompact X⟩

end Arche.Lessons.Metrisation.Paracompact
