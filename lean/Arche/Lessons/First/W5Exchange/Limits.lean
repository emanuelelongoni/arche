import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Exchanging two limits

Certifies `ana.exchange.limits.proof`. Mathlib supplies the definitions, which are unfolded to `ε`,
`δ` and `N`; its theorems on the exchange of limits are not used. Sequences are indexed from `0`.
-/

namespace Arche.Lessons.First.W5Exchange.Limits

open Filter Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {D : Set X} {a : X}

/-- `lim_{x → a} f(x) = L` for a map `f` on the subset `D`, as the atom defines it. If `a` lies in
`D`, the point `x = a` is not left out. -/
def LimAt (f : D → Y) (a : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : D, dist (x : X) a < δ → dist (f x) L < ε

/-- The same notion with Mathlib's filters. -/
theorem limAt_iff_tendsto {f : D → Y} {L : Y} :
    LimAt f a L ↔ Tendsto f (comap ((↑) : D → X) (𝓝 a)) (𝓝 L) :=
  ((Metric.nhds_basis_ball.comap _).tendsto_iff Metric.nhds_basis_ball).symm

/-- For a map `g` on all of `X`, the limit of its restriction to `D` is the limit within `D`. -/
theorem limAt_restrict_iff {g : X → Y} {L : Y} :
    LimAt (fun x : D => g x) a L ↔ Tendsto g (𝓝[D] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  exact ⟨fun h ε hε => (h ε hε).imp fun δ hδ => ⟨hδ.1, fun x hx hd => hδ.2 ⟨x, hx⟩ hd⟩,
    fun h ε hε => (h ε hε).imp fun δ hδ => ⟨hδ.1, fun x hd => hδ.2 x.2 hd⟩⟩

/-- Uniform convergence with `ε` and `N`. -/
theorem pace {S : Type*} {f : ℕ → S → Y} {g : S → Y} (hf : TendstoUniformly f g atTop) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ s, dist (f n s) (g s) < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hf ε hε)
  exact ⟨N, fun n hn s => by rw [dist_comm]; exact hN n hn s⟩

/-- There is at most one limit, since every ball around `a` contains a point of `D`. -/
theorem limAt_unique (ha : a ∈ closure D) {f : D → Y} {L M : Y} (hL : LimAt f a L)
    (hM : LimAt f a M) : L = M := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := hL (ε / 2) (by positivity)
  obtain ⟨η, hη, h2⟩ := hM (ε / 2) (by positivity)
  obtain ⟨x, hxD, hx⟩ := Metric.mem_closure_iff.1 ha (min δ η) (lt_min hδ hη)
  rw [dist_comm] at hx
  have h3 := h1 ⟨x, hxD⟩ (hx.trans_le (min_le_left _ _))
  have h4 := h2 ⟨x, hxD⟩ (hx.trans_le (min_le_right _ _))
  have h5 := dist_triangle_left L M (f ⟨x, hxD⟩)
  linarith

/-- Step 1. The `Lₙ` form a Cauchy sequence: compare `L_m` and `L_n` at one point `x` of `D` close
to `a`, which is chosen after `m` and `n`. -/
theorem limits_cauchy (ha : a ∈ closure D) {f : ℕ → D → Y} {g : D → Y} {L : ℕ → Y}
    (hf : TendstoUniformly f g atTop) (hL : ∀ n, LimAt (f n) a (L n)) : CauchySeq L := by
  have close : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (L m) (L n) < 4 * ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := pace hf hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have maps : ∀ x, dist (f m x) (f n x) < 2 * ε := by
      intro x
      have h1 := hN m hm x
      have h2 := hN n hn x
      have h3 := dist_triangle_right (f m x) (f n x) (g x)
      linarith
    obtain ⟨δ, hδ, h1⟩ := hL m ε hε
    obtain ⟨η, hη, h2⟩ := hL n ε hε
    obtain ⟨x, hxD, hx⟩ := Metric.mem_closure_iff.1 ha (min δ η) (lt_min hδ hη)
    rw [dist_comm] at hx
    have h3 := h1 ⟨x, hxD⟩ (hx.trans_le (min_le_left _ _))
    have h4 := h2 ⟨x, hxD⟩ (hx.trans_le (min_le_right _ _))
    have h5 := maps ⟨x, hxD⟩
    have h6 := dist_triangle4 (L m) (f m ⟨x, hxD⟩) (f n ⟨x, hxD⟩) (L n)
    rw [dist_comm (L m) (f m _)] at h6
    linarith
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := close (ε / 4) (by positivity)
  exact ⟨N, fun m hm n hn => by linarith [hN m hm n hn]⟩

/-- Step 2. If `Lₙ → l`, then `lim_{x → a} g(x) = l`: first one late `n`, then `δ` for this `n`. -/
theorem limit_of_limits {f : ℕ → D → Y} {g : D → Y} {L : ℕ → Y} {l : Y}
    (hf : TendstoUniformly f g atTop) (hL : ∀ n, LimAt (f n) a (L n))
    (hl : Tendsto L atTop (𝓝 l)) : LimAt g a l := by
  have close : ∀ ε > 0, ∃ δ > 0, ∀ x : D, dist (x : X) a < δ → dist (g x) l < 3 * ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := pace hf hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hl ε hε
    have h1 := hN (max N M) (le_max_left _ _)
    have h2 := hM (max N M) (le_max_right _ _)
    obtain ⟨δ, hδ, h3⟩ := hL (max N M) ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have h4 := dist_triangle4 (g x) (f (max N M) x) (L (max N M)) l
    rw [dist_comm (g x) (f _ x)] at h4
    linarith [h1 x, h3 x hx]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := close (ε / 3) (by positivity)
  exact ⟨δ, hδ, fun x hx => by linarith [h x hx]⟩

/-- The theorem of E. H. Moore. If `fₙ → g` uniformly on `D`, every ball around `a` contains a
point of `D`, `Y` is complete and `Lₙ = lim_{x → a} fₙ(x)`, then the `Lₙ` converge to some `l`, and
`lim_{x → a} g(x) = l`. -/
theorem exchange_limits [CompleteSpace Y] (ha : a ∈ closure D) {f : ℕ → D → Y} {g : D → Y}
    {L : ℕ → Y} (hf : TendstoUniformly f g atTop) (hL : ∀ n, LimAt (f n) a (L n)) :
    ∃ l, Tendsto L atTop (𝓝 l) ∧ LimAt g a l := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (limits_cauchy ha hf hL)
  exact ⟨l, hl, limit_of_limits hf hL hl⟩

/-- The set `{1, 1/2, 1/3, …}`. -/
noncomputable def reciprocals : Set ℝ := Set.range fun m : ℕ => 1 / ((m : ℝ) + 1)

/-- The number `1/(m+1)` as a point of `reciprocals`. -/
noncomputable def point (m : ℕ) : reciprocals := ⟨1 / ((m : ℝ) + 1), m, rfl⟩

theorem point_injective : Function.Injective point := by
  intro m n h
  have h1 : 1 / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val h
  rw [one_div, one_div, inv_inj] at h1
  exact_mod_cast add_right_cancel h1

theorem point_surjective : Function.Surjective point := by
  rintro ⟨_, m, rfl⟩
  exact ⟨m, rfl⟩

/-- The maps on `{1, 1/2, 1/3, …}` are the sequences. -/
noncomputable def index : ℕ ≃ reciprocals :=
  Equiv.ofBijective point ⟨point_injective, point_surjective⟩

theorem zero_mem_closure : (0 : ℝ) ∈ closure reciprocals :=
  mem_closure_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun m => ⟨m, rfl⟩)

/-- For a map on `{1, 1/2, 1/3, …}` the limit at `0` is the limit of the sequence of its values. -/
theorem limAt_zero_iff {f : reciprocals → Y} {L : Y} :
    LimAt f 0 L ↔ Tendsto (fun m => f (point m)) atTop (𝓝 L) := by
  have size : ∀ m, dist ((point m : reciprocals) : ℝ) 0 = 1 / ((m : ℝ) + 1) := fun m => by
    rw [Real.dist_eq, sub_zero]
    exact abs_of_pos Nat.one_div_pos_of_nat
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h1⟩ := h ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    exact ⟨N, fun m hm => h1 _ (by
      rw [size]
      exact (Nat.one_div_le_one_div hm).trans_lt hN)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨1 / ((N : ℝ) + 1), Nat.one_div_pos_of_nat, fun x hx => ?_⟩
    obtain ⟨m, rfl⟩ := point_surjective x
    rw [size] at hx
    refine hN m ?_
    by_contra hlt
    exact absurd (Nat.one_div_le_one_div (α := ℝ) (not_le.1 hlt).le) (not_le.2 hx)

/-- The special case of a double sequence, read off from `exchange_limits` for
`D = {1, 1/2, 1/3, …}` and `a = 0`. -/
theorem double_sequence [CompleteSpace Y] {u : ℕ → ℕ → Y} {b L : ℕ → Y}
    (hb : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m, dist (u m n) (b m) < ε)
    (hL : ∀ n, Tendsto (fun m => u m n) atTop (𝓝 (L n))) :
    ∃ l, Tendsto L atTop (𝓝 l) ∧ Tendsto b atTop (𝓝 l) := by
  have back : ∀ m, index.symm (point m) = m := index.symm_apply_apply
  have uniform : TendstoUniformly (fun n (x : reciprocals) => u (index.symm x) n)
      (fun x => b (index.symm x)) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hb ε hε
    refine eventually_atTop.2 ⟨N, fun n hn x => ?_⟩
    rw [dist_comm]
    exact hN n hn _
  obtain ⟨l, h1, h2⟩ := exchange_limits (L := L) zero_mem_closure uniform fun n =>
    limAt_zero_iff.2 (by simpa only [back] using hL n)
  exact ⟨l, h1, by simpa only [back] using limAt_zero_iff.1 h2⟩

/-- `ana.exchange.limits.proof`: a map on `D` has at most one limit at `a`; both iterated limits
exist and agree; and the case of a double sequence. -/
theorem limits (Y : Type*) [MetricSpace Y] :
    (∀ (X : Type*) [MetricSpace X] (D : Set X) (a : X), (∀ r > 0, ∃ x ∈ D, dist x a < r) →
      (∀ (f : D → Y) (L M : Y), LimAt f a L → LimAt f a M → L = M) ∧
      (CompleteSpace Y → ∀ (f : ℕ → D → Y) (g : D → Y) (L : ℕ → Y),
        (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (f n x) (g x) < ε) → (∀ n, LimAt (f n) a (L n)) →
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) ∧
          ∃ l, Tendsto L atTop (𝓝 l) ∧ LimAt g a l)) ∧
    (CompleteSpace Y → ∀ (u : ℕ → ℕ → Y) (b L : ℕ → Y),
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m, dist (u m n) (b m) < ε) →
      (∀ n, Tendsto (fun m => u m n) atTop (𝓝 (L n))) →
      ∃ l, Tendsto L atTop (𝓝 l) ∧ Tendsto b atTop (𝓝 l)) := by
  refine ⟨fun X _ D a h => ?_, fun _ u b L hb hL => double_sequence hb hL⟩
  have ha : a ∈ closure D := Metric.mem_closure_iff.2 fun r hr => by
    obtain ⟨x, hx, hr⟩ := h r hr
    exact ⟨x, hx, by rwa [dist_comm]⟩
  refine ⟨fun f L M => limAt_unique ha, fun _ f g L hf hL => ⟨fun x => ?_, ?_⟩⟩
  · exact Metric.tendsto_atTop.2 fun ε hε => (hf ε hε).imp fun N hN n hn => hN n hn x
  · refine exchange_limits ha (Metric.tendstoUniformly_iff.2 fun ε hε => ?_) hL
    obtain ⟨N, hN⟩ := hf ε hε
    exact eventually_atTop.2 ⟨N, fun n hn x => by rw [dist_comm]; exact hN n hn x⟩

end Arche.Lessons.First.W5Exchange.Limits
