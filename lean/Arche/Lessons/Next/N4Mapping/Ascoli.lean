import Arche.Lessons.Next.N4Mapping.CompactFilms
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Which sets of maps from a compact space to a metric space have a compact closure: the tube lemma with
the functions as places in one direction, a closed set in a compact product in the other.
The distance on `C(K, Y)` is Mathlib's; `CompactFilms.dist_greatest` says that it is the greatest distance of
two values.
-/

open Set Filter Topology

namespace Arche.Lessons.Next.N4Mapping.Ascoli

variable {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [MetricSpace Y]

/-- A common margin at `x` for the maps in `F`. -/
def CommonMargin (F : Set C(K, Y)) (x : K) : Prop :=
  ∀ ε > 0, ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ f ∈ F, dist (f y) (f x) < ε

/-- The values at `x` of the maps in `F`. -/
def values (F : Set C(K, Y)) (x : K) : Set Y := (fun f : C(K, Y) => f x) '' F

/-- `top.mapping.compact-films` (b) for the identity: the value is continuous in the place and the map
together. The space `K` need not be a Hausdorff space. -/
theorem eval_continuous [Nonempty K] : Continuous fun p : K × C(K, Y) => p.2 p.1 :=
  CompactFilms.continuous_iff_film.1 continuous_id

/-- Step 1, condition (i): the tube lemma with the compact set of maps as the second factor. -/
theorem margin_of_compact {F : Set C(K, Y)} (hF : IsCompact (closure F)) (x : K) :
    CommonMargin F x := by
  have : Nonempty K := ⟨x⟩
  intro ε hε
  let O : Set (K × C(K, Y)) := {p | dist (p.2 p.1) (p.2 x) < ε}
  have hO : IsOpen O := isOpen_lt
    (eval_continuous.dist (eval_continuous.comp (continuous_const.prodMk continuous_snd)))
    continuous_const
  have hsub : ({x} : Set K) ×ˢ closure F ⊆ O := by
    rintro ⟨y, f⟩ ⟨hy, -⟩
    obtain rfl : y = x := hy
    simpa [O] using hε
  obtain ⟨U, V, hU, -, hxU, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton hF hO hsub
  exact ⟨U, hU, hxU rfl, fun y hy f hf => hUV (mk_mem_prod hy (hV (subset_closure hf)))⟩

/-- Step 1, condition (ii): the values of the closure are a compact set. -/
theorem values_of_compact {F : Set C(K, Y)} (hF : IsCompact (closure F)) (x : K) :
    IsCompact (closure (values F x)) := by
  have : Nonempty K := ⟨x⟩
  have hc : IsCompact (values (closure F) x) :=
    hF.image (eval_continuous.comp (continuous_const.prodMk continuous_id))
  exact hc.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) hc.isClosed)

/-- The closure of `F` in the product: all lists of values that are limits for the product topology.
The product of the closures of the `F(x)` is closed, so this is also the closure in that product. -/
def G (F : Set C(K, Y)) : Set (K → Y) := closure ((fun f : C(K, Y) => (f : K → Y)) '' F)

omit [CompactSpace K] in
/-- Step 2: `G` lies in the product of the closures. -/
theorem G_subset (F : Set C(K, Y)) : G F ⊆ univ.pi fun x => closure (values F x) := by
  apply closure_minimal _ (isClosed_set_pi fun _ _ => isClosed_closure)
  rintro _ ⟨f, hf, rfl⟩ x -
  exact subset_closure ⟨f, hf, rfl⟩

omit [CompactSpace K] in
/-- Step 2: `G` is compact, by Tychonoff's theorem. -/
theorem G_compact {F : Set C(K, Y)} (h : ∀ x, IsCompact (closure (values F x))) :
    IsCompact (G F) :=
  (isCompact_univ_pi h).of_isClosed_subset isClosed_closure (G_subset F)

omit [CompactSpace K] in
/-- Step 2: the common margin passes from `F` to `G`, with `≤ ε`. -/
theorem G_margin {F : Set C(K, Y)} {x : K} (h : CommonMargin F x) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ g ∈ G F, dist (g y) (g x) ≤ ε := by
  obtain ⟨U, hU, hx, hF⟩ := h ε hε
  refine ⟨U, hU, hx, fun y hy => ?_⟩
  have hc : IsClosed {g : K → Y | dist (g y) (g x) ≤ ε} :=
    isClosed_le ((continuous_apply y).dist (continuous_apply x)) continuous_const
  exact fun g hg => closure_minimal (by rintro _ ⟨f, hf, rfl⟩; exact (hF y hy f hf).le) hc hg

omit [CompactSpace K] in
/-- Step 2: each member of `G` is continuous. -/
theorem G_continuous {F : Set C(K, Y)} (h : ∀ x, CommonMargin F x) {g : K → Y} (hg : g ∈ G F) :
    Continuous g := by
  rw [Metric.continuous_iff']
  intro x ε hε
  obtain ⟨U, hU, hx, hG⟩ := G_margin (h x) (half_pos hε)
  filter_upwards [hU.mem_nhds hx] with y hy
  linarith [hG y hy g hg]

/-- The members of `G` as members of `C(K, Y)`. -/
def lift {F : Set C(K, Y)} (h : ∀ x, CommonMargin F x) (g : G F) : C(K, Y) :=
  ⟨g.1, G_continuous h g.2⟩

/-- Step 3, the main direction: closeness at finitely many places gives closeness for `D`. -/
theorem lift_continuous {F : Set C(K, Y)} (h : ∀ x, CommonMargin F x) :
    Continuous (lift h) := by
  rw [Metric.continuous_iff']
  intro g ε hε
  choose U hU hx hG using fun x => G_margin (h x) (show 0 < ε / 4 by linarith)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  have near : ∀ᶠ k : G F in 𝓝 g, ∀ x ∈ s, dist (k.1 x) (g.1 x) < ε / 4 := by
    rw [Finset.eventually_all]
    intro x _
    exact Metric.continuous_iff'.1 (show Continuous fun k : G F => k.1 x from
      (continuous_apply x).comp continuous_subtypeVal) g _ (by linarith)
  filter_upwards [near] with k hk
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by linarith : (0 : ℝ) ≤ 3 * ε / 4)).2 fun y => ?_)
    (by linarith : 3 * ε / 4 < ε)
  obtain ⟨x, hxs, hy⟩ := mem_iUnion₂.1 (hs (mem_univ y))
  change dist (k.1 y) (g.1 y) ≤ _
  have h1 := hG x y hy k.1 k.2
  have h2 := hG x y hy g.1 g.2
  rw [dist_comm] at h2
  linarith [hk x hxs, dist_triangle4 (k.1 y) (k.1 x) (g.1 x) (g.1 y)]

/-- Step 3: on `G` the product topology and the topology of the distance agree. -/
theorem topologies_agree {F : Set C(K, Y)} (h : ∀ x, CommonMargin F x) :
    IsInducing (lift h) := by
  have coord : Continuous fun f : C(K, Y) => (f : K → Y) :=
    continuous_pi fun x => have : Nonempty K := ⟨x⟩; eval_continuous.comp (continuous_const.prodMk continuous_id)
  exact IsInducing.of_comp (lift_continuous h) coord IsInducing.subtypeVal

/-- Step 4: the closure of `F` is compact. -/
theorem compact_of_margin {F : Set C(K, Y)} (h : ∀ x, CommonMargin F x)
    (hv : ∀ x, IsCompact (closure (values F x))) : IsCompact (closure F) := by
  have : CompactSpace (G F) := isCompact_iff_compactSpace.1 (G_compact hv)
  have hc : IsCompact (range (lift h)) := isCompact_range (topologies_agree h).continuous
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal (fun f hf => ?_) hc.isClosed)
  exact ⟨⟨f, subset_closure ⟨f, hf, rfl⟩⟩, rfl⟩

/-- Step 4, the sentence about sequences. -/
theorem subsequence {F : Set C(K, Y)} (h : ∀ x, CommonMargin F x)
    (hv : ∀ x, IsCompact (closure (values F x))) (u : ℕ → C(K, Y)) (hu : ∀ n, u n ∈ F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C(K, Y),
      TendstoUniformly (fun n x => u (φ n) x) g atTop := by
  obtain ⟨g, -, φ, hφ, hg⟩ :=
    (compact_of_margin h hv).tendsto_subseq fun n => subset_closure (hu n)
  exact ⟨φ, hφ, g, ContinuousMap.tendsto_iff_tendstoUniformly.1 hg⟩

/-- `top.mapping.ascoli.proof`. The closure of `F` is compact if and only if (i) `F` has a common margin
at each place and (ii) the values at each place have a compact closure. Then every sequence in `F` has
a uniformly convergent subsequence. For `Y = ℝⁿ` condition (ii) says that the values at each place are
bounded. -/
theorem ascoli [Nonempty K] (F : Set C(K, Y)) :
    (IsCompact (closure F) ↔
      (∀ x, CommonMargin F x) ∧ ∀ x, IsCompact (closure (values F x))) ∧
    ((∀ x, CommonMargin F x) → (∀ x, IsCompact (closure (values F x))) →
      ∀ u : ℕ → C(K, Y), (∀ n, u n ∈ F) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ g : C(K, Y), TendstoUniformly (fun n x => u (φ n) x) g atTop) ∧
    ∀ (n : ℕ) (F' : Set C(K, EuclideanSpace ℝ (Fin n))),
      (∀ x, IsCompact (closure (values F' x))) ↔ ∀ x, Bornology.IsBounded (values F' x) :=
  ⟨⟨fun h => ⟨margin_of_compact h, values_of_compact h⟩, fun h => compact_of_margin h.1 h.2⟩,
    subsequence, fun _ _ => forall_congr' fun _ =>
      ⟨fun h => h.isBounded.subset subset_closure, fun h => h.isCompact_closure⟩⟩

end Arche.Lessons.Next.N4Mapping.Ascoli
