import Arche.Lessons.CoveringDimension.Basic
import Arche.Lessons.CoveringDimension.GeneralPosition
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UnitInterval
import Mathlib.NumberTheory.Real.Irrational

/-!
# The embedding theorem of Menger and Nöbeling

The proof of `top.dimension.embedding.proof`. The choice of points in general position (step 2) is
in `GeneralPosition.lean`.
-/

namespace Arche.Lessons.CoveringDimension.Embedding
open Set Module Metric Topology Filter Basic GeneralPosition
open scoped BoundedContinuousFunction

/-- Step 1: a separable metric space is homeomorphic to a subset of the compact space of all
sequences in `[0, 1]`, which has a metric. -/
lemma cube_embedding (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] :
    ∃ (P : Type) (_ : MetricSpace P) (_ : CompactSpace P) (g : X → P), IsEmbedding g := by
  let q := TopologicalSpace.denseSeq X
  let g : X → (ℕ → unitInterval) := fun x j =>
    ⟨min 1 (dist x (q j)), le_min zero_le_one dist_nonneg, min_le_left _ _⟩
  have hg : Continuous g := by
    refine continuous_pi fun j => Continuous.subtype_mk ?_ _
    fun_prop
  have conv : IsInducing g := by
    refine isInducing_iff_nhds.mpr fun x => le_antisymm (hg.tendsto x).le_comap ?_
    refine (nhds_basis_ball.ge_iff).mpr fun ε hε => ?_
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x
      (show 0 < min 1 (ε / 2) by positivity)
    have hj1 := hj.trans_le (min_le_left _ _)
    have hj2 := hj.trans_le (min_le_right _ _)
    have open' : IsOpen {u : ℕ → unitInterval | (u j : ℝ) < min 1 (ε / 2)} :=
      isOpen_lt (continuous_subtypeVal.comp (continuous_apply j)) continuous_const
    refine mem_comap.mpr ⟨_, open'.mem_nhds (show min 1 (dist x (q j)) < _ from
      (min_le_right _ _).trans_lt hj), fun y hy => ?_⟩
    have hy : min 1 (dist y (q j)) < min 1 (ε / 2) := hy
    have h1 : dist y (q j) < ε / 2 := by
      rcases min_lt_iff.mp (hy.trans_le (min_le_right _ _)) with h | h
      · rcases min_lt_iff.mp (hy.trans_le (min_le_left _ _)) with h' | h'
        · exact absurd h' (lt_irrefl _)
        · have := min_eq_right h'.le
          rw [this] at hy
          exact hy.trans_le (min_le_right _ _)
      · exact h
    calc dist y x ≤ dist y (q j) + dist x (q j) := dist_triangle_right _ _ _
      _ < ε := by change dist x (q j) < _ at hj2; linarith
  exact ⟨_, TopologicalSpace.metrizableSpaceMetric (ℕ → unitInterval), inferInstance, g,
    conv.isEmbedding⟩

section maps
variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The maps whose values are at least `δ` apart at points that are not `ε`-close. -/
def G (X F : Type*) [MetricSpace X] [NormedAddCommGroup F] (ε : ℝ) : Set (X →ᵇ F) :=
  {f | ∃ δ > 0, ∀ x x', dist (f x) (f x') < δ → dist x x' < ε}

/-- The maps whose image has a positive distance from `L`. -/
def H (X : Type*) [MetricSpace X] (L : AffineSubspace ℝ F) : Set (X →ᵇ F) :=
  {f | ∃ δ > 0, ∀ x, ∀ y ∈ L, δ ≤ dist (f x) y}

omit [NormedSpace ℝ F] in
/-- Step 4 for `G`. -/
lemma isOpen_G (ε : ℝ) : IsOpen (G X F ε) := by
  refine Metric.isOpen_iff.mpr fun f ⟨δ, hδ, h⟩ => ⟨δ / 3, by positivity, fun g hg => ?_⟩
  have hg : dist g f < δ / 3 := hg
  refine ⟨δ / 3, by positivity, fun x x' hx => h x x' ?_⟩
  have h1 := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f) x).trans_lt hg
  have h2 := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f) x').trans_lt hg
  have h3 := dist_triangle4 (f x) (g x) (g x') (f x')
  rw [dist_comm (f x) (g x)] at h3
  linarith

/-- Step 4 for `H`. -/
lemma isOpen_H (L : AffineSubspace ℝ F) : IsOpen (H X L) := by
  refine Metric.isOpen_iff.mpr fun f ⟨δ, hδ, h⟩ => ⟨δ / 2, by positivity, fun g hg => ?_⟩
  have hg : dist g f < δ / 2 := hg
  refine ⟨δ / 2, by positivity, fun x y hy => ?_⟩
  have h1 := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f) x).trans_lt hg
  have h2 := h x y hy
  have h3 := dist_triangle (f x) (g x) y
  rw [dist_comm (f x) (g x)] at h3
  linarith

/-- The covering of step 3: small sets with small images, none of them empty. -/
lemma small_covering [FiniteDimensional ℝ F] (hX : TotallyBounded (univ : Set X)) {m : ℕ}
    (hdim : CovLE X m) (f : X →ᵇ F) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ (r : ℕ) (V : Fin r → Set X), (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      (∀ i, (V i).Nonempty) ∧ OrdLE m V ∧
      ∀ i, ∀ x ∈ V i, ∀ y ∈ V i, dist x y < η ∧ dist (f x) (f y) < ε := by
  classical
  have proper := FiniteDimensional.proper ℝ F
  obtain ⟨s, hs, hsc⟩ := Metric.totallyBounded_iff.mp hX (η / 2) (by positivity)
  obtain ⟨t, ht, htc⟩ := Metric.totallyBounded_iff.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure f.isBounded_range.closure).totallyBounded
    (ε / 2) (by positivity)
  have := hs.to_subtype
  have := ht.to_subtype
  obtain ⟨V, hV, ho⟩ := hdim.exists_shrinking (ι := s × t)
    (U := fun i => ball i.1.1 (η / 2) ∩ f ⁻¹' ball i.2.1 (ε / 2))
    (fun i => isOpen_ball.inter (isOpen_ball.preimage f.continuous)) fun x => by
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hsc (mem_univ x))
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (htc (subset_closure (mem_range_self x)))
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hxa, hxb⟩
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // (V i).Nonempty}
  have inj : Function.Injective fun a : Fin r => (e.symm a).1 :=
    Subtype.val_injective.comp e.symm.injective
  refine ⟨r, fun a => V (e.symm a).1, fun a => hV.isOpen _, fun x => ?_, fun a => (e.symm a).2,
    fun x => ?_, fun a x hx y hy => ?_⟩
  · obtain ⟨i, hi⟩ := hV.cover x
    exact ⟨e ⟨i, x, hi⟩, by simpa using hi⟩
  · rw [← inj.encard_image]
    refine (encard_le_encard ?_).trans (ho x)
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  · obtain ⟨h1, h2⟩ := hV.sub _ hx
    obtain ⟨h3, h4⟩ := hV.sub _ hy
    have h5 := dist_triangle_right x y (e.symm a).1.1.1
    have h6 := dist_triangle_right (f x) (f y) (e.symm a).1.2.1
    rw [mem_ball] at h1 h3
    rw [mem_preimage, mem_ball] at h2 h4
    constructor <;> linarith

/-- The functions `φ i` of step 3: they are positive exactly on `V i` and have the sum `1`. -/
lemma weights {r : ℕ} (V : Fin r → Set X) (hV : ∀ i, IsOpen (V i)) (hc : ∀ x, ∃ i, x ∈ V i) :
    ∃ φ : Fin r → X → ℝ, (∀ i, Continuous (φ i)) ∧ (∀ i x, 0 ≤ φ i x) ∧
      (∀ x, ∑ i, φ i x = 1) ∧ ∀ i x, x ∉ V i → φ i x = 0 := by
  classical
  let d : Fin r → X → ℝ := fun i x => if V i = univ then 1 else infDist x (V i)ᶜ
  have cont (i) : Continuous (d i) := by
    by_cases h : V i = univ
    · simpa [d, h] using continuous_const
    · simpa [d, h] using continuous_infDist_pt (V i)ᶜ
  have nonneg (i x) : 0 ≤ d i x := by
    by_cases h : V i = univ <;> simp [d, h, infDist_nonneg]
  have pos (i x) (hx : x ∈ V i) : 0 < d i x := by
    by_cases h : V i = univ
    · simp [d, h]
    · simpa [d, h] using ((hV i).isClosed_compl.notMem_iff_infDist_pos
        (nonempty_compl.mpr h)).mp (not_not.mpr hx)
  have zero (i x) (hx : x ∉ V i) : d i x = 0 := by
    have h : V i ≠ univ := fun h => hx (h ▸ mem_univ x)
    simpa [d, h] using infDist_zero_of_mem (show x ∈ (V i)ᶜ from hx)
  have sum (x) : 0 < ∑ i, d i x := by
    obtain ⟨i, hi⟩ := hc x
    exact Finset.sum_pos' (fun j _ => nonneg j x) ⟨i, Finset.mem_univ i, pos i x hi⟩
  refine ⟨fun i x => d i x / ∑ j, d j x, fun i => (cont i).div₀
    (continuous_finsetSum _ fun j _ => cont j) fun x => (sum x).ne',
    fun i x => div_nonneg (nonneg i x) (sum x).le, fun x => ?_,
    fun i x hx => by simp [zero i x hx]⟩
  rw [← Finset.sum_div, div_self (sum x).ne']

/-- A finite number of positive bounds has a common positive lower bound. -/
lemma common_bound {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (mono : ∀ i a b, b ≤ a → P i a → P i b) (h : ∀ i, ∃ δ > 0, P i δ) : ∃ δ > 0, ∀ i, P i δ := by
  have ev (i) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P i δ := by
    obtain ⟨a, ha, hP⟩ := h i
    filter_upwards [Ioc_mem_nhdsGT ha] with b hb using mono i a b hb.2 hP
  obtain ⟨δ, h1, h2⟩ := ((eventually_all.mpr ev).and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, h1⟩

omit [NormedSpace ℝ F] in
/-- Two disjoint sets, one compact and one closed, have a positive distance. -/
lemma gap {A B : Set F} (hA : IsCompact A) (hB : IsClosed B) (h : Disjoint A B) :
    ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y := by
  obtain ⟨δ, h0, h1⟩ := Metric.exists_pos_forall_lt_edist hA hB h
  refine ⟨δ, h0, fun x hx y hy => ?_⟩
  have := h1 x hx y hy
  rw [eDist_nnDist, ENNReal.coe_lt_coe] at this
  exact_mod_cast this.le

/-- Step 3: the maps in `G ε ∩ H L` are dense. -/
lemma dense_good [FiniteDimensional ℝ F] {n : ℕ} (hF : finrank ℝ F = 2 * n + 1)
    (hX : TotallyBounded (univ : Set X)) (hdim : CovLE X (n + 1)) {η : ℝ} (hη : 0 < η)
    (L : AffineSubspace ℝ F) (hL : finrank ℝ L.direction = n) : Dense (G X F η ∩ H X L) := by
  classical
  refine Metric.dense_iff.mpr fun f ε' hε' => ?_
  obtain ⟨ε, hε, hεε⟩ : ∃ ε > 0, 2 * ε < ε' := ⟨ε' / 3, by positivity, by linarith⟩
  obtain ⟨r, V, hV, hc, hne, hord, hsmall⟩ := small_covering hX hdim f hη hε
  choose z hz using hne
  obtain ⟨p, hp, hK, hKL⟩ := general_position hF L hL (fun i => ball (f (z i)) ε)
    (fun i => isOpen_ball) fun i => nonempty_ball.mpr hε
  obtain ⟨φ, φc, φ0, φ1, φz⟩ := weights V hV hc
  let g : X → F := fun x => ∑ i, φ i x • p i
  have near (x) : dist (g x) (f x) < 2 * ε := by
    let T := Finset.univ.filter fun i => x ∈ V i
    have off (i) (_ : i ∈ Finset.univ) (hi : i ∉ T) : φ i x = 0 := φz i x (by simpa [T] using hi)
    have e : g x = ∑ i ∈ T, φ i x • p i :=
      (Finset.sum_subset (Finset.subset_univ T) fun i h hi => by simp [off i h hi]).symm
    have e1 : ∑ i ∈ T, φ i x = 1 := by
      rw [← φ1 x]; exact Finset.sum_subset (Finset.subset_univ T) off
    rw [e]
    refine (convex_ball (f x) (2 * ε)).sum_mem (fun i _ => φ0 i x) e1 fun i hi => ?_
    have h1 := (hsmall i _ (hz i) x (by simpa [T] using hi)).2
    have h2 : dist (p i) (f (z i)) < ε := hp i
    have h3 := dist_triangle (p i) (f (z i)) (f x)
    rw [mem_ball]
    linarith
  have gc : Continuous g := continuous_finsetSum _ fun i _ => (φc i).smul continuous_const
  let g' : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup g gc (2 * ε + ‖f‖) fun x => by
    have h1 := near x
    have h2 := f.norm_coe_le_norm x
    have h3 := norm_le_norm_sub_add (g x) (f x)
    rw [← dist_eq_norm] at h3
    linarith
  -- the sets `I(x)` and `g(x) ∈ K_{I(x)}`
  let I : X → Finset (Fin r) := fun x => Finset.univ.filter fun i => x ∈ V i
  have cardI (x) : (I x).card ≤ n + 1 := by
    have := hord x
    rw [show {i | x ∈ V i} = (I x : Set (Fin r)) by ext; simp [I],
      encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have memK (x) : g x ∈ K p (I x) :=
    ⟨fun i => φ i x, fun i => φ0 i x, φ1 x, fun i hi => φz i x (by simpa [I] using hi), rfl⟩
  obtain ⟨δ, hδ, hsep⟩ := common_bound
    (ι := {q : Finset (Fin r) × Finset (Fin r) //
      Disjoint q.1 q.2 ∧ q.1.card ≤ n + 1 ∧ q.2.card ≤ n + 1})
    (P := fun q δ => ∀ x ∈ K p q.1.1, ∀ y ∈ K p q.1.2, δ ≤ dist x y)
    (fun q a b hab h x hx y hy => hab.trans (h x hx y hy))
    fun q => gap (isCompact_K p _) (isCompact_K p _).isClosed (hK _ _ q.2.1 q.2.2.1 q.2.2.2)
  obtain ⟨δ', hδ', hsep'⟩ := common_bound (ι := {q : Finset (Fin r) // q.card ≤ n + 1})
    (P := fun q δ => ∀ x ∈ K p q.1, ∀ y ∈ (L : Set F), δ ≤ dist x y)
    (fun q a b hab h x hx y hy => hab.trans (h x hx y hy))
    fun q => gap (isCompact_K p _) (AffineSubspace.isClosed_of_finiteDimensional L) (hKL _ q.2)
  refine ⟨g', ?_, ⟨δ, hδ, fun x x' hxx => ?_⟩, δ', hδ', fun x y hy =>
    hsep' ⟨I x, cardI x⟩ _ (memK x) y hy⟩
  · exact ((BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => (near x).le).trans_lt hεε
  · have nd : ¬ Disjoint (I x) (I x') := fun hd =>
      absurd hxx (not_lt.mpr (hsep ⟨(I x, I x'), hd, cardI x, cardI x'⟩ _ (memK x) _ (memK x')))
    obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp nd
    exact (hsmall i x (by simpa [I] using hi) x' (by simpa [I] using hi')).1

end maps

/-- The affine subspace of all points with given values at the coordinates in `J`. -/
def slab {N : ℕ} (J : Finset (Fin N)) (q : Fin N → ℝ) : AffineSubspace ℝ (Fin N → ℝ) :=
  AffineSubspace.mk' q (⨅ i ∈ (J : Set (Fin N)), (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ).ker)

lemma mem_slab {N : ℕ} {J : Finset (Fin N)} {q x : Fin N → ℝ} (h : ∀ i ∈ J, x i = q i) :
    x ∈ slab J q := by
  simp only [slab, AffineSubspace.mem_mk', Submodule.mem_iInf, LinearMap.mem_ker]
  intro i hi
  simp [h i hi]

lemma finrank_slab {n : ℕ} {J : Finset (Fin (2 * n + 1))} (hJ : J.card = n + 1)
    (q : Fin (2 * n + 1) → ℝ) : finrank ℝ (slab J q).direction = n := by
  classical
  rw [slab, AffineSubspace.direction_mk']
  rw [(LinearMap.iInfKerProjEquiv ℝ (fun _ : Fin (2 * n + 1) => ℝ)
    (I := ((Jᶜ : Finset _) : Set (Fin (2 * n + 1)))) (J := (J : Set _))
    (by rw [Finset.disjoint_coe]; exact disjoint_compl_left) (by simp)).finrank_eq,
    finrank_pi]
  have := Finset.card_compl J
  rw [hJ, Fintype.card_fin] at this
  rw [show Fintype.card ((Jᶜ : Finset (Fin (2 * n + 1))) : Set (Fin (2 * n + 1))) = Jᶜ.card from
    Fintype.card_coe Jᶜ, this]
  omega

lemma totallyBounded_subset {P : Type*} [MetricSpace P] [CompactSpace P] (S : Set P) :
    TotallyBounded (univ : Set S) := by
  rw [← totallyBounded_image_iff isUniformEmbedding_subtypeVal.isUniformInducing]
  exact isCompact_univ.totallyBounded.subset (subset_univ _)

/-- Step 5 for totally bounded spaces. -/
lemma totallyBounded_case {n : ℕ} {X : Type*} [MetricSpace X] (hX : TotallyBounded (univ : Set X))
    (hdim : CovLE X (n + 1)) : ∃ f : X → (Fin (2 * n + 1) → ℝ), IsEmbedding f ∧
      ∀ x, {i | ∃ q : ℚ, f x i = q}.encard ≤ n := by
  classical
  let A := {J : Finset (Fin (2 * n + 1)) // J.card = n + 1} × (Fin (2 * n + 1) → ℚ)
  let L : A → AffineSubspace ℝ (Fin (2 * n + 1) → ℝ) := fun a => slab a.1.1 fun i => a.2 i
  have dG (k : ℕ) (a : A) := dense_good (F := Fin (2 * n + 1) → ℝ) (by simp) hX hdim
    (show (0 : ℝ) < 1 / (k + 1) by positivity) (L a) (finrank_slab a.1.2 _)
  have dense := dense_iInter_of_isOpen (fun b : ℕ × A => (isOpen_G (X := X) _).inter (isOpen_H _))
    fun b => dG b.1 b.2
  obtain ⟨f, hf⟩ := dense.nonempty
  rw [mem_iInter] at hf
  obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq
    (show n + 1 ≤ (Finset.univ : Finset (Fin (2 * n + 1))).card by simp; omega)
  have good (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ x x', dist (f x) (f x') < δ → dist x x' < ε := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, h0, h1⟩ := (hf (k, ⟨J, hJ⟩, 0)).1
    exact ⟨δ, h0, fun x x' h => (h1 x x' h).trans hk⟩
  refine ⟨f, IsInducing.isEmbedding (isInducing_iff_nhds.mpr fun x =>
    le_antisymm (f.continuous.tendsto x).le_comap ?_), fun x => ?_⟩
  · refine nhds_basis_ball.ge_iff.mpr fun ε hε => ?_
    obtain ⟨δ, h0, h1⟩ := good ε hε
    exact mem_comap.mpr ⟨_, ball_mem_nhds _ h0, fun y hy => h1 y x hy⟩
  · by_contra! h
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ {i | ∃ q : ℚ, f x i = q}.encard := by
      push_cast; exact Order.add_one_le_of_lt h
    obtain ⟨T, hT, hc⟩ := exists_subset_encard_eq h1
    have hc' : T.toFinset.card = n + 1 := by
      rw [encard_eq_coe_toFinset_card] at hc; exact_mod_cast hc
    choose! q hq using hT
    obtain ⟨δ, h0, h2⟩ := (hf (0, ⟨T.toFinset, hc'⟩, q)).2
    have := h2 x (f x) (mem_slab fun i hi => hq (by simpa using hi))
    rw [dist_self] at this
    linarith

/-- top.dimension.embedding.proof -/
theorem embedding (n : ℕ) (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hdim : CovLE X (n + 1)) : ∃ f : X → (Fin (2 * n + 1) → ℝ), IsEmbedding f ∧
      ∀ x, {i | ∃ q : ℚ, f x i = q}.encard ≤ n := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨fun x => h.elim x, .of_subsingleton _, fun x => h.elim x⟩
  -- Step 1: change the metric.
  obtain ⟨P, _, _, g, hg⟩ := cube_embedding X
  let e : X ≃ₜ range g := hg.toHomeomorph
  obtain ⟨f, hf, h⟩ := totallyBounded_case (totallyBounded_subset (range g)) (hdim.homeomorph e)
  exact ⟨f ∘ e, hf.comp e.isEmbedding, fun x => h (e x)⟩

/-- top.dimension.embedding, the remark on `n = 0`. -/
theorem embedding_zero (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hdim : CovLE X 1) : ∃ f : X → ℝ, IsEmbedding f ∧ ∀ x, Irrational (f x) := by
  obtain ⟨f, hf, h⟩ := embedding 0 X hdim
  refine ⟨fun x => f x 0, (Homeomorph.funUnique (Fin 1) ℝ).isEmbedding.comp hf, fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := hx
  have h0 := h x
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h0
  exact (h0 ▸ (show (0 : Fin 1) ∈ {i | ∃ q : ℚ, f x i = q} from ⟨q, hq.symm⟩) :
    (0 : Fin 1) ∈ (∅ : Set _))

/-- top.dimension.embedding, the remark on `n = 1`. -/
theorem embedding_one (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hdim : CovLE X 2) : ∃ f : X → (Fin 3 → ℝ), IsEmbedding f :=
  (embedding 1 X hdim).imp fun _ h => h.1

end Arche.Lessons.CoveringDimension.Embedding
