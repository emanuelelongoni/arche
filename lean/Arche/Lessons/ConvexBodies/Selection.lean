import Arche.Lessons.Contractions.ArzelaAscoli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

open Set Metric Filter Topology
open scoped Pointwise
namespace Arche.Lessons.ConvexBodies.Selection

/-- The space `ℝⁿ` with the Euclidean length. -/
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {K L : Set (V n)} {R : ℝ}

/-! The Hausdorff distance of Mathlib is the least number of the definition. -/

lemma subset_thick (hL : IsCompact L) (hn : L.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    K ⊆ L + r • closedBall (0 : V n) 1 ↔ ∀ x ∈ K, infDist x L ≤ r := by
  rw [smul_closedBall _ _ zero_le_one, smul_zero, mul_one, Real.norm_of_nonneg hr]
  refine forall₂_congr fun x _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨y, hy, b, hb, rfl⟩
    refine (infDist_le_dist_of_mem hy).trans ?_
    simpa [dist_eq_norm] using hb
  · obtain ⟨y, hy, e⟩ := hL.exists_infDist_eq_dist hn x
    exact ⟨y, hy, x - y, by simpa [← dist_eq_norm, ← e] using h, add_sub_cancel y x⟩

lemma hausdorff_least (hK : IsCompact K) (nK : K.Nonempty) (hL : IsCompact L) (nL : L.Nonempty) :
    IsLeast {r : ℝ | 0 ≤ r ∧ (∀ x ∈ K, infDist x L ≤ r) ∧ ∀ x ∈ L, infDist x K ≤ r}
      (hausdorffDist K L) := by
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded nK nL hK.isBounded hL.isBounded
  refine ⟨⟨hausdorffDist_nonneg, fun x hx => infDist_le_hausdorffDist_of_mem hx fin,
    fun x hx => ?_⟩, fun r h => hausdorffDist_le_of_infDist h.1 h.2.1 h.2.2⟩
  rw [hausdorffDist_comm]
  exact infDist_le_hausdorffDist_of_mem hx (by rwa [hausdorffEDist_comm])

/-! Step 1. The distance functions on the ball `RB`. -/

/-- The function `f_k` for the set `K`, on the ball with the radius `R`. -/
noncomputable def f (K : Set (V n)) (x : closedBall (0 : V n) R) : ℝ := infDist (x : V n) K

lemma f_lipschitz (hK : IsCompact K) (nK : K.Nonempty) (x x' : closedBall (0 : V n) R) :
    f K x ≤ dist x x' + f K x' := by
  obtain ⟨y, hy, e⟩ := hK.exists_infDist_eq_dist nK (x' : V n)
  calc f K x ≤ dist (x : V n) y := infDist_le_dist_of_mem hy
    _ ≤ dist (x : V n) x' + dist (x' : V n) y := dist_triangle _ _ _
    _ = _ := by rw [f, e]; rfl

lemma f_dist (hK : IsCompact K) (nK : K.Nonempty) (x x' : closedBall (0 : V n) R) :
    dist (f K x) (f K x') ≤ dist x x' := by
  rw [Real.dist_eq, abs_sub_le_iff]
  have h := f_lipschitz hK nK x x'
  have h' := f_lipschitz hK nK x' x
  rw [dist_comm x' x] at h'
  constructor <;> linarith

lemma f_bound (nK : K.Nonempty) (hR : K ⊆ closedBall 0 R) (x : closedBall (0 : V n) R) :
    dist (f K x) 0 ≤ 2 * R := by
  obtain ⟨y, hy⟩ := nK
  have h1 : dist (x : V n) 0 ≤ R := x.2
  have h2 : dist y 0 ≤ R := hR hy
  rw [Real.dist_eq, sub_zero, f, abs_of_nonneg infDist_nonneg]
  linarith [infDist_le_dist_of_mem (x := (x : V n)) hy, dist_triangle_right (x : V n) y 0]

/-- A subsequence of the distance functions converges uniformly. -/
lemma select {S : ℕ → Set (V n)} (hc : ∀ k, IsCompact (S k)) (hn : ∀ k, (S k).Nonempty)
    (hR : ∀ k, S k ⊆ closedBall 0 R) :
    ∃ (φ : ℕ → ℕ) (g : C(closedBall (0 : V n) R, ℝ)), StrictMono φ ∧
      TendstoUniformly (fun k => f (S (φ k))) g atTop := by
  have : Nonempty (closedBall (0 : V n) R) := let ⟨x, hx⟩ := hn 0; ⟨⟨x, hR 0 hx⟩⟩
  exact Contractions.ArzelaAscoli.extract (fun k => f (S k)) (fun k => f_bound (hn k) (hR k))
    fun ε he => ⟨ε, he, fun k x y h => (f_dist (hc k) (hn k) x y).trans h.le⟩

/-! Step 2. The zeros of the limit. -/

/-- The set of the zeros of the limit. -/
def zeros (g : C(closedBall (0 : V n) R, ℝ)) : Set (V n) := Subtype.val '' {x | g x = 0}

lemma zeros_compact (g : C(closedBall (0 : V n) R, ℝ)) : IsCompact (zeros g) :=
  (isClosed_eq g.continuous continuous_const).isCompact.image continuous_subtypeVal

/-- Limits of points of the sets are zeros of the limit function. -/
lemma limit_mem {S : ℕ → Set (V n)} {g : C(closedBall (0 : V n) R, ℝ)}
    (hg : TendstoUniformly (fun k => f (S k)) g atTop) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x : ℕ → closedBall (0 : V n) R} (hx : ∀ j, (x j : V n) ∈ S (ψ j)) {y : closedBall (0 : V n) R}
    (hy : Tendsto x atTop (𝓝 y)) : g y = 0 := by
  have h1 : Tendsto (fun j => g (x j)) atTop (𝓝 (g y)) := (g.continuous.tendsto y).comp hy
  have h2 : Tendsto (fun j => g (x j)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop'.mpr fun ε he => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hψ.eventually (Metric.tendstoUniformly_iff.mp hg ε he))
    refine ⟨N, fun j hj => ?_⟩
    have := hN j hj.le (x j)
    rwa [show f (S (ψ j)) (x j) = 0 from infDist_zero_of_mem (hx j)] at this
  exact tendsto_nhds_unique h1 h2

lemma zeros_nonempty {S : ℕ → Set (V n)} {g : C(closedBall (0 : V n) R, ℝ)}
    (hg : TendstoUniformly (fun k => f (S k)) g atTop) (hn : ∀ k, (S k).Nonempty)
    (hR : ∀ k, S k ⊆ closedBall 0 R) : (zeros g).Nonempty := by
  choose x hx using hn
  obtain ⟨y, ψ, hψ, hy⟩ := CompactSpace.tendsto_subseq
    (fun k => (⟨x k, hR k (hx k)⟩ : closedBall (0 : V n) R))
  exact ⟨y, y, limit_mem hg hψ.tendsto_atTop (fun j => hx (ψ j)) hy, rfl⟩

/-- The distance function of a convex set is convex. -/
lemma dist_convex (hK : IsCompact K) (nK : K.Nonempty) (cv : Convex ℝ K) (x x' : V n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    infDist (s • x + t • x') K ≤ s * infDist x K + t * infDist x' K := by
  obtain ⟨y, hy, e⟩ := hK.exists_infDist_eq_dist nK x
  obtain ⟨y', hy', e'⟩ := hK.exists_infDist_eq_dist nK x'
  calc infDist (s • x + t • x') K ≤ dist (s • x + t • x') (s • y + t • y') :=
        infDist_le_dist_of_mem (cv hy hy' hs ht hst)
    _ = ‖s • (x - y) + t • (x' - y')‖ := by
        rw [dist_eq_norm]
        congr 1
        module
    _ ≤ ‖s • (x - y)‖ + ‖t • (x' - y')‖ := norm_add_le _ _
    _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, e, e',
          dist_eq_norm, dist_eq_norm]

lemma zeros_convex {S : ℕ → Set (V n)} {g : C(closedBall (0 : V n) R, ℝ)}
    (hg : TendstoUniformly (fun k => f (S k)) g atTop) (hc : ∀ k, IsCompact (S k))
    (hn : ∀ k, (S k).Nonempty) (cv : ∀ k, Convex ℝ (S k)) (h0 : ∀ x, 0 ≤ g x) :
    Convex ℝ (zeros g) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ s t hs ht hst
  let z : closedBall (0 : V n) R := ⟨_, convex_closedBall (0 : V n) R x.2 x'.2 hs ht hst⟩
  have h : g z ≤ s * g x + t * g x' :=
    le_of_tendsto_of_tendsto (hg.tendsto_at z)
      (((hg.tendsto_at x).const_mul s).add ((hg.tendsto_at x').const_mul t))
      (Eventually.of_forall fun k => dist_convex (hc k) (hn k) (cv k) x x' hs ht hst)
  rw [show g x = 0 from hx, show g x' = 0 from hx', mul_zero, mul_zero, add_zero] at h
  exact ⟨z, le_antisymm h (h0 z), rfl⟩

/-! Step 3. -/

lemma near_sets {S : ℕ → Set (V n)} {g : C(closedBall (0 : V n) R, ℝ)}
    (hg : TendstoUniformly (fun k => f (S k)) g atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ zeros g, infDist x (S k) ≤ ε := by
  filter_upwards [Metric.tendstoUniformly_iff.mp hg ε he] with k hk
  rintro _ ⟨x, hx, rfl⟩
  have h := hk x
  rw [show g x = 0 from hx, dist_comm, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

lemma near_limit {S : ℕ → Set (V n)} {g : C(closedBall (0 : V n) R, ℝ)}
    (hg : TendstoUniformly (fun k => f (S k)) g atTop) (hR : ∀ k, S k ⊆ closedBall 0 R)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ k in atTop, ∀ x ∈ S k, infDist x (zeros g) ≤ ε := by
  by_contra h
  have h' : ∃ᶠ k in atTop, ∃ x ∈ S k, ε < infDist x (zeros g) := by
    simpa only [Filter.Frequently, not_exists, not_and, not_lt] using h
  obtain ⟨ψ, hψ, hx⟩ := extraction_of_frequently_atTop h'
  choose x hxS hxd using hx
  obtain ⟨y, σ, hσ, hy⟩ := CompactSpace.tendsto_subseq
    (fun j => (⟨x j, hR _ (hxS j)⟩ : closedBall (0 : V n) R))
  have hyK : (y : V n) ∈ zeros g :=
    ⟨y, limit_mem (ψ := ψ ∘ σ) (x := fun j => ⟨x (σ j), hR _ (hxS (σ j))⟩) hg
      (hψ.comp hσ).tendsto_atTop (fun j => hxS (σ j)) hy, rfl⟩
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hy ε he).exists
  exact absurd ((infDist_le_dist_of_mem hyK).trans_lt hj) (hxd (σ j)).le.not_gt

/-- The theorem of Blaschke. -/
lemma blaschke {S : ℕ → Set (V n)} (hc : ∀ k, IsCompact (S k)) (hn : ∀ k, (S k).Nonempty)
    (cv : ∀ k, Convex ℝ (S k)) (hR : ∀ k, S k ⊆ closedBall 0 R) :
    ∃ (φ : ℕ → ℕ) (K : Set (V n)), StrictMono φ ∧ IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
      K ⊆ closedBall 0 R ∧ Tendsto (fun k => hausdorffDist (S (φ k)) K) atTop (𝓝 0) := by
  obtain ⟨φ, g, hφ, hg⟩ := select hc hn hR
  have h0 (x) : 0 ≤ g x := ge_of_tendsto' (hg.tendsto_at x) fun _ => infDist_nonneg
  refine ⟨φ, zeros g, hφ, zeros_compact g,
    zeros_convex hg (fun k => hc _) (fun k => hn _) (fun k => cv _) h0,
    zeros_nonempty hg (fun k => hn _) (fun k => hR _), ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  · refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [near_sets hg (half_pos he), near_limit hg (fun k => hR _) (half_pos he)]
      with k h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
    exact (hausdorffDist_le_of_infDist (half_pos he).le h2 h1).trans_lt (half_lt_self he)

/-! The rectangles. -/

/-- The rectangle `[0,1] × [0,c]`. -/
def rect (c : ℝ) : Set (V 2) := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc 0 c}

lemma rect_interior {c : ℝ} (hc : 0 < c) : (interior (rect c)).Nonempty := by
  have c0 (i : Fin 2) : Continuous fun x : V 2 => x i := by fun_prop
  have sub : {x : V 2 | x 0 ∈ Ioo (0 : ℝ) 1} ∩ {x | x 1 ∈ Ioo 0 c} ⊆ rect c := by
    rintro x ⟨h, h'⟩
    exact ⟨Ioo_subset_Icc_self h, Ioo_subset_Icc_self h'⟩
  refine ⟨!₂[1/2, c/2], interior_maximal sub
    ((isOpen_Ioo.preimage (c0 0)).inter (isOpen_Ioo.preimage (c0 1))) ⟨?_, ?_⟩⟩
  · change (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1
    norm_num
  · change c/2 ∈ Ioo 0 c
    constructor <;> linarith

lemma rect_zero_interior : interior (rect 0) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have lim : Tendsto (fun t : ℝ => x + t • (!₂[0, 1] : V 2)) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • (!₂[0, 1] : V 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, hpos⟩ := ((lim.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    self_mem_nhdsWithin).exists
  have h1 := (interior_subset hx).2
  have h2 := ht.2
  simp at h1 h2 hpos
  linarith

lemma rect_dist {c : ℝ} (hc : 0 ≤ c) : hausdorffDist (rect c) (rect 0) ≤ c := by
  refine hausdorffDist_le_of_mem_dist hc (fun x hx => ⟨!₂[x 0, 0], ⟨hx.1, by simp⟩, ?_⟩)
    fun x hx => ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans hc⟩, by simpa using hc⟩
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hx.2.1, hx.2.2]

/-- geo.convex-bodies.selection.proof. The Hausdorff distance is the least number of the
definition, the theorem of Blaschke holds, and the rectangles `[0,1] × [0,1/k]` converge to a
segment. -/
theorem selection (n : ℕ) :
    (∀ K L : Set (V n), IsCompact K → K.Nonempty → IsCompact L → L.Nonempty →
      IsLeast {r : ℝ | 0 ≤ r ∧ (∀ x ∈ K, infDist x L ≤ r) ∧ ∀ x ∈ L, infDist x K ≤ r}
        (hausdorffDist K L) ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ K ⊆ L + r • closedBall (0 : V n) 1 ∧
        L ⊆ K + r • closedBall (0 : V n) 1} (hausdorffDist K L)) ∧
    (∀ (R : ℝ) (S : ℕ → Set (V n)), (∀ k, IsCompact (S k)) → (∀ k, (S k).Nonempty) →
      (∀ k, Convex ℝ (S k)) → (∀ k, S k ⊆ closedBall 0 R) →
      ∃ (φ : ℕ → ℕ) (K : Set (V n)), StrictMono φ ∧ IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
        K ⊆ closedBall 0 R ∧ Tendsto (fun k => hausdorffDist (S (φ k)) K) atTop (𝓝 0)) ∧
    ((∀ k : ℕ, (interior {x : V 2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc 0 (1 / ((k : ℝ) + 1))}).Nonempty) ∧
      interior {x : V 2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0} = ∅ ∧
      Tendsto (fun k : ℕ => hausdorffDist
        {x : V 2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc 0 (1 / ((k : ℝ) + 1))}
        {x : V 2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0}) atTop (𝓝 0)) := by
  have seg : {x : V 2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0} = rect 0 := by
    simp only [rect, Icc_self, mem_singleton_iff]
  refine ⟨fun K L hK nK hL nL => ⟨hausdorff_least hK nK hL nL, ?_⟩,
    fun R S hc hn cv hR => blaschke hc hn cv hR, fun k => rect_interior (by positivity),
    seg ▸ rect_zero_interior, ?_⟩
  · convert hausdorff_least hK nK hL nL using 1
    ext r
    exact and_congr_right fun hr => and_congr (subset_thick hL nL hr) (subset_thick hK nK hr)
  · rw [seg]
    exact squeeze_zero (fun _ => hausdorffDist_nonneg) (fun k => rect_dist (by positivity))
      tendsto_one_div_add_atTop_nhds_zero_nat

end Arche.Lessons.ConvexBodies.Selection
