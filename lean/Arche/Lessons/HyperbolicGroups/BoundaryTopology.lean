import Arche.Lessons.HyperbolicGroups.Boundary
import Arche.Lessons.HyperbolicGroups.Chains
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Algebra.ConstMulAction

/-!
`grp.hyperbolic.boundary-topology`: the product `(ξ|η)_v` of two points of the boundary as an
extended real number, the topology with the sets `N r ξ`, and the action of isometries.
-/

namespace Arche.Lessons.HyperbolicGroups.BoundaryTopology

open Arche.Lessons.HyperbolicGroups Boundary Filter Topology

variable {X : Type*} [MetricSpace X] {δ : ℝ} {h : Hyp X δ} {w : X}

/-- The sequence `x` belongs to the class `ξ`. -/
def Rep (ξ : Bdry h w) (x : ℕ → X) : Prop := ∃ hx, point h w x hx = ξ

/-- The lower limit of `(x i | y j)_v` for `i, j → ∞`. -/
noncomputable def low (v : X) (x y : ℕ → X) : EReal :=
  liminf (fun p : ℕ × ℕ => ((gp (x p.1) (y p.2) v : ℝ) : EReal)) atTop

/-- The upper limit of `(x i | y j)_v` for `i, j → ∞`. -/
noncomputable def high (v : X) (x y : ℕ → X) : EReal :=
  limsup (fun p : ℕ × ℕ => ((gp (x p.1) (y p.2) v : ℝ) : EReal)) atTop

/-- The product `(ξ|η)_v`: the infimum of the lower limits over all sequences in the classes. -/
noncomputable def gpInf (v : X) (ξ η : Bdry h w) : EReal :=
  sInf {p | ∃ x y, Rep ξ x ∧ Rep η y ∧ p = low v x y}

/-- The set `N_r(ξ)`, for the base point `v`. -/
def N (v : X) (r : ℝ) (ξ : Bdry h w) : Set (Bdry h w) := {η | (r : EReal) < gpInf v ξ η}

section Limits
variable {v : X} {x y : ℕ → X} {r : ℝ}

lemma of_lt_low (k : (r : EReal) < low v x y) : ∃ n, ∀ i ≥ n, ∀ j ≥ n, r < gp (x i) (y j) v := by
  obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf k)
  exact ⟨max a b, fun i hi j hj => EReal.coe_lt_coe_iff.mp
    (hab (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩)⟩

lemma le_low (k : ∃ n, ∀ i ≥ n, ∀ j ≥ n, r ≤ gp (x i) (y j) v) : (r : EReal) ≤ low v x y := by
  obtain ⟨n, hn⟩ := k
  exact le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr
    ⟨(n, n), fun p hp => EReal.coe_le_coe_iff.mpr (hn _ hp.1 _ hp.2)⟩)

lemma of_lt_high (k : (r : EReal) < high v x y) :
    ∀ n, ∃ i ≥ n, ∃ j ≥ n, r < gp (x i) (y j) v := fun n => by
  obtain ⟨p, hp, l⟩ := frequently_atTop.mp (frequently_lt_of_lt_limsup (by isBoundedDefault) k) (n, n)
  exact ⟨p.1, hp.1, p.2, hp.2, EReal.coe_lt_coe_iff.mp l⟩

lemma low_le_high (v : X) (x y : ℕ → X) : low v x y ≤ high v x y := liminf_le_limsup
end Limits

lemma rep_exists (ξ : Bdry h w) : ∃ x, Rep ξ x :=
  let ⟨x, hx, e⟩ := point_surj h w ξ; ⟨x, hx, e⟩

lemma rep_unique {ξ η : Bdry h w} {x : ℕ → X} (a : Rep ξ x) (b : Rep η x) : ξ = η := by
  obtain ⟨_, rfl⟩ := a; obtain ⟨_, rfl⟩ := b; rfl

lemma rep_of_same {ξ : Bdry h w} {x y : ℕ → X} (a : Rep ξ x) (hy : ToInfinity w y)
    (s : Same w x y) : Rep ξ y := by
  obtain ⟨hx, rfl⟩ := a; exact ⟨hy, ((point_eq h w hx hy).mpr s).symm⟩

/-- Step 1: two sequences in one class, with independent indices. -/
lemma rep_far {ξ : Bdry h w} {x x' : ℕ → X} (a : Rep ξ x) (b : Rep ξ x') (v : X) (R : ℝ) :
    ∃ n, ∀ i ≥ n, ∀ k ≥ n, R ≤ gp (x i) (x' k) v := by
  obtain ⟨hx, rfl⟩ := a
  obtain ⟨hx', e⟩ := b
  obtain ⟨m, hm⟩ := toInfinity_base w v hx (R + δ)
  obtain ⟨n, hn⟩ := same_base w v ((point_eq h w hx hx').mp e.symm) (R + δ)
  refine ⟨max m n, fun i hi k hk => ?_⟩
  linarith [h.2 (x i) (x' k) (x k) v, le_min (hm i ((le_max_left _ _).trans hi) k
    ((le_max_left _ _).trans hk)) (hn k ((le_max_right _ _).trans hk))]

/-- Step 1: the chain `x i, x' k, y' l, y j`. -/
lemma chain_low {ξ η : Bdry h w} {x x' y y' : ℕ → X} (hx : Rep ξ x) (hx' : Rep ξ x')
    (hy : Rep η y) (hy' : Rep η y') {v : X} {r : ℝ}
    (k : ∀ n, ∃ i ≥ n, ∃ j ≥ n, r ≤ gp (x' i) (y' j) v) :
    ((r - 2 * δ : ℝ) : EReal) ≤ low v x y := by
  obtain ⟨m, hm⟩ := rep_far hx hx' v r
  obtain ⟨n, hn⟩ := rep_far hy' hy v r
  obtain ⟨i', hi', j', hj', l⟩ := k (max m n)
  exact le_low ⟨max m n, fun i hi j hj => Chains.three h
    (hm i ((le_max_left _ _).trans hi) i' ((le_max_left _ _).trans hi')) l
    (hn j' ((le_max_right _ _).trans hj') j ((le_max_right _ _).trans hj))⟩

/-- Step 1 in the form with real bounds: one pair of sequences bounds the product from below. -/
lemma le_gpInf {ξ η : Bdry h w} {x y : ℕ → X} (hx : Rep ξ x) (hy : Rep η y) {v : X} {r : ℝ}
    (k : ∀ n, ∃ i ≥ n, ∃ j ≥ n, r ≤ gp (x i) (y j) v) :
    ((r - 2 * δ : ℝ) : EReal) ≤ gpInf v ξ η := by
  refine le_sInf ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact chain_low ha hx hb hy k

/-- (a), first inequality. -/
lemma gpInf_le {ξ η : Bdry h w} {x y : ℕ → X} (hx : Rep ξ x) (hy : Rep η y) (v : X) :
    gpInf v ξ η ≤ low v x y := sInf_le ⟨x, y, hx, hy, rfl⟩

lemma of_lt_gpInf {ξ η : Bdry h w} {x y : ℕ → X} (hx : Rep ξ x) (hy : Rep η y) {v : X} {r : ℝ}
    (k : (r : EReal) < gpInf v ξ η) : ∃ n, ∀ i ≥ n, ∀ j ≥ n, r < gp (x i) (y j) v :=
  of_lt_low (k.trans_le (gpInf_le hx hy v))

/-- (a), third inequality. -/
lemma high_le {ξ η : Bdry h w} {x y : ℕ → X} (hx : Rep ξ x) (hy : Rep η y) (v : X) :
    high v x y ≤ gpInf v ξ η + ((2 * δ : ℝ) : EReal) := by
  refine EReal.ge_of_forall_gt_iff_ge.mp fun r hr => ?_
  have := le_gpInf hx hy fun n => by
    obtain ⟨i, hi, j, hj, l⟩ := of_lt_high hr n
    exact ⟨i, hi, j, hj, l.le⟩
  have := add_le_add_left this ((2 * δ : ℝ) : EReal)
  rwa [← EReal.coe_add, sub_add_cancel] at this

lemma gpInf_nonneg (v : X) (ξ η : Bdry h w) : 0 ≤ gpInf v ξ η := by
  refine le_sInf ?_
  rintro _ ⟨a, b, -, -, rfl⟩
  exact le_low (r := 0) ⟨0, fun i _ j _ => gp_nonneg _ _ _⟩

/-- (a): the product is infinite only for equal points. -/
lemma gpInf_top {v : X} {ξ η : Bdry h w} : gpInf v ξ η = ⊤ ↔ ξ = η := by
  constructor
  · intro e
    obtain ⟨x, hx, rfl⟩ := point_surj h w ξ
    obtain ⟨y, hy, rfl⟩ := point_surj h w η
    refine (point_eq h w hx hy).mpr (same_base v w fun r => ?_)
    obtain ⟨n, hn⟩ := of_lt_gpInf (r := r) ⟨hx, rfl⟩ ⟨hy, rfl⟩ (e ▸ EReal.coe_lt_top r)
    exact ⟨n, fun i hi => (hn i hi i hi).le⟩
  · rintro rfl
    refine sInf_eq_top.mpr ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    refine (EReal.eq_top_iff_forall_lt _).mpr fun r => ?_
    exact (EReal.coe_lt_coe_iff.mpr (lt_add_one r)).trans_le (le_low (rep_far ha hb v _))

/-- (a): the inequality for three points at infinity. -/
lemma gpInf_hyp (v : X) (ξ η ζ : Bdry h w) :
    min (gpInf v ξ η) (gpInf v η ζ) - (δ : EReal) ≤ gpInf v ξ ζ := by
  refine le_sInf ?_
  rintro _ ⟨x, z, hx, hz, rfl⟩
  obtain ⟨y, hy⟩ := rep_exists η
  refine EReal.ge_of_forall_gt_iff_ge.mp fun r hr => ?_
  have hr := EReal.add_lt_of_lt_sub hr
  rw [← EReal.coe_add] at hr
  obtain ⟨m, hm⟩ := of_lt_gpInf hx hy (hr.trans_le (min_le_left _ _))
  obtain ⟨n, hn⟩ := of_lt_gpInf hy hz (hr.trans_le (min_le_right _ _))
  refine le_low ⟨max m n, fun i hi k hk => ?_⟩
  linarith [h.2 (x i) (z k) (y (max m n)) v, le_min
    (hm i ((le_max_left _ _).trans hi) (max m n) (le_max_left _ _)).le
    (hn (max m n) (le_max_right _ _) k ((le_max_right _ _).trans hk)).le]

lemma gpInf_lt {v : X} {ξ η ζ : Bdry h w} {r : ℝ} (a : (r : EReal) < gpInf v ξ η)
    (b : (r : EReal) < gpInf v η ζ) : ((r - δ : ℝ) : EReal) < gpInf v ξ ζ := by
  obtain ⟨s, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_min a b)
  refine lt_of_lt_of_le ?_ ((EReal.sub_le_sub h2.le le_rfl).trans (gpInf_hyp v ξ η ζ))
  rw [← EReal.coe_sub]
  exact EReal.coe_lt_coe_iff.mpr (sub_lt_sub_right (EReal.coe_lt_coe_iff.mp h1) _)

lemma gpInf_comm (v : X) (ξ η : Bdry h w) : gpInf v ξ η = gpInf v η ξ := by
  suffices H : ∀ ξ η : Bdry h w, gpInf v ξ η ≤ gpInf v η ξ from le_antisymm (H _ _) (H _ _)
  intro ξ η
  refine le_sInf ?_
  rintro _ ⟨y, x, hy, hx, rfl⟩
  refine EReal.ge_of_forall_gt_iff_ge.mp fun r hr => ?_
  obtain ⟨n, hn⟩ := of_lt_gpInf hx hy hr
  exact le_low ⟨n, fun j hj i hi => by rw [gp_comm]; exact (hn i hi j hj).le⟩

/-- Step 2: another base point changes the product by at most the distance. -/
lemma gpInf_base (u v : X) (ξ η : Bdry h w) :
    gpInf u ξ η ≤ gpInf v ξ η + ((dist u v : ℝ) : EReal) := by
  refine EReal.ge_of_forall_gt_iff_ge.mp fun r hr => ?_
  have : ((r - dist u v : ℝ) : EReal) ≤ gpInf v ξ η := by
    refine le_sInf ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    obtain ⟨n, hn⟩ := of_lt_gpInf hx hy hr
    exact le_low ⟨n, fun i hi j hj => by
      linarith [hn i hi j hj, (abs_le.mp (gp_base (x i) (y j) u v)).2]⟩
  have := add_le_add_left this ((dist u v : ℝ) : EReal)
  rwa [← EReal.coe_add, sub_add_cancel] at this

lemma N_anti {v : X} {r s : ℝ} (le : r ≤ s) (ξ : Bdry h w) : N v s ξ ⊆ N v r ξ :=
  fun _ k => (EReal.coe_le_coe_iff.mpr le).trans_lt k

lemma mem_N_self (v : X) (r : ℝ) (ξ : Bdry h w) : ξ ∈ N v r ξ := by
  change (r : EReal) < gpInf v ξ ξ; rw [gpInf_top.mpr rfl]; exact EReal.coe_lt_top r

/-- Step 2: the sets `N_r` for two base points. -/
lemma N_base (u v : X) (r : ℝ) (ξ : Bdry h w) : N u (r + dist u v) ξ ⊆ N v r ξ := by
  intro η k
  obtain ⟨s, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp k
  have := (EReal.sub_le_of_le_add (h2.le.trans (gpInf_base u v ξ η)))
  rw [← EReal.coe_sub] at this
  exact (EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp h1])).trans_le this

/-- Step 2: the topology of the boundary. -/
instance : TopologicalSpace (Bdry h w) where
  IsOpen U := ∀ ξ ∈ U, ∃ r : ℝ, 0 ≤ r ∧ N w r ξ ⊆ U
  isOpen_univ _ _ := ⟨0, le_rfl, Set.subset_univ _⟩
  isOpen_inter U V hU hV ξ hξ := by
    obtain ⟨r, r0, hr⟩ := hU ξ hξ.1
    obtain ⟨s, _, hs⟩ := hV ξ hξ.2
    exact ⟨max r s, r0.trans (le_max_left _ _), Set.subset_inter
      ((N_anti (le_max_left _ _) ξ).trans hr) ((N_anti (le_max_right _ _) ξ).trans hs)⟩
  isOpen_sUnion F hF ξ hξ := by
    let ⟨U, hU, k⟩ := hξ; let ⟨r, r0, hr⟩ := hF U hU ξ k
    exact ⟨r, r0, hr.trans (Set.subset_sUnion_of_mem hU)⟩

/-- (b): the open sets can be described with any base point. -/
lemma isOpen_iff (v : X) {U : Set (Bdry h w)} :
    IsOpen U ↔ ∀ ξ ∈ U, ∃ r : ℝ, 0 ≤ r ∧ N v r ξ ⊆ U :=
  forall₂_congr fun ξ _ =>
    ⟨fun ⟨r, r0, hr⟩ => ⟨r + dist v w, by positivity, (N_base v w r ξ).trans hr⟩,
      fun ⟨r, r0, hr⟩ => ⟨r + dist w v, by positivity, (N_base w v r ξ).trans hr⟩⟩

/-- (b): each `N_r(ξ)` is a neighbourhood of `ξ`. -/
lemma N_mem (v : X) (r : ℝ) (ξ : Bdry h w) : N v r ξ ∈ 𝓝 ξ := by
  refine mem_nhds_iff.mpr ⟨{η | ∃ s : ℝ, 0 ≤ s ∧ N v s η ⊆ N v r ξ},
    fun η ⟨s, _, hs⟩ => hs (mem_N_self v s η), ?_,
    ⟨max r 0, le_max_right _ _, N_anti (le_max_left _ _) ξ⟩⟩
  refine (isOpen_iff v).mpr fun η ⟨s, s0, hs⟩ => ?_
  have δ0 := h.1
  refine ⟨s + δ, by positivity, fun ζ hζ => ⟨s + δ, by positivity, fun ω hω => hs ?_⟩⟩
  have := gpInf_lt (show ((s + δ : ℝ) : EReal) < gpInf v η ζ from hζ) hω
  rwa [add_sub_cancel_right] at this

lemma nhds_basis (v : X) (ξ : Bdry h w) {U : Set (Bdry h w)} (hU : U ∈ 𝓝 ξ) :
    ∃ r : ℝ, 0 ≤ r ∧ N v r ξ ⊆ U := by
  let ⟨V, hV, o, m⟩ := mem_nhds_iff.mp hU; let ⟨r, r0, hr⟩ := (isOpen_iff v).mp o ξ m
  exact ⟨r, r0, hr.trans hV⟩

/-- The product of different points is a real number. -/
lemma gpInf_real {v : X} {ξ η : Bdry h w} (ne : ξ ≠ η) : ∃ r : ℝ, 0 ≤ r ∧ gpInf v ξ η = r := by
  have t : gpInf v ξ η ≠ ⊤ := fun e => ne (gpInf_top.mp e)
  have b : gpInf v ξ η ≠ ⊥ := fun e => by simpa [e] using gpInf_nonneg v ξ η
  have e := EReal.coe_toReal t b
  exact ⟨_, EReal.coe_nonneg.mp (e ▸ gpInf_nonneg v ξ η), e.symm⟩

/-- (b): the topology is Hausdorff. -/
instance : T2Space (Bdry h w) := ⟨fun ξ η ne => by
  obtain ⟨p, -, hp⟩ := gpInf_real (v := w) ne
  have dis : Disjoint (N w (p + δ) ξ) (N w (p + δ) η) := by
    refine Set.disjoint_left.mpr fun ζ a b => ?_
    have := gpInf_lt a (by rw [gpInf_comm]; exact b)
    rw [add_sub_cancel_right, hp] at this
    exact lt_irrefl _ this
  obtain ⟨U, hU, oU, mU⟩ := mem_nhds_iff.mp (N_mem w (p + δ) ξ)
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.mp (N_mem w (p + δ) η)
  exact ⟨U, V, oU, oV, mU, mV, dis.mono hU hV⟩⟩

/-- (b): convergence of sequences. -/
lemma tendsto_iff (v : X) {u : ℕ → Bdry h w} {ξ : Bdry h w} :
    Tendsto u atTop (𝓝 ξ) ↔ Tendsto (fun i => gpInf v (u i) ξ) atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  simp only [gpInf_comm v _ ξ]
  constructor
  · exact fun k r => k (N_mem v r ξ)
  · intro k U hU
    obtain ⟨r, _, hr⟩ := nhds_basis v ξ hU
    exact (k r).mono fun i hi => hr hi

/-- A map that keeps the products for suitable base points is continuous. -/
lemma continuous_of {w' : X} (f : Bdry h w → Bdry h w') (u v : X)
    (k : ∀ ξ η, gpInf u ξ η ≤ gpInf v (f ξ) (f η)) : Continuous f := by
  refine continuous_def.mpr fun U hU => (isOpen_iff u).mpr fun ξ hξ => ?_
  obtain ⟨r, r0, hr⟩ := (isOpen_iff v).mp hU (f ξ) hξ
  exact ⟨r, r0, fun η hη => hr (lt_of_lt_of_le hη (k ξ η))⟩

/-- The same class with another base point in the definition of the boundary. -/
def rebase (v : X) (ξ : Bdry h w) : Bdry h v :=
  Quotient.map (sa := setoid h w) (sb := setoid h v)
    (fun x => ⟨x.1, toInfinity_base w v x.2⟩) (fun _ _ s => same_base w v s) ξ

lemma rep_rebase (v : X) {ξ : Bdry h w} {x : ℕ → X} : Rep (rebase v ξ) x ↔ Rep ξ x := by
  have one {w v : X} {ξ : Bdry h w} {x : ℕ → X} (k : Rep ξ x) : Rep (rebase v ξ) x := by
    obtain ⟨hx, rfl⟩ := k; exact ⟨toInfinity_base w v hx, rfl⟩
  refine ⟨fun k => ?_, one⟩
  obtain ⟨y, hy, rfl⟩ := point_surj h w ξ
  exact one (v := w) k

lemma gpInf_rebase (u v : X) (ξ η : Bdry h w) :
    gpInf u (rebase v ξ) (rebase v η) = gpInf u ξ η := by
  simp only [gpInf, rep_rebase]

/-- (b): the boundaries for two base points are the same space. -/
def rebaseHomeo (h : Hyp X δ) (w v : X) : Bdry h w ≃ₜ Bdry h v where
  toFun := rebase v
  invFun := rebase w
  left_inv ξ := by obtain ⟨x, hx, rfl⟩ := point_surj h w ξ; rfl
  right_inv ξ := by obtain ⟨x, hx, rfl⟩ := point_surj h v ξ; rfl
  continuous_toFun := continuous_of _ w w fun _ _ => (gpInf_rebase _ _ _ _).ge
  continuous_invFun := continuous_of _ w w fun _ _ => (gpInf_rebase _ _ _ _).ge

section Isometries
variable {φ ψ : X → X}

lemma gp_iso (hφ : Isometry φ) (x y v : X) : gp (φ x) (φ y) (φ v) = gp x y v := by
  simp only [gp, hφ.dist_eq]

lemma iso_toInfinity (hφ : Isometry φ) {x : ℕ → X} (hx : ToInfinity w x) :
    ToInfinity w (φ ∘ x) :=
  toInfinity_base (φ w) w fun r => (hx r).imp fun _ k i hi j hj =>
    (k i hi j hj).trans (gp_iso hφ _ _ _).ge

/-- (c): the point `φξ`. -/
def push (hφ : Isometry φ) (ξ : Bdry h w) : Bdry h w :=
  Quotient.map (sa := setoid h w) (sb := setoid h w)
    (fun x => ⟨φ ∘ x.1, iso_toInfinity hφ x.2⟩)
    (fun _ _ s => same_base (φ w) w fun r => (s r).imp fun _ k i hi =>
      (k i hi).trans (gp_iso hφ _ _ _).ge) ξ

lemma rep_push (hφ : Isometry φ) {ξ : Bdry h w} {x : ℕ → X} (k : Rep ξ x) :
    Rep (push hφ ξ) (φ ∘ x) := by
  obtain ⟨hx, rfl⟩ := k; exact ⟨iso_toInfinity hφ hx, rfl⟩

lemma push_le (hφ : Isometry φ) (v : X) (ξ η : Bdry h w) :
    gpInf (φ v) (push hφ ξ) (push hφ η) ≤ gpInf v ξ η := by
  refine le_sInf ?_
  rintro _ ⟨x, y, hx, hy, rfl⟩
  refine (gpInf_le (rep_push hφ hx) (rep_push hφ hy) _).trans (le_of_eq ?_)
  simp only [low, Function.comp_apply, gp_iso hφ]

lemma push_push (hφ : Isometry φ) (hψ : Isometry ψ) (ξ : Bdry h w) :
    push hψ (push hφ ξ) = push (hψ.comp hφ) ξ := by
  obtain ⟨x, hx⟩ := rep_exists ξ
  exact rep_unique (rep_push hψ (rep_push hφ hx)) (rep_push (hψ.comp hφ) hx)

lemma push_id (hφ : Isometry φ) (e : ∀ x, φ x = x) (ξ : Bdry h w) : push hφ ξ = ξ := by
  obtain ⟨x, hx⟩ := rep_exists ξ
  have := rep_push hφ hx
  rw [show φ ∘ x = x from funext fun i => e (x i)] at this
  exact rep_unique this hx

/-- Step 3: `(φξ|φη)_{φ(v)} = (ξ|η)_v`. -/
lemma gpInf_push (hφ : Isometry φ) (hψ : Isometry ψ) (e : ∀ x, ψ (φ x) = x) (v : X)
    (ξ η : Bdry h w) : gpInf (φ v) (push hφ ξ) (push hφ η) = gpInf v ξ η := by
  refine le_antisymm (push_le hφ v ξ η) ?_
  have := push_le hψ (φ v) (push hφ ξ) (push hφ η)
  rwa [e, push_push, push_push, push_id _ e, push_id _ e] at this

/-- (c): a bijective isometry acts as a homeomorphism. -/
def pushHomeo (h : Hyp X δ) (w : X) (φ : X ≃ᵢ X) : Bdry h w ≃ₜ Bdry h w where
  toFun := push φ.isometry
  invFun := push φ.symm.isometry
  left_inv ξ := by rw [push_push]; exact push_id _ φ.symm_apply_apply ξ
  right_inv ξ := by rw [push_push]; exact push_id _ φ.apply_symm_apply ξ
  continuous_toFun := continuous_of _ w (φ w) fun _ _ =>
    (gpInf_push φ.isometry φ.symm.isometry φ.symm_apply_apply _ _ _).ge
  continuous_invFun := continuous_of _ w (φ.symm w) fun _ _ =>
    (gpInf_push φ.symm.isometry φ.isometry φ.apply_symm_apply _ _ _).ge

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- (c): the action of a group on the boundary. -/
instance : MulAction G (Bdry h w) where
  smul g := push (isometry_smul X g)
  one_smul := push_id _ (one_smul G)
  mul_smul a b ξ := by
    obtain ⟨x, hx⟩ := rep_exists ξ
    have := rep_push (isometry_smul X (a * b)) hx
    rw [show ((a * b) • · : X → X) ∘ x = (a • · : X → X) ∘ (b • · : X → X) ∘ x from
      funext fun i => mul_smul a b (x i)] at this
    exact rep_unique this (rep_push (isometry_smul X a) (rep_push (isometry_smul X b) hx))

lemma rep_smul (g : G) {ξ : Bdry h w} {x : ℕ → X} (k : Rep ξ x) :
    Rep (g • ξ) (fun i => g • x i) := rep_push (isometry_smul X g) k

instance : ContinuousConstSMul G (Bdry h w) :=
  ⟨fun g => (pushHomeo h w (IsometryEquiv.constSMul g)).continuous⟩
end Isometries

/-- `grp.hyperbolic.boundary-topology.proof` -/
theorem certificate (h : Hyp X δ) (w : X) :
    -- (a)
    ((∀ (ξ η : Bdry h w) (x y : ℕ → X), Rep ξ x → Rep η y →
        gpInf w ξ η ≤ low w x y ∧ low w x y ≤ high w x y ∧
        high w x y ≤ gpInf w ξ η + ((2 * δ : ℝ) : EReal)) ∧
      (∀ ξ η : Bdry h w, 0 ≤ gpInf w ξ η ∧ (gpInf w ξ η = ⊤ ↔ ξ = η)) ∧
      ∀ ξ η ζ : Bdry h w, min (gpInf w ξ η) (gpInf w η ζ) - (δ : EReal) ≤ gpInf w ξ ζ) ∧
    -- (b)
    ((∀ U : Set (Bdry h w), IsOpen U ↔
        ∀ ξ ∈ U, ∃ r : ℝ, 0 ≤ r ∧ {η | (r : EReal) < gpInf w ξ η} ⊆ U) ∧
      (∀ v : X, ∃ e : Bdry h w ≃ₜ Bdry h v, ∀ ξ x, Rep ξ x ↔ Rep (e ξ) x) ∧
      T2Space (Bdry h w) ∧
      (∀ (ξ : Bdry h w) (r : ℝ), 0 ≤ r → {η | (r : EReal) < gpInf w ξ η} ∈ 𝓝 ξ) ∧
      ∀ (u : ℕ → Bdry h w) (ξ : Bdry h w),
        Tendsto u atTop (𝓝 ξ) ↔ Tendsto (fun i => gpInf w (u i) ξ) atTop (𝓝 ⊤)) ∧
    -- (c)
    (∀ φ : X ≃ᵢ X, (∀ x : ℕ → X, ToInfinity w x → ToInfinity w (φ ∘ x)) ∧
      ∃ Φ : Bdry h w ≃ₜ Bdry h w, ∀ ξ x, Rep ξ x → Rep (Φ ξ) (φ ∘ x)) ∧
    ∀ (G : Type*) [Group G] [MulAction G X] [IsIsometricSMul G X],
      ContinuousConstSMul G (Bdry h w) ∧
      ∀ (g : G) (ξ : Bdry h w) (x : ℕ → X), Rep ξ x → Rep (g • ξ) (fun i => g • x i) :=
  ⟨⟨fun _ _ x y hx hy => ⟨gpInf_le hx hy w, low_le_high w x y, high_le hx hy w⟩,
      fun ξ η => ⟨gpInf_nonneg w ξ η, gpInf_top⟩, gpInf_hyp w⟩,
    ⟨fun _ => isOpen_iff w, fun v => ⟨rebaseHomeo h w v, fun _ _ => (rep_rebase v).symm⟩,
      inferInstance, fun ξ r _ => N_mem w r ξ, fun _ _ => tendsto_iff w⟩,
    fun φ => ⟨fun _ => iso_toInfinity φ.isometry, pushHomeo h w φ, fun _ _ => rep_push φ.isometry⟩,
    fun _ => ⟨inferInstance, fun g _ _ => rep_smul g⟩⟩

end Arche.Lessons.HyperbolicGroups.BoundaryTopology
