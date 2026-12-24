import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! What the two proofs of the Jordan curve theorem share: the statement, the components of the
complement of a compact set, and the division of a simple closed curve into arcs. The plane is `ℂ`,
and the circle is the unit circle. -/

namespace Arche.Lessons.SecondProofs.Curves
open Set Filter Topology Bornology

/-! The statement. -/

/-- The components of a set of points of the plane. -/
def components (S : Set ℂ) : Set (Set ℂ) := {U | ∃ x ∈ S, U = connectedComponentIn S x}

/-- The complement of `J` has exactly two components, one of them is bounded, the other one is
unbounded, and `J` is the boundary of each of them. -/
def Divides (J : Set ℂ) : Prop :=
  ∃ U V : Set ℂ, U ≠ V ∧ components Jᶜ = {U, V} ∧ IsBounded U ∧ ¬ IsBounded V ∧
    frontier U = J ∧ frontier V = J

/-- top.second-proofs.jordan. The image of every injective continuous map from the circle to the
plane divides the plane into an inside and an outside, and is the boundary of both. -/
def JordanCurveTheorem : Prop :=
  ∀ f : Circle → ℂ, Continuous f → Function.Injective f → Divides (range f)

/-! Components of the complement of a compact set. -/

section Components
variable {S K U V : Set ℂ}

lemma component_subset (h : U ∈ components S) : U ⊆ S := by
  obtain ⟨x, -, rfl⟩ := h
  exact connectedComponentIn_subset S x

lemma component_eq (h : U ∈ components S) {x : ℂ} (hx : x ∈ U) :
    U = connectedComponentIn S x := by
  obtain ⟨y, -, rfl⟩ := h
  exact connectedComponentIn_eq hx

lemma component_unique (hU : U ∈ components S) (hV : V ∈ components S) {x : ℂ} (h1 : x ∈ U)
    (h2 : x ∈ V) : U = V := (component_eq hU h1).trans (component_eq hV h2).symm

lemma component_nonempty (h : U ∈ components S) : U.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, mem_connectedComponentIn hx⟩

lemma component_preconnected (h : U ∈ components S) : IsPreconnected U := by
  obtain ⟨x, -, rfl⟩ := h
  exact isPreconnected_connectedComponentIn

/-- A connected part of `S` that meets a component lies in it. -/
lemma subset_component (h : U ∈ components S) {T : Set ℂ} (hT : IsPreconnected T) (sub : T ⊆ S)
    {x : ℂ} (h1 : x ∈ T) (h2 : x ∈ U) : T ⊆ U := by
  rw [component_eq h h2]
  exact hT.subset_connectedComponentIn h1 sub

lemma component_open (hK : IsClosed K) (h : U ∈ components Kᶜ) : IsOpen U := by
  obtain ⟨x, -, rfl⟩ := h
  exact hK.isOpen_compl.connectedComponentIn

/-- Any two points of a component can be joined by a path in it. -/
lemma component_joined (hK : IsClosed K) (h : U ∈ components Kᶜ) {x y : ℂ} (hx : x ∈ U)
    (hy : y ∈ U) : JoinedIn U x y :=
  ((component_open hK h).isConnected_iff_isPathConnected.1
    ⟨⟨x, hx⟩, component_preconnected h⟩).joinedIn x hx y hy

/-- The boundary of a component lies in `K`: a boundary point outside `K` would lie in a component
that is open and so meets `U`; it would be `U`, but an open set contains none of its boundary
points. -/
lemma frontier_subset (hK : IsClosed K) (h : U ∈ components Kᶜ) : frontier U ⊆ K := by
  intro x hx
  by_contra no
  have hU' : connectedComponentIn Kᶜ x ∈ components Kᶜ := ⟨x, no, rfl⟩
  have mem : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn no
  obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hx.1 _ (component_open hK hU') mem
  have := component_unique h hU' y2 y1
  rw [(component_open hK h).frontier_eq] at hx
  exact hx.2 (this ▸ mem)

/-- The points outside a disc form a connected set. -/
lemma outside_preconnected (R : ℝ) (hR : 0 ≤ R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have h : {z : ℂ | R < ‖z‖} = (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' (Ioi R ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      have pos : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (hR.trans_lt hz).ne'
      refine ⟨(‖z‖, ⟨z / ‖z‖, ?_⟩), ⟨hz, trivial⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.2
        rw [norm_div, Complex.norm_real, norm_norm, div_self (by exact_mod_cast pos)]
      · exact mul_div_cancel₀ z pos
    · rintro ⟨⟨r, w⟩, ⟨hr, -⟩, rfl⟩
      have hr : R < r := hr
      have : ‖(r : ℂ) * w‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      change R < ‖(r : ℂ) * w‖
      rwa [this]
  rw [h]
  have c : Continuous fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)
  exact (isPreconnected_Ioi.prod (t := (univ : Set Circle)) isPreconnected_univ).image _
    c.continuousOn

lemma exists_outside (hU : ¬ IsBounded U) (R : ℝ) : ∃ z ∈ U, R < ‖z‖ := by
  by_contra! h
  exact hU (isBounded_iff_forall_norm_le.2 ⟨R, h⟩)

/-- At most one component is unbounded. -/
lemma unbounded_unique (hK : IsCompact K) (hU : U ∈ components Kᶜ) (hV : V ∈ components Kᶜ)
    (bU : ¬ IsBounded U) (bV : ¬ IsBounded V) : U = V := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  have out := outside_preconnected (max R 0) (le_max_right _ _)
  have sub : {z : ℂ | max R 0 < ‖z‖} ⊆ Kᶜ := fun z hz hzK =>
    absurd (hR z hzK) (not_le.2 ((le_max_left _ _).trans_lt hz))
  obtain ⟨x, x1, x2⟩ := exists_outside bU (max R 0)
  obtain ⟨y, y1, y2⟩ := exists_outside bV (max R 0)
  exact component_unique hU hV (subset_component hU out sub x2 x1 y2) y1

/-- Some component is unbounded. -/
lemma exists_unbounded (hK : IsCompact K) : ∃ V ∈ components Kᶜ, ¬ IsBounded V := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  have out := outside_preconnected (max R 0) (le_max_right _ _)
  have sub : {z : ℂ | max R 0 < ‖z‖} ⊆ Kᶜ := fun z hz hzK =>
    absurd (hR z hzK) (not_le.2 ((le_max_left _ _).trans_lt hz))
  have big (r : ℝ) (hr : 0 ≤ r) : ‖((r + 1 : ℝ) : ℂ)‖ = r + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hx : ((max R 0 + 1 : ℝ) : ℂ) ∈ {z : ℂ | max R 0 < ‖z‖} := by
    rw [mem_ofPred_eq, big _ (le_max_right _ _)]; linarith
  have hV : connectedComponentIn Kᶜ ((max R 0 + 1 : ℝ) : ℂ) ∈ components Kᶜ := ⟨_, sub hx, rfl⟩
  refine ⟨_, hV, fun b => ?_⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 b
  have m0 : 0 ≤ max (max R 0) C := (le_max_right R 0).trans (le_max_left _ _)
  have := hC ((max (max R 0) C + 1 : ℝ) : ℂ)
    (subset_component hV out sub hx (mem_connectedComponentIn (sub hx)) (by
      rw [mem_ofPred_eq, big _ m0]; linarith [le_max_left (max R 0) C]))
  rw [big _ m0] at this
  linarith [le_max_right (max R 0) C]

/-- A component that contains the origin of a ray outside `K` is unbounded. -/
lemma unbounded_of_ray (hU : U ∈ components Kᶜ) {x v : ℂ} (hx : x ∈ U) (hv : v ≠ 0)
    (ray : ∀ t : ℝ, 0 ≤ t → x + t * v ∉ K) : ¬ IsBounded U := by
  intro b
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 b
  have pre : IsPreconnected ((fun t : ℝ => x + t * v) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have sub := subset_component hU pre (by rintro _ ⟨t, ht, rfl⟩; exact ray t ht)
    ⟨0, self_mem_Ici, by simp⟩ hx
  have pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have C0 : 0 ≤ C := (norm_nonneg x).trans (hC x hx)
  have t0 : 0 ≤ (2 * C + 1) / ‖v‖ := by positivity
  have h := hC _ (sub ⟨_, t0, rfl⟩)
  have e : ‖(((2 * C + 1) / ‖v‖ : ℝ) : ℂ) * v‖ = 2 * C + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t0, div_mul_cancel₀ _ pos.ne']
  have h1 := norm_sub_le (x + (((2 * C + 1) / ‖v‖ : ℝ) : ℂ) * v) x
  rw [add_sub_cancel_left, e] at h1
  linarith [hC x hx]

/-- If the complement is not connected, there is a bounded component. -/
lemma exists_bounded (hK : IsCompact K) (h : ¬ IsPreconnected Kᶜ) :
    ∃ U ∈ components Kᶜ, IsBounded U := by
  by_contra! no
  obtain ⟨V, hV, bV⟩ := exists_unbounded hK
  apply h
  have : V = Kᶜ := (component_subset hV).antisymm fun x hx => by
    have hx' : connectedComponentIn Kᶜ x ∈ components Kᶜ := ⟨x, hx, rfl⟩
    rw [unbounded_unique hK hV hx' bV (no _ hx')]
    exact mem_connectedComponentIn hx
  exact this ▸ component_preconnected hV

end Components

/-! Paths. A path that ends in a closed set reaches this set for the first time. -/

lemma first_hit {F C : Set ℂ} {x y : ℂ} (h : JoinedIn F x y) (hC : IsClosed C) (hx : x ∉ C)
    (hy : y ∈ C) : ∃ w ∈ F ∩ C, w ∈ closure (F \ C) ∧ JoinedIn (insert w (F \ C)) x w := by
  obtain ⟨γ, hγ⟩ := h
  have cpt : IsCompact (γ ⁻¹' C) := (hC.preimage γ.continuous).isCompact
  obtain ⟨t, ht, least⟩ := cpt.exists_isLeast ⟨1, by simpa using hy⟩
  have before (s : unitInterval) (hs : s < t) : γ s ∈ F \ C :=
    ⟨hγ s, fun h => absurd (least h) (not_le.2 hs)⟩
  have t0 : 0 < (t : ℝ) := by
    rcases t.2.1.eq_or_lt with e | e
    · refine absurd ?_ hx
      have : t = 0 := Subtype.ext e.symm
      rw [this] at ht
      simpa using ht
    · exact e
  let k : unitInterval → unitInterval := fun s => ⟨s * t, unitInterval.mul_mem s.2 t.2⟩
  have ck : Continuous (γ ∘ k) := γ.continuous.comp (by unfold k; fun_prop)
  have k1 : k 1 = t := by ext; simp [k]
  have k0 : k 0 = 0 := by ext; simp [k]
  have lt (s : unitInterval) (hs : s ≠ 1) : k s < t := by
    have : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e => hs (Subtype.ext e)
    change (s : ℝ) * t < t
    nlinarith
  refine ⟨γ t, ⟨hγ t, ht⟩, ?_, ⟨⟨⟨γ ∘ k, ck⟩, ?_, ?_⟩, fun s => ?_⟩⟩
  · have : (1 : unitInterval) ∈ closure {1}ᶜ := by
      rw [(dense_compl_singleton (1 : unitInterval)).closure_eq]; trivial
    have := map_mem_closure ck this (t := F \ C) fun s hs => before _ (lt s hs)
    simpa [k1] using this
  · simp [k0]
  · simp [k1]
  · by_cases hs : s = 1
    · left; simp [hs]
    · right; exact before _ (lt s hs)

/-! A simple closed curve as a periodic curve on the line, and its division into arcs. -/

/-- `g` runs through `J` once in each interval of the length `2π`. -/
structure Loop (g : ℝ → ℂ) (J : Set ℂ) : Prop where
  cont : Continuous g
  range : range g = J
  per : ∀ x, g (x + 2 * Real.pi) = g x
  inj : ∀ x y, x ≤ y → y < x + 2 * Real.pi → g x = g y → x = y

lemma loop_of_circle {f : Circle → ℂ} (cf : Continuous f) (inj : Function.Injective f) :
    Loop (fun t => f (Circle.exp t)) (range f) where
  cont := cf.comp Circle.exp.continuous
  range := Circle.exp_surjective.range_comp f
  per x := congrArg f (Circle.periodic_exp x)
  inj x y h1 h2 e := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (inj e)
    have pos := Real.pi_pos
    have a : (m : ℝ) ≤ 0 := by
      by_contra! c
      nlinarith
    have b : (-1 : ℝ) < m := by
      by_contra! c
      nlinarith
    have a' : m ≤ 0 := by exact_mod_cast a
    have b' : -1 < m := by exact_mod_cast b
    have : m = 0 := by omega
    simpa [this] using hm

/-- `J` consists of two arcs from `p` to `q` that have only `p` and `q` in common. The last three
fields say that one can go along `A` between two points without meeting an end that is not one of
these points; `A` stands for each of the two arcs. -/
structure Side (A : Set ℂ) (p q : ℂ) : Prop where
  compact : IsCompact A
  whole : JoinedIn A p q
  first : ∀ x ∈ A, x ≠ q → JoinedIn (A \ {q}) p x
  last : ∀ x ∈ A, x ≠ p → JoinedIn (A \ {p}) q x
  between : ∀ x ∈ A, ∀ y ∈ A, x ≠ p → x ≠ q → y ≠ p → y ≠ q → JoinedIn (A \ {p, q}) x y

structure Halves (J A B : Set ℂ) (p q : ℂ) : Prop where
  left : Side A p q
  right : Side B p q
  union : A ∪ B = J
  inter : A ∩ B = {p, q}

lemma Side.symm {A : Set ℂ} {p q : ℂ} (h : Side A p q) : Side A q p where
  compact := h.compact
  whole := h.whole.symm
  first := h.last
  last := h.first
  between x hx y hy a b c d := pair_comm p q ▸ h.between x hx y hy b a d c

lemma Halves.symm {J A B : Set ℂ} {p q : ℂ} (h : Halves J A B p q) : Halves J B A p q where
  left := h.right
  right := h.left
  union := by rw [union_comm, h.union]
  inter := by rw [inter_comm, h.inter]

section Loops
variable {g : ℝ → ℂ} {J : Set ℂ}

lemma joined_image (cg : Continuous g) {S : Set ℝ} (hS : Convex ℝ S) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) : JoinedIn (g '' S) (g s) (g t) :=
  ((hS.isPathConnected ⟨s, hs⟩).image cg).joinedIn _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩

lemma side (cg : Continuous g) {s t : ℝ} (hst : s < t) (inj : InjOn g (Icc s t)) :
    Side (g '' Icc s t) (g s) (g t) := by
  have ms : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have mt : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  refine ⟨isCompact_Icc.image cg, joined_image cg (convex_Icc s t) ms mt, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ ne
    refine (joined_image cg (convex_Ico s t) ⟨le_rfl, hst⟩
      ⟨hx.1, lt_of_le_of_ne hx.2 (by rintro rfl; exact ne rfl)⟩).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩, fun e => hy.2.ne (inj ⟨hy.1, hy.2.le⟩ mt e)⟩
  · rintro _ ⟨x, hx, rfl⟩ ne
    refine (joined_image cg (convex_Ioc s t) ⟨hst, le_rfl⟩
      ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact ne rfl), hx.2⟩).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩, fun e => hy.1.ne' (inj ⟨hy.1.le, hy.2⟩ ms e)⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ x1 x2 y1 y2
    refine (joined_image cg (convex_Ioo s t)
      ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact x1 rfl),
        lt_of_le_of_ne hx.2 (by rintro rfl; exact x2 rfl)⟩
      ⟨lt_of_le_of_ne hy.1 (by rintro rfl; exact y1 rfl),
        lt_of_le_of_ne hy.2 (by rintro rfl; exact y2 rfl)⟩).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩, ?_⟩
    rintro (e | e)
    · exact hz.1.ne' (inj ⟨hz.1.le, hz.2.le⟩ ms e)
    · exact hz.2.ne (inj ⟨hz.1.le, hz.2.le⟩ mt e)

variable (hg : Loop g J)
include hg

lemma Loop.compact : IsCompact J := by
  have : J = g '' Icc 0 (0 + 2 * Real.pi) := by
    rw [← hg.range]
    exact (Function.Periodic.image_Icc hg.per Real.two_pi_pos 0).symm
  exact this ▸ isCompact_Icc.image hg.cont

lemma Loop.injOn {s t : ℝ} (h : t < s + 2 * Real.pi) : InjOn g (Icc s t) := by
  intro x hx y hy e
  rcases le_total x y with l | l
  · exact hg.inj x y l (by linarith [hx.1, hy.2]) e
  · exact (hg.inj y x l (by linarith [hy.1, hx.2]) e.symm).symm

/-- Each point of `J` has a parameter in each interval of the length `2π`. -/
lemma Loop.parameter {z : ℂ} (hz : z ∈ J) (s : ℝ) : ∃ t ∈ Ico s (s + 2 * Real.pi), g t = z := by
  rw [← hg.range] at hz
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨u, hu, e⟩ := Function.Periodic.exists_mem_Ico hg.per Real.two_pi_pos t s
  exact ⟨u, hu, e.symm⟩

/-- Two different points divide `J` into two arcs that have only these points in common. -/
lemma Loop.divide {p q : ℂ} (hp : p ∈ J) (hq : q ∈ J) (ne : p ≠ q) :
    ∃ A B, Halves J A B p q := by
  obtain ⟨s, -, rfl⟩ := hg.parameter hp 0
  obtain ⟨t, ht, rfl⟩ := hg.parameter hq s
  have st : s < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact ne rfl)
  have pos := Real.pi_pos
  have h1 := side hg.cont st (hg.injOn ht.2)
  have h2 := side hg.cont ht.2 (hg.injOn (by linarith))
  rw [hg.per s] at h2
  refine ⟨_, _, h1, h2.symm, ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc st.le ht.2.le, ← hg.range]
    exact Function.Periodic.image_Icc hg.per Real.two_pi_pos s
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
      by_cases c : y < x + 2 * Real.pi
      · have := hg.inj x y (hx.2.trans hy.1) c e.symm
        right
        rw [mem_singleton_iff, le_antisymm hx.2 (this ▸ hy.1)]
      · left
        rw [le_antisymm (by linarith [hy.2]) hx.1]
    · rintro _ (rfl | rfl)
      · exact ⟨⟨s, ⟨le_rfl, st.le⟩, rfl⟩, s + 2 * Real.pi, ⟨ht.2.le, le_rfl⟩, hg.per s⟩
      · exact ⟨⟨t, ⟨st.le, le_rfl⟩, rfl⟩, t, ⟨le_rfl, ht.2.le⟩, rfl⟩

/-- `J` without one of its points is still connected. -/
lemma Loop.without {p : ℂ} (hp : p ∈ J) : IsPreconnected (J \ {p}) := by
  obtain ⟨s, -, rfl⟩ := hg.parameter hp 0
  have : J \ {g s} = g '' Ioo s (s + 2 * Real.pi) := by
    ext z
    constructor
    · rintro ⟨hz, ne⟩
      obtain ⟨t, ht, rfl⟩ := hg.parameter hz s
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact ne rfl), ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hg.range ▸ mem_range_self t, fun e => ht.1.ne (hg.inj s t ht.1.le ht.2 e.symm)⟩
  rw [this]
  exact isPreconnected_Ioo.image _ hg.cont.continuousOn

/-- A closed part of `J` that is not all of `J` is contained in an arc that is not all of `J`. -/
lemma Loop.arc_around {F : Set ℂ} (hF : IsClosed F) (sub : F ⊆ J) {x : ℂ} (hx : x ∈ J)
    (no : x ∉ F) : ∃ φ : unitInterval → ℂ, Continuous φ ∧ Function.Injective φ ∧
      F ⊆ Set.range φ ∧ Set.range φ ⊆ J ∧ x ∉ Set.range φ := by
  obtain ⟨s, -, rfl⟩ := hg.parameter hx 0
  have near : g ⁻¹' Fᶜ ∈ 𝓝 s := (hF.isOpen_compl.preimage hg.cont).mem_nhds no
  obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.1 near
  have pos := Real.pi_pos
  let δ := min (ε / 2) 1
  have δ0 : 0 < δ := lt_min (by linarith) one_pos
  have δ1 : δ ≤ 1 := min_le_right _ _
  have δ2 : δ ≤ ε / 2 := min_le_left _ _
  have p2 := Real.two_le_pi
  let k : unitInterval → ℝ := fun t => s + δ + t * (2 * Real.pi - 2 * δ)
  have len : 0 < 2 * Real.pi - 2 * δ := by linarith
  have kI (t : unitInterval) : s + δ ≤ k t ∧ k t ≤ s + 2 * Real.pi - δ := by
    have := t.2.1; have := t.2.2
    constructor <;> simp only [k] <;> nlinarith
  refine ⟨fun t => g (k t), hg.cont.comp (by unfold k; fun_prop), ?_, ?_, ?_, ?_⟩
  · intro t u e
    have := hg.injOn (s := s + δ) (t := s + 2 * Real.pi - δ) (by linarith) (kI t) (kI u) e
    simp only [k] at this
    exact Subtype.ext (mul_right_cancel₀ len.ne' (by linarith))
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := hg.parameter (sub hz) s
    have a : s + δ ≤ t := by
      by_contra! c
      refine ball (Metric.mem_ball.2 ?_) hz
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1]
    have b : t ≤ s + 2 * Real.pi - δ := by
      by_contra! c
      refine ball (a := t - 2 * Real.pi) (Metric.mem_ball.2 ?_) ?_
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]
      · have := hg.per (t - 2 * Real.pi)
        rw [sub_add_cancel] at this
        rwa [← this]
    refine ⟨⟨(t - s - δ) / (2 * Real.pi - 2 * δ), div_nonneg (by linarith) len.le,
      (div_le_one len).2 (by linarith)⟩, ?_⟩
    simp only [k]
    rw [div_mul_cancel₀ _ len.ne']
    congr 1; ring
  · rintro _ ⟨t, rfl⟩
    exact hg.range ▸ mem_range_self _
  · rintro ⟨t, e⟩
    have := hg.inj s (k t) (by linarith [(kI t).1]) (by linarith [(kI t).2]) e.symm
    linarith [(kI t).1]

end Loops

end Arche.Lessons.SecondProofs.Curves
