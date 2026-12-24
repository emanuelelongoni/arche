import Arche.Lessons.RiemannSurfaces.RiemannHurwitzClass
import Arche.Lessons.RiemannSurfaces.PuncturesUnique
import Arche.Lessons.RiemannSurfaces.RiemannHurwitzCount
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The Euler number of a compact surface does not depend on the division into triangles: it is
`2 - dim H1`. This is used in the last claim of `geo.riemann-surfaces.riemann-hurwitz.proof`, where
the genus is defined by the Euler number. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzInvariance
noncomputable section
open Set Filter Topology Module
open RiemannHurwitzTriangles RiemannHurwitzEdges RiemannHurwitzTorsors RiemannHurwitzFaces
  RiemannHurwitzClass
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] (𝒯 : Triangulation X)

/-- The corners as vertices. -/
def V (t : 𝒯.T) (i : Fin 3) : 𝒯.verts :=
  ⟨𝒯.φ t (corner i), t, corner i, by rw [supp_corner, Finset.card_singleton], rfl⟩

variable {𝒯}
lemma exists_E (e : 𝒯.edges) : ∃ s : 𝒯.T × Fin 3, E 𝒯 s.1 s.2 = e := by
  obtain ⟨_, t, F, hF, rfl⟩ := e
  obtain ⟨l, rfl⟩ := card_two hF
  exact ⟨(t, l), rfl⟩

lemma exists_V (v : 𝒯.verts) : ∃ t i, V 𝒯 t i = v := by
  obtain ⟨_, t, x, hx, rfl⟩ := v
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx
  exact ⟨t, i, Subtype.ext (congrArg (𝒯.φ t) (eq_corner hi)).symm⟩

/-- The corners of an edge do not depend on the triangle. -/
lemma pair_sum {t t' : 𝒯.T} {l l' : Fin 3} (hE : E 𝒯 t' l' = E 𝒯 t l) (u : 𝒯.verts → k) :
    u (V 𝒯 t' (l' + 1)) + u (V 𝒯 t' (l' + 2)) = u (V 𝒯 t (l + 1)) + u (V 𝒯 t (l + 2)) := by
  have sp (l) : supp (side l (1 / 2) (by norm_num) (by norm_num)) = {l}ᶜ :=
    side_supp (by norm_num) (by norm_num)
  obtain ⟨z, hz, e⟩ := (Set.ext_iff.mp (congrArg Subtype.val hE) _).mp (mem_image_of_mem _ (sp l'))
  have m1 : l' + 1 ∈ ({l'}ᶜ : Finset (Fin 3)) := by rw [← (sides l').2]; simp
  have m2 : l' + 2 ∈ ({l'}ᶜ : Finset (Fin 3)) := by rw [← (sides l').2]; simp
  obtain ⟨i, hi, e1⟩ := change_corner e.symm (i := l' + 1) (by rwa [sp])
  obtain ⟨j, hj, e2⟩ := change_corner e.symm (i := l' + 2) (by rwa [sp])
  have ij : i ≠ j := by
    rintro rfl
    have := congrArg supp (𝒯.inj t' (e1.symm.trans e2))
    rw [supp_corner, supp_corner, Finset.singleton_inj] at this
    exact (sides l').1 this
  have v1 : V 𝒯 t' (l' + 1) = V 𝒯 t i := Subtype.ext e1.symm
  have v2 : V 𝒯 t' (l' + 2) = V 𝒯 t j := Subtype.ext e2.symm
  rw [show supp z = {l}ᶜ from hz, ← (sides l).2, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rw [v1, v2]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl ij
  · rfl
  · exact add_comm _ _
  · exact absurd rfl ij

variable (𝒯)
/-- The differences of a function on the vertices along the edges. -/
def d₀ : (𝒯.verts → k) →ₗ[k] (𝒯.edges → k) where
  toFun u e := u (V 𝒯 (exists_E e).choose.1 ((exists_E e).choose.2 + 1)) +
    u (V 𝒯 (exists_E e).choose.1 ((exists_E e).choose.2 + 2))
  map_add' u v := by ext e; simp only [Pi.add_apply]; ring
  map_smul' r u := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
variable {𝒯}

lemma d₀_E (u : 𝒯.verts → k) (t : 𝒯.T) (l : Fin 3) :
    d₀ 𝒯 u (E 𝒯 t l) = u (V 𝒯 t (l + 1)) + u (V 𝒯 t (l + 2)) :=
  pair_sum (exists_E (E 𝒯 t l)).choose_spec u

lemma d₁_d₀ (u : 𝒯.verts → k) : d₁ 𝒯 (d₀ 𝒯 u) = 0 := by
  ext t
  change ∑ l, d₀ 𝒯 u (E 𝒯 t l) = 0
  rw [Fin.sum_univ_three, d₀_E, d₀_E, d₀_E]
  change u (V 𝒯 t 1) + u (V 𝒯 t 2) + (u (V 𝒯 t 2) + u (V 𝒯 t 0)) +
    (u (V 𝒯 t 0) + u (V 𝒯 t 1)) = 0
  linear_combination two (u (V 𝒯 t 0)) + two (u (V 𝒯 t 1)) + two (u (V 𝒯 t 2))

instance : Finite 𝒯.T := 𝒯.finite
instance : Finite 𝒯.verts := (RiemannHurwitzCount.verts_finite 𝒯).to_subtype
instance : Finite 𝒯.edges := (RiemannHurwitzCount.edges_finite 𝒯).to_subtype

/-- Only constant functions on the vertices have no differences, as the surface is connected. -/
lemma ker_d₀ : finrank k (LinearMap.ker (d₀ 𝒯)) = 1 := by
  refine finrank_eq_one (⟨fun _ => 1, ?_⟩ : LinearMap.ker (d₀ 𝒯)) ?_ ?_
  · rw [LinearMap.mem_ker]
    ext e
    obtain ⟨⟨t, l⟩, rfl⟩ := exists_E e
    rw [d₀_E]; exact two 1
  · intro h
    obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨t, z, -⟩ := 𝒯.cover x
    exact one_ne_zero (congrFun (congrArg Subtype.val h) (V 𝒯 t 0) : (1 : k) = 0)
  · rintro ⟨u, hu⟩
    rw [LinearMap.mem_ker] at hu
    have tri (t) (i j) : u (V 𝒯 t i) = u (V 𝒯 t j) := by
      have h (l) : u (V 𝒯 t (l + 1)) = u (V 𝒯 t (l + 2)) := by
        have := congrFun hu (E 𝒯 t l)
        rw [d₀_E] at this
        have this : u (V 𝒯 t (l + 1)) + u (V 𝒯 t (l + 2)) = 0 := this
        linear_combination this - two (u (V 𝒯 t (l + 2)))
      have h0 : u (V 𝒯 t 1) = u (V 𝒯 t 2) := h 0
      have h1 : u (V 𝒯 t 2) = u (V 𝒯 t 0) := h 1
      fin_cases i <;> fin_cases j <;> simp_all
    have ve (x : X) : vert 𝒯 x ∈ 𝒯.verts := by
      obtain ⟨t, z, rfl⟩ := 𝒯.cover x
      rw [← idx_vert]; exact (V 𝒯 t _).2
    have vV (t z) : (⟨vert 𝒯 (𝒯.φ t z), ve _⟩ : 𝒯.verts) = V 𝒯 t (idx 𝒯 t z) :=
      Subtype.ext (idx_vert 𝒯 t z).symm
    have con := const_diff (u := fun x => u ⟨vert 𝒯 x, ve x⟩) fun x => by
      refine ⟨u ⟨vert 𝒯 x, ve x⟩, ?_⟩
      filter_upwards [star_nhds 𝒯 x] with w hw
      obtain ⟨t, z, rfl⟩ := 𝒯.cover w
      obtain ⟨a, rfl, -⟩ := hw t z rfl
      rw [vV, vV]; exact tri _ _ _
    obtain ⟨x⟩ : Nonempty X := inferInstance
    refine ⟨u ⟨vert 𝒯 x, ve x⟩, Subtype.ext (funext fun v => ?_)⟩
    obtain ⟨t, i, rfl⟩ := exists_V v
    have := con x (𝒯.φ t (corner i))
    simp only [vV, idx_corner] at this
    change u ⟨vert 𝒯 x, ve x⟩ * 1 = _
    rw [mul_one, this]

/-- Triangles with a common side. -/
lemma common_side (t : 𝒯.T) (l : Fin 3) : ∃ t' ≠ t, ∀ s, (∃ l', E 𝒯 s l' = E 𝒯 t l) ↔ s = t ∨ s = t' := by
  obtain ⟨a, b, ab, h⟩ := ncard_eq_two.mp (two_triangles 𝒯 t l)
  have k (s) : (∃ l', E 𝒯 s l' = E 𝒯 t l) ↔ s = a ∨ s = b := by
    have := Set.ext_iff.mp h s
    rw [mem_insert_iff, mem_singleton_iff] at this
    rw [← this]
    exact ⟨fun ⟨l', h⟩ => ⟨l', congrArg Subtype.val h⟩, fun ⟨l', h⟩ => ⟨l', Subtype.ext h⟩⟩
  rcases (k t).mp ⟨l, rfl⟩ with rfl | rfl
  · exact ⟨b, ab.symm, k⟩
  · exact ⟨a, ab, fun s => (k s).trans or_comm⟩

/-- A function on the triangles that has the same value on triangles with a common side is
constant: around a vertex the surface stays connected without the vertex. -/
lemma triangles_connected {r : 𝒯.T → k}
    (hr : ∀ t t' l l', E 𝒯 t l = E 𝒯 t' l' → r t = r t') (t t' : 𝒯.T) : r t = r t' := by
  have off {t t' : 𝒯.T} {z z'} (e : 𝒯.φ t z = 𝒯.φ t' z') (h : (supp z).card ≠ 1) : r t = r t' := by
    have c3 : (supp z).card ≤ 3 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    have c0 := Finset.card_pos.mpr (supp_nonempty z)
    obtain ⟨c, f⟩ := 𝒯.meet _ _ _ _ e
    obtain h | h : (supp z).card = 2 ∨ (supp z).card = 3 := by omega
    · obtain ⟨l, hl⟩ := card_two h
      obtain ⟨l', hl'⟩ := card_two (c ▸ h)
      rw [hl, hl'] at f
      exact hr t t' l l' (Subtype.ext f)
    · rw [𝒯.distinct _ _ _ _ e ((Finset.card_eq_iff_eq_univ _).mp (h.trans (Fintype.card_fin 3).symm))]
  have pick (x : X) : ∃ t z, 𝒯.φ t z = x := 𝒯.cover x
  choose T Z hTZ using pick
  -- at each point all triangles have the same value
  have all (x : X) (t t' z z') (h : 𝒯.φ t z = x) (h' : 𝒯.φ t' z' = x) : r t = r t' := by
    have oth : (𝒯.verts \ {x})ᶜ ∈ 𝓝 x :=
      ((RiemannHurwitzCount.verts_finite 𝒯).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨M, hM, sM, cM⟩ := PuncturesUnique.punctured_nhd x oth
    have : PreconnectedSpace ↥(M \ {x}) := Subtype.preconnectedSpace cM
    have nv (y : ↥(M \ {x})) (t z) (h : 𝒯.φ t z = y) : (supp z).card ≠ 1 := fun h1 =>
      sM y.2.1 ⟨⟨t, z, h1, h⟩, y.2.2⟩
    have con := const_diff (u := fun y : ↥(M \ {x}) => r (T y)) fun y => by
      refine ⟨r (T y), ?_⟩
      filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds (star_nhds 𝒯 y.1)] with w hw
      obtain ⟨a, ha, -⟩ := hw _ _ (hTZ w)
      exact off (ha.trans (hTZ y).symm) (nv y _ _ ha)
    have val (t z) (h : 𝒯.φ t z = x) : ∃ y : ↥(M \ {x}), r t = r (T y) := by
      have n : 𝒯.φ t ⁻¹' M ∈ 𝓝 z := (𝒯.cont t).continuousAt.preimage_mem_nhds (h ▸ hM)
      by_cases hz : supp z = Finset.univ
      · -- another interior point
        have nt : (𝓝[≠] x).NeBot := Shared.punctured x
        obtain ⟨y, hy, ne⟩ := nt.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
          (inter_mem hM (star_nhds 𝒯 x))) self_mem_nhdsWithin)
        obtain ⟨a, ha, sa⟩ := hy.2 _ _ (hTZ y)
        refine ⟨⟨y, hy.1, ne⟩, off (h.trans ha.symm) (by rw [hz]; simp)⟩
      · obtain ⟨w, hw, wf⟩ := mem_closure_iff_nhds.mp (interior_dense z) _ n
        have ne : 𝒯.φ t w ≠ x := fun e => hz (by rw [← 𝒯.inj t (e.trans h.symm)]; exact wf)
        refine ⟨⟨_, hw, ne⟩, off (hTZ _).symm ?_⟩
        rw [show supp w = Finset.univ from wf]; simp
    obtain ⟨y, hy⟩ := val t z h
    obtain ⟨y', hy'⟩ := val t' z' h'
    rw [hy, hy', con y y']
  have con := const_diff (u := fun x => r (T x)) fun x => by
    refine ⟨r (T x), ?_⟩
    filter_upwards [star_nhds 𝒯 x] with w hw
    obtain ⟨a, ha, -⟩ := hw _ _ (hTZ w)
    exact all x _ _ _ _ ha (hTZ x)
  rw [all _ t _ mid _ rfl (hTZ _), all _ t' _ mid _ rfl (hTZ _), con]

lemma d₁_single [DecidableEq 𝒯.edges] [DecidableEq 𝒯.T] (t t' : 𝒯.T) (l : Fin 3) (ne : t' ≠ t)
    (h : ∀ s, (∃ l', E 𝒯 s l' = E 𝒯 t l) ↔ s = t ∨ s = t') :
    d₁ 𝒯 (Pi.single (E 𝒯 t l) 1) = Pi.single t 1 + Pi.single t' 1 := by
  ext s
  change ∑ m, (Pi.single (E 𝒯 t l) 1 : 𝒯.edges → k) (E 𝒯 s m) = _
  have inj (m m') (e : E 𝒯 s m = E 𝒯 s m') : m = m' := by
    have := congrArg Subtype.val e
    have sp : supp (side m (1 / 2) (by norm_num) (by norm_num)) = {m}ᶜ :=
      side_supp (by norm_num) (by norm_num)
    obtain ⟨w, hw, hw'⟩ := (Set.ext_iff.mp this _).mp (mem_image_of_mem _ sp)
    have := 𝒯.inj s hw'
    have h2 : supp w = {m'}ᶜ := hw
    rw [this, sp] at h2
    exact Finset.singleton_injective (compl_injective h2)
  by_cases hs : ∃ l', E 𝒯 s l' = E 𝒯 t l
  · obtain ⟨l', hl'⟩ := id hs
    rw [Finset.sum_eq_single_of_mem l' (Finset.mem_univ _) fun m _ hm => ?_, hl', Pi.single_eq_same]
    · rcases (h s).mp hs with rfl | rfl
      · simp [ne.symm]
      · simp [ne]
    · exact Pi.single_eq_of_ne (fun e => hm (inj _ _ (e.trans hl'.symm))) _
  · rw [Finset.sum_eq_zero fun m _ => Pi.single_eq_of_ne (fun e => hs ⟨m, e⟩) _]
    have := mt (h s).mpr hs
    push Not at this
    simp [this.1, this.2]

lemma dual_ext {a b : (𝒯.T → k) →ₗ[k] k} [DecidableEq 𝒯.T]
    (h : ∀ t, a (Pi.single t 1) = b (Pi.single t 1)) : a = b :=
  LinearMap.pi_ext' fun t => LinearMap.ext_ring (h t)

/-- The relations between the sums over the sides are the multiples of the sum of all. -/
lemma relations [DecidableEq 𝒯.T] (a : (𝒯.T → k) →ₗ[k] k) :
    a ∘ₗ d₁ 𝒯 = 0 ↔ ∀ t s, a (Pi.single t 1) = a (Pi.single s 1) := by
  classical
  constructor
  · intro ha
    refine triangles_connected (r := fun t => a (Pi.single t 1)) fun t s l m hE => ?_
    obtain ⟨t', ne, h⟩ := common_side t l
    have k0 : a (d₁ 𝒯 (Pi.single (E 𝒯 t l) 1)) = 0 := LinearMap.congr_fun ha _
    rw [d₁_single t t' l ne h, map_add] at k0
    rcases (h s).mp ⟨m, hE.symm⟩ with rfl | rfl
    · rfl
    · linear_combination k0 - two (a (Pi.single s 1))
  · intro ha
    refine LinearMap.pi_ext' fun e => LinearMap.ext_ring ?_
    obtain ⟨⟨t, l⟩, rfl⟩ := exists_E e
    obtain ⟨t', ne, h⟩ := common_side t l
    change a (d₁ 𝒯 (Pi.single _ 1)) = 0
    rw [d₁_single t t' l ne h, map_add, ha t t']; exact two _

lemma one_dim {M : Type*} [AddCommGroup M] [Module k M] (N : Submodule k M) (v : M) (hv : v ∈ N)
    (h0 : v ≠ 0) (h : ∀ w ∈ N, ∃ c : k, c • v = w) : finrank k N = 1 :=
  finrank_eq_one (⟨v, hv⟩ : N) (fun e => h0 (congrArg Subtype.val e)) fun w => by
    obtain ⟨c, hc⟩ := h w w.2
    exact ⟨c, Subtype.ext hc⟩

/-- The sum of the values on the triangles. -/
def S [Fintype 𝒯.T] : (𝒯.T → k) →ₗ[k] k := ∑ t, LinearMap.proj t

lemma S_single [Fintype 𝒯.T] [DecidableEq 𝒯.T] (t : 𝒯.T) : S (𝒯 := 𝒯) (Pi.single t 1) = 1 := by
  simp [S, LinearMap.sum_apply, Finset.sum_pi_single']

/-- The space of the relations has dimension one. -/
lemma ker_dual : finrank k (LinearMap.ker (d₁ 𝒯).dualMap) = 1 := by
  classical
  have := Fintype.ofFinite 𝒯.T
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨t, z, -⟩ := 𝒯.cover x
  refine one_dim _ (S (𝒯 := 𝒯)) ?_ ?_ ?_
  · rw [LinearMap.mem_ker, LinearMap.dualMap_apply']
    exact (relations S).mpr fun t s => by rw [S_single, S_single]
  · intro h
    have := S_single (𝒯 := 𝒯) t
    rw [h, LinearMap.zero_apply] at this
    exact zero_ne_one this
  · intro a ha
    rw [LinearMap.mem_ker, LinearMap.dualMap_apply'] at ha
    have con := (relations a).mp ha
    refine ⟨a (Pi.single t 1), dual_ext fun s => ?_⟩
    rw [LinearMap.smul_apply, S_single, smul_eq_mul, mul_one, con t s]

/-- The sums over the sides satisfy exactly one relation. -/
lemma range_d₁ : finrank k (LinearMap.range (d₁ 𝒯)) + 1 = Nat.card 𝒯.T := by
  have := Fintype.ofFinite 𝒯.T
  have := Fintype.ofFinite 𝒯.edges
  have r := LinearMap.finrank_range_add_finrank_ker (d₁ 𝒯).dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    finrank_fintype_fun_eq_card, ker_dual] at r
  rw [Nat.card_eq_fintype_card, ← r]

/-- The Euler number is `2 - dim H1`. -/
theorem euler (𝒯 : Triangulation X) : 𝒯.χ = 2 - finrank k (H1 X) := by
  have := Fintype.ofFinite 𝒯.T
  have := Fintype.ofFinite 𝒯.edges
  have := Fintype.ofFinite 𝒯.verts
  let Γ : LinearMap.ker (d₁ 𝒯) →ₗ[k] H1 X := (Submodule.mkQ _).comp
    (((Θ 𝒯).comp (LinearMap.ker (d₁ 𝒯)).subtype).codRestrict (Fam X) fun c => Θ_fam c.2)
  have Γ0 (c : LinearMap.ker (d₁ 𝒯)) : Γ c = 0 ↔ Θ 𝒯 c.1 ∈ Triv X :=
    Submodule.Quotient.mk_eq_zero _
  have su : LinearMap.range Γ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro q
    obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    choose h hh using fun t : 𝒯.T => exists_potential hg t
    obtain ⟨c, hc, h⟩ := onto hg hh
    refine ⟨⟨c, hc⟩, ((Submodule.Quotient.eq _).mpr ?_).symm⟩
    exact h
  have ke : (LinearMap.ker Γ).map (LinearMap.ker (d₁ 𝒯)).subtype = LinearMap.range (d₀ 𝒯) := by
    ext c
    constructor
    · rintro ⟨⟨c, hc⟩, h, rfl⟩
      obtain ⟨h, hh⟩ := (Γ0 _).mp h
      refine ⟨fun v => h v, funext fun e => ?_⟩
      obtain ⟨⟨t, l⟩, rfl⟩ := exists_E e
      rw [d₀_E]
      exact (coboundary hc hh t l).symm
    · rintro ⟨u, rfl⟩
      classical
      let U : X → k := fun x => if h : x ∈ 𝒯.verts then u ⟨x, h⟩ else 0
      have hU (v : 𝒯.verts) : U v.1 = u v := dite_eq_left v.2
      refine ⟨⟨d₀ 𝒯 u, d₁_d₀ u⟩, (Γ0 _).mpr (of_coboundary (d₁_d₀ u) (u := U) fun t l => ?_), rfl⟩
      change d₀ 𝒯 u (E 𝒯 t l) = _
      rw [d₀_E, ← hU, ← hU]
      rfl
  have a1 := LinearMap.finrank_range_add_finrank_ker Γ
  have a2 := LinearMap.finrank_range_add_finrank_ker (d₀ 𝒯)
  have a3 := LinearMap.finrank_range_add_finrank_ker (d₁ 𝒯)
  have a4 := range_d₁ (𝒯 := 𝒯)
  rw [su, finrank_top, ← Submodule.finrank_map_subtype_eq, ke] at a1
  rw [ker_d₀, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at a2
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at a3
  rw [Triangulation.χ]
  omega

/-- The Euler number does not depend on the division. -/
theorem invariant (𝒯 𝒯' : Triangulation X) : 𝒯.χ = 𝒯'.χ := by rw [euler, euler]

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzInvariance
